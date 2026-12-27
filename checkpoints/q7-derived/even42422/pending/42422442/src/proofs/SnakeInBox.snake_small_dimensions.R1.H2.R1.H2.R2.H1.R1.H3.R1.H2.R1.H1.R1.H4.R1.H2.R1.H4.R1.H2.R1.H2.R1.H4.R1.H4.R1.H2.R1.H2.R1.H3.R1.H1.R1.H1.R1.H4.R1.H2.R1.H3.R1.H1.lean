import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s37850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528440295481) (lf 7674521152677973508110) (lf 57349)) (node (lf 125905692565637) (lf 376867) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 123157516910646) (lf 12953575583) (lf 12953575583)) (node (lf 8389369885) (lf 1130512367248523272) (lf 8389369885) (lf 8389369885))) (node (node (lf 11476770955) (lf 1144052860462039232) (lf 8560118003799113007142) (lf 11476770955)) (node (lf 59926403915789) (lf 98959536537635) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 864776895597117468) (lf 128107668906183) (lf 128107668906183)) (node (lf 1089999768121016482) (lf 828747553519894548) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 1140957193) (lf 3195179) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740197) (lf 7379454313390888255504) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 9297969753449839362088) (lf 6510223433) (lf 6510223433)) (node (lf 15906726091) (lf 1130534359494672422) (lf 15906726091) (lf 15906726091))) (node (node (lf 117659959222418) (lf 3162467) (lf 117659959222418) (lf 117659959222418)) (node (lf 136901614297269) (lf 109961766567966) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076770979996205891734) (lf 7379517383576880857140) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329169461) (lf 1130533264412213352) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335443) (lf 136905775456441) (lf 6124994653782087483412) (lf 1335443)) (node (lf 1384489) (lf 13690830915) (lf 1384489) (lf 1384489)) (node (lf 15369609417) (lf 136352864600136) (lf 15369609417) (lf 15369609417)) (node (lf 6376054863) (lf 1130484879725854732) (lf 6376054863) (lf 6376054863))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 9076770962947600744504) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 1135012667535679552) (lf 7449468967) (lf 7449468967)) (node (lf 7181295691) (lf 7379454321087469649950) (lf 7181295691) (lf 7181295691)) (node (lf 2007269) (lf 1130494776001740822) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 3522875) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1116971880478523408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 9372062974519473537064) (lf 14295916691) (lf 14295916691)) (node (lf 130307497500845) (lf 1107986673805738040) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302559) (lf 3342709) (lf 1302559) (lf 1302559)) (node (lf 1007679) (lf 11274928168) (lf 1007679) (lf 1007679)) (node (lf 12691900407449987498056) (lf 9371846809433940754486) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9298276040563618513108) (lf 1108016360619688046) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11074183301) (lf 2056435) (lf 9076734914359372414996) (lf 11074183301)) (node (lf 57727112224777) (lf 17046683715) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821735768226848834) (lf 136353669906516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 12986944728738600517712) (lf 1130533258238197772) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835717) (lf 3178773) (lf 9076770976141740277840) (lf 112711552835717)) (node (lf 532527) (lf 1135023662652096579) (lf 532527) (lf 532527)) (node (lf 15906513101) (lf 7896125284738862252062) (lf 15906513101) (lf 15906513101)) (node (lf 15638257863) (lf 828752501791981604) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182981059645083369476) (lf 3391821) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 7822338300747308433424) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368533) (lf 9298113870836938735660) (lf 14564368533) (lf 14564368533)) (node (lf 139654017663206) (lf 1130534361642156102) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 15100797073) (lf 3539325) (lf 15100797073) (lf 15100797073)) (node (lf 2056363) (lf 123156845821996) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 9298122893429356281928) (lf 778333) (lf 778333)) (node (lf 113039213253971786519593014) (lf 7969732104954111623176) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 79791760605864921497911300) (lf 17114783967) (lf 9002758795676143108132) (lf 79791760605864921497911300)) (node (lf 1044936279962468516) (lf 1144001175226966046) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 7822131141761518780444) (lf 48933166964745) (lf 48933166964745)) (node (lf 942183) (lf 936833944174329870) (lf 942183) (lf 942183))) (node (node (lf 43433863536647) (lf 3359007) (lf 9076870070726705397868) (lf 43433863536647)) (node (lf 12148170899) (lf 117657408552976) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644899552838074382) (lf 9297933724652820332584) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136904835915977) (lf 1098968479434702884) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 47830836371475) (lf 3277145) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 98966515908636) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151126) (lf 954868679756480558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 1130537660848177232) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 900799095143686160) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 100067638165556) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 9371954913417183887446) (lf 1728715) (lf 1728715)) (node (lf 135805995245751) (lf 7969930263337716285448) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 90119) (lf 66528305946681) (lf 7674674275065304383502) (lf 90119)) (node (lf 8412526040113556504708) (lf 12080930868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 109964048269376) (lf 17114325151) (lf 17114325151)) (node (lf 15101304989) (lf 1130522262853320712) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624500363) (lf 3162371) (lf 8560226090190170095654) (lf 13624500363)) (node (lf 103915460010125) (lf 864790088998453300) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077641) (lf 7822338307344378200092) (lf 15638077641) (lf 15638077641)) (node (lf 7047258149) (lf 936833944576983060) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389073414974177288) (lf 3424565) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 9297915697060171284496) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 9150404808059149271080) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224444023324234301610) (lf 1130538757541249062) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 253979) (lf 3457381) (lf 253979) (lf 253979)) (node (lf 106115288703145) (lf 117658348077086) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348821) (lf 7527136372163099492404) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641320629) (lf 1130537662458789992) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1409359877) (lf 16712114361) (lf 6125057704176870785044) (lf 1409359877)) (node (lf 57727112241189) (lf 14228414548) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369576581) (lf 117661435084876) (lf 15369576581) (lf 15369576581)) (node (lf 6375989279) (lf 747682759690207244) (lf 6375989279) (lf 6375989279))) (node (node (lf 112709673787531) (lf 3211529) (lf 9076861034940148318264) (lf 112709673787531)) (node (lf 61026049810471) (lf 112155421147203) (lf 61026049810471) (lf 61026049810471)) (node (lf 128656552321162) (lf 7527046288075924013086) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449944167) (lf 1130512368188047382) (lf 7449944167) (lf 7449944167))) (node (node (lf 82814444134824463330082835) (lf 3506497) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772796951) (lf 7822230214356251344912) (lf 31339772796951) (lf 31339772796951)) (node (lf 1089988771796639890) (lf 918828887084220460) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1067481769849749676) (lf 1130517868967493702) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86441664369572064459407374) (lf 3309943) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 136350717116456) (lf 1548467) (lf 1548467)) (node (lf 136903762043093) (lf 9150548930943806783542) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298262528114529304756) (lf 7674476113383164837896) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1543577607) (lf 14020088513050675216444) (lf 9002749780780306956310) (lf 1543577607)) (node (lf 57728185999369) (lf 918820090991370268) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821735768159698950) (lf 136353804124246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401323098192) (lf 1130537656284774412) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7527046280383705464964) (lf 3326229) (lf 9076843033735778336848) (lf 7527046280383705464964)) (node (lf 368681) (lf 85771570872336) (lf 368681) (lf 368681)) (node (lf 15906611405) (lf 1116979577060179998) (lf 15906611405) (lf 15906611405)) (node (lf 16040911015) (lf 936838887815544859) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 3408207) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 954842291477528592) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443416725) (lf 918833285130780718) (lf 16443416725) (lf 16443416725)) (node (lf 17047609574) (lf 1107994368239648838) (lf 17047609574) (lf 17047609574))) (node (node (lf 15101075613) (lf 3441023) (lf 15101075613) (lf 15101075613)) (node (lf 4362575901) (lf 12080021550) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 9298113888429124780108) (lf 778315) (lf 778315)) (node (lf 113039213249465437307715638) (lf 7305658325498614562824) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 92918464454789) (lf 17114833145) (lf 8560118002699601379364) (lf 92918464454789)) (node (lf 1044936279962452104) (lf 819747502097350696) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 7084306414808068325404) (lf 57729796874249) (lf 57729796874249)) (node (lf 548899) (lf 1130531059349127182) (lf 548899) (lf 548899))) (node (node (lf 87420906365067) (lf 3490079) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308920467) (lf 139647641436176) (lf 16308920467) (lf 16308920467)) (node (lf 5436465229) (lf 864783491727212584) (lf 5436465229) (lf 5436465229)) (node (lf 136904835899561) (lf 828753601303609382) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 47832447049751) (lf 3391835) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023607) (lf 10469621788) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415303) (lf 963880277192015918) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 1044953869060997208) (lf 16443662515) (lf 16443662515))) (node (node (lf 55528894275589) (lf 963849490866397200) (lf 55528894275589) (lf 55528894275589)) (node (lf 1564735) (lf 12080234548) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 698139315229851656) (lf 1663131) (lf 1663131)) (node (lf 135805189939383) (lf 8781623031379431981064) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 548875) (lf 13872496542763149099064) (lf 8560226076996030562318) (lf 548875)) (node (lf 88859811120685952419553314) (lf 12214362166) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575609) (lf 117660629778496) (lf 12953575609) (lf 12953575609)) (node (lf 16980353229) (lf 1130533257969762312) (lf 16980353229) (lf 16980353229))) (node (node (lf 42333143932939) (lf 3227907) (lf 7969930289725995352120) (lf 42333143932939)) (node (lf 1062952877763674276) (lf 100060793167926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012041) (lf 963856087936253980) (lf 15638012041) (lf 15638012041)) (node (lf 13134604257418583777316) (lf 1130531059751780372) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 9731956873) (lf 3178809) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025317) (lf 7379472327789397770256) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734800) (lf 8265042157312772997160) (lf 123159329734800) (lf 123159329734800)) (node (lf 8389500973) (lf 1130517868027969592) (lf 8389500973) (lf 8389500973))) (node (node (lf 1269899) (lf 3309929) (lf 1269899) (lf 1269899)) (node (lf 1116998273120780468) (lf 139648580960286) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426882121) (lf 9371846808334429126708) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104933028053) (lf 1099008061853302892) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 2483200005) (lf 16712016057) (lf 9002758786880050085908) (lf 2483200005)) (node (lf 31338833174537) (lf 15033172003) (lf 31338833174537) (lf 31338833174537)) (node (lf 116561924391044) (lf 139651667968076) (lf 116561924391044) (lf 116561924391044)) (node (lf 15101321375) (lf 891797947766325260) (lf 15101321375) (lf 15101321375))) (node (node (lf 86321394720901) (lf 3178765) (lf 9002947965552190685254) (lf 86321394720901)) (node (lf 3154485289) (lf 116553870327875) (lf 3154485289) (lf 3154485289)) (node (lf 12249052440094493458444) (lf 963857187447619614) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7986864231) (lf 1130531059885998102) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013723795) (lf 3211591) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 864770298527350800) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262711230546) (lf 810742496161595436) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1957999) (lf 1130522267014070342) (lf 1957999) (lf 1957999))) (node (node (lf 12819095695) (lf 3187075) (lf 12819095695) (lf 12819095695)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 123709622493385) (lf 954868679756595264) (lf 123709622493385) (lf 123709622493385)) (node (lf 69827109511255) (lf 7969633025762309292040) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 2617368583) (lf 9335178535360133824700) (lf 7674737329858134196246) (lf 2617368583)) (node (lf 101716168335497) (lf 86865915265054) (lf 101716168335497) (lf 101716168335497)) (node (lf 15436677319) (lf 138553498501216) (lf 15436677319) (lf 15436677319)) (node (lf 15101272273) (lf 698140415144149006) (lf 15101272273) (lf 15101272273))) (node (node (lf 1171471) (lf 3293463) (lf 9076897076931306881104) (lf 1171471)) (node (lf 4362412049) (lf 9664053264) (lf 4362412049) (lf 4362412049)) (node (lf 61028331806791) (lf 9298275992726942973982) (lf 61028331806791) (lf 61028331806791)) (node (lf 9076870068535266164902) (lf 972867689868099620) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810733704834072708) (lf 3424597) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 9298113855443775946768) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 100060793061422) (lf 65426915254343) (lf 65426915254343)) (node (lf 7449944145) (lf 1130522267685158992) (lf 7449944145) (lf 7449944145))) (node (node (lf 123158188507292) (lf 9663963152) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389107765) (lf 13690830894) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 1135023662652096590) (lf 1810643) (lf 1810643)) (node (lf 140204444672231) (lf 9002758780282980319240) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 92368641532036) (lf 17114800321) (lf 8560226089090658467876) (lf 92368641532036)) (node (lf 11611234443) (lf 94568939110444) (lf 11611234443) (lf 11611234443)) (node (lf 12101532535098593320968) (lf 774704903049543708) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1990885) (lf 1107970730014720014) (lf 1990885) (lf 1990885))) (node (node (lf 10604380303) (lf 3227941) (lf 10604380303) (lf 10604380303)) (node (lf 64324987412501) (lf 7526983229984559317008) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523123217) (lf 1116985074618056744) (lf 44535523123217) (lf 44535523123217)) (node (lf 1117020816129425576) (lf 936839992360697894) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10256777044238822162438) (lf 3318163) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279119913) (lf 136349911810076) (lf 66524279119913) (lf 66524279119913)) (node (lf 118211661586583) (lf 123151745400878) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 1071975468972752984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274414891845003001860) (lf 10469531676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 138550545711156) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 738675560167014408) (lf 6510321741) (lf 6510321741)) (node (lf 9150697582724241866934) (lf 7969633027961332547596) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1204357) (lf 16712130793) (lf 8781623034677966864398) (lf 1204357)) (node (lf 100066833784994) (lf 13422362659) (lf 100066833784994) (lf 100066833784994)) (node (lf 581699) (lf 139650862661696) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 1130537656016338952) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217707533) (lf 3350935) (lf 9002947957855609290808) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 954868679756505152) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443769480) (lf 9298122869240100470812) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 1130537656821645332) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 3326265) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 900799095143514128) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 9150503887250951602216) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 1130533261190987832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10537312397) (lf 3482023) (lf 10537312397) (lf 10537312397)) (node (lf 499739) (lf 100066832859176) (lf 499739) (lf 499739)) (node (lf 66526963769417) (lf 9372062981116543303732) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641074869) (lf 1108015258960576620) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1122437) (lf 1024123) (lf 9076626827968315326484) (lf 1122437)) (node (lf 2751766537) (lf 16912769148) (lf 2751766537) (lf 2751766537)) (node (lf 1630279) (lf 16643981390) (lf 1630279) (lf 1630279)) (node (lf 1144037465621446814) (lf 1130522263121756172) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 112710479126669) (lf 3211535) (lf 8560262142076933308496) (lf 112710479126669)) (node (lf 4362461225) (lf 139646433083459) (lf 4362461225) (lf 4362461225)) (node (lf 15906480331) (lf 9150395795362336374814) (lf 15906480331) (lf 15906480331)) (node (lf 7986798631) (lf 1130537656955863062) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004465171) (lf 3342663) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 900799095546380304) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416787) (lf 7896107278036934131756) (lf 16443416787) (lf 16443416787)) (node (lf 8523735087) (lf 1062958374113345606) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671595665) (lf 3416479) (lf 10671595665) (lf 10671595665)) (node (lf 1466539) (lf 112161729380396) (lf 1466539) (lf 1466539)) (node (lf 1117015867454570708) (lf 9150593972437638709312) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 65428660084791) (lf 7305586267904576503816) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 4765048839) (lf 14093884496544902398014) (lf 6789149506826970382372) (lf 4765048839)) (node (lf 128105521160357) (lf 86866653634590) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852103) (lf 139654889193596) (lf 48933703852103) (lf 48933703852103)) (node (lf 843877) (lf 1130504671069667342) (lf 843877) (lf 843877))) (node (node (lf 25840603750411) (lf 3440925) (lf 9076897081329353392216) (lf 25840603750411)) (node (lf 3691421747) (lf 109960827043856) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 7084324435803647606824) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121032777) (lf 1062939682415673380) (lf 8121032777) (lf 8121032777))) (node (node (lf 7822230220957683957892) (lf 3424599) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 86871887822876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 1116992771199516718) (lf 65426781003799) (lf 65426781003799)) (node (lf 893009) (lf 1130533262801600592) (lf 893009) (lf 893009))) (node (node (lf 319523) (lf 756694357259911184) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 15033172014) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1144031961552699470) (lf 1827027) (lf 1827027)) (node (lf 136905775440055) (lf 8560117987306438590472) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 109962438246537) (lf 16980385985) (lf 9076734923155465437220) (lf 109962438246537)) (node (lf 1417261) (lf 954857689941966892) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 954848888547033116) (lf 13490512009) (lf 13490512009)) (node (lf 1892515) (lf 738675560972320788) (lf 1892515) (lf 1892515))) (node (node (lf 1140973581) (lf 3227943) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 6346436645261274316816) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 7084360464600666636328) (lf 5436448841) (lf 5436448841)) (node (lf 1117020815994978472) (lf 1130531060959739942) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 118209782145171) (lf 3473761) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511308769138242404392) (lf 94568603549726) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 135804116066455) (lf 1135023662652096558) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 1130537661385048152) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125905692598437) (lf 11275624488) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 112162400469046) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 1130494775062216712) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393833) (lf 7969822179145682452492) (lf 66528440393833) (lf 66528440393833)))))) (node (node (node (node (node (lf 90117) (lf 66528440164409) (lf 7674584203072756809742) (lf 90117)) (node (lf 8412526040113757855906) (lf 1335342) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 136351656640566) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 936833943771676680) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624254603) (lf 139654889996480) (lf 9002839861568947552294) (lf 13624254603)) (node (lf 95119232770189) (lf 10939383854) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 9371810766343270563868) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 1130504671472320532) (lf 1876069) (lf 1876069))) (node (node (lf 44531361882121) (lf 3457327) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740181) (lf 7527028265980833103888) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436416017) (lf 9371756729744811786280) (lf 5436416017) (lf 5436416017)) (node (lf 15906726059) (lf 1098969578946330662) (lf 15906726059) (lf 15906726059))) (node (node (lf 117659959279767) (lf 3195235) (lf 117659959279767) (lf 117659959279767)) (node (lf 106115288719529) (lf 112160789856286) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061472918) (lf 7527091336166825705524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 112434528969722038816768052) (lf 1071984265065775208) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 89070240874628) (lf 136905775325369) (lf 6789077440436839301140) (lf 89070240874628)) (node (lf 2751782949) (lf 639011) (lf 2751782949) (lf 2751782949)) (node (lf 13758963845) (lf 139651399532616) (lf 13758963845) (lf 13758963845)) (node (lf 8523604055) (lf 1130485979237498892) (lf 8523604055) (lf 8523604055))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 8781695115361749106744) (lf 81000834017446539126980612)) (node (lf 4228243471) (lf 918844280247222339) (lf 4228243471) (lf 4228243471)) (node (lf 15772262603) (lf 9150341752166807830558) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 828747553654112278) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1134986279256440848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 810742494416715820) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 1130538758749208632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551960965571011592206) (lf 3162487) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 417835) (lf 116559507521576) (lf 417835) (lf 417835)) (node (lf 12691900407449987481672) (lf 954863182198456374) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 9298276040563618513076) (lf 1130538762373087342) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1220741) (lf 2056427) (lf 9076861015148939018260) (lf 1220741)) (node (lf 3825541129) (lf 711654507528044572) (lf 3825541129) (lf 3825541129)) (node (lf 98530627489893313900199942) (lf 138552693194836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457348696) (lf 1071941932861472780) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552966797) (lf 3195157) (lf 8707908152260916215888) (lf 112711552966797)) (node (lf 385041) (lf 1135024762163740739) (lf 385041) (lf 385041)) (node (lf 14027432077) (lf 9298077834343338311710) (lf 14027432077) (lf 14027432077)) (node (lf 15638257831) (lf 1130504672546062372) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626131) (lf 3457357) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 9150503874056812068880) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 9150593961442522431532) (lf 134704738771093) (lf 134704738771093)) (node (lf 139654017663206) (lf 1098987171132375110) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 15101075615) (lf 3359103) (lf 15101075615) (lf 15101075615)) (node (lf 2056347) (lf 136350985551916) (lf 2056347) (lf 2056347)) (node (lf 761939) (lf 9371909869724328706120) (lf 761939) (lf 761939)) (node (lf 113039213253971786519461942) (lf 8560027915313891016712) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 9740205152082650513412) (lf 17114718431) (lf 9076545771971115532324) (lf 9740205152082650513412)) (node (lf 1044928033423917192) (lf 774711505823563816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 9150296715071022415900) (lf 57729259986953) (lf 57729259986953)) (node (lf 843843) (lf 1130517865209397262) (lf 843843) (lf 843843))) (node (node (lf 43433863667727) (lf 3408159) (lf 9076897092324469669996) (lf 43433863667727)) (node (lf 16308936883) (lf 123154966773776) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 9371720700947792756776) (lf 1712209) (lf 1712209)) (node (lf 136904835915945) (lf 1130537657895387172) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 47832446984211) (lf 3293529) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772813353) (lf 100066027552796) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 1116998268757737518) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679219) (lf 1107999867945271376) (lf 7852679219) (lf 7852679219))) (node (node (lf 1400995) (lf 918813493921603600) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 105565196386356) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 698134917183275016) (lf 2056403) (lf 2056403)) (node (lf 140204310323415) (lf 8560226073697495678984) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 155655) (lf 66527500640313) (lf 7969822180245194080270) (lf 155655)) (node (lf 1368103) (lf 12080144436) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1044920334828765192) (lf 14832804045) (lf 14832804045))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 9002947947960004640806) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 954862087988478004) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399305) (lf 9298077833243826683932) (lf 14027399305) (lf 14027399305)) (node (lf 7852630117) (lf 1130517865612050452) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724190736521) (lf 3359031) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447589) (lf 9371702673355143708688) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556881) (lf 9297978760649094119464) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941613) (lf 891813891691561016) (lf 1941613) (lf 1941613))) (node (node (lf 1286299) (lf 3178857) (lf 1286299) (lf 1286299)) (node (lf 136902151184565) (lf 123155906297886) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882133) (lf 864790089736650804) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664576213) (lf 1130538761970434152) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483101701) (lf 136905641238745) (lf 7674584206371291693076) (lf 2483101701)) (node (lf 3825541159) (lf 14227767363) (lf 3825541159) (lf 3825541159)) (node (lf 15369674957) (lf 123158993305676) (lf 15369674957) (lf 15369674957)) (node (lf 8523603999) (lf 1130494775330652172) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293049483) (lf 3260681) (lf 9076897063737167347768) (lf 95118293049483)) (node (lf 34637770711055) (lf 954875276826345539) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 9371720695450234617886) (lf 1679437) (lf 1679437)) (node (lf 7986815079) (lf 936833944711200790) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 3522881) (lf 10134659219) (lf 10134659219)) (node (lf 65425170178103) (lf 9297969740255699828752) (lf 65425170178103) (lf 65425170178103)) (node (lf 1744981) (lf 963864884029014060) (lf 1744981) (lf 1744981)) (node (lf 1135037413930401964) (lf 972886377069330459) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10671546511) (lf 3342711) (lf 10671546511) (lf 10671546511)) (node (lf 1548459) (lf 138549740404776) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 9298122883533751631926) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298276040562678857908) (lf 7969624018563054534664) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2617319431) (lf 14020088513050138345532) (lf 9076536757075279380502) (lf 2617319431)) (node (lf 101716168335525) (lf 85767142006812) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023060679) (lf 138552827412566) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321433) (lf 1107970729880502284) (lf 15101321433) (lf 15101321433))) (node (node (lf 7527046286980976582794) (lf 3162391) (lf 8781713142954398154832) (lf 7527046286980976582794)) (node (lf 4362444817) (lf 86871082516496) (lf 4362444817) (lf 4362444817)) (node (lf 14832738445) (lf 1144001175227056158) (lf 14832738445) (lf 14832738445)) (node (lf 16577781959) (lf 936838892849070116) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670533) (lf 3457359) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418967) (lf 1116971880478785552) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406036) (lf 1116991671687872558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139654017663206) (lf 1130538759688732742) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 15101075601) (lf 3473791) (lf 15101075601) (lf 15101075601)) (node (lf 8389140541) (lf 12214255662) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 8265105227498765598796) (lf 680011) (lf 680011)) (node (lf 140204444672243) (lf 7674593206973476683784) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 110510650499205) (lf 17114833121) (lf 9076626836764408348708) (lf 110510650499205)) (node (lf 1400875) (lf 1008898686447255592) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 756690504540028956) (lf 57730333745161) (lf 57730333745161)) (node (lf 106994141370981130044981282) (lf 1062934733740933134) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86871083442314) (lf 3522847) (lf 86871083442314) (lf 86871083442314)) (node (lf 8929043885775664726162) (lf 6198808649475800924176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 900812289283047464) (lf 44535523155985) (lf 44535523155985)) (node (lf 128108474212521) (lf 1130504672680280102) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 47832446984199) (lf 3440987) (lf 47832446984199) (lf 47832446984199)) (node (lf 66524279136297) (lf 116558702215196) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 1117004865827602478) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 1130531064315183192) (lf 16577880275) (lf 16577880275))) (node (node (lf 88253503491431971867082756) (lf 1134986279256612880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592311) (lf 117659824472116) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 1130484879457419272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968363734) (lf 9076861008551869251592) (lf 9372063017957968363734) (lf 9372063017957968363734))))) (node (node (node (node (lf 548883) (lf 16712130805) (lf 8707800029585975410702) (lf 548883)) (node (lf 88859811084653856798556166) (lf 12885426211) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 123158187999296) (lf 1581247) (lf 1581247)) (node (lf 14832738461) (lf 1071941932593037320) (lf 14832738461) (lf 14832738461))) (node (node (lf 15944059559941) (lf 3260675) (lf 8560226100085774745656) (lf 15944059559941)) (node (lf 1062944631225090188) (lf 900825483422752832) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668971721) (lf 1134992876326469660) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 1062934734143586324) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697059465) (lf 3211577) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025301) (lf 7527046280379342618640) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329702032) (lf 9150485872852442087464) (lf 123159329702032) (lf 123159329702032)) (node (lf 7315497005) (lf 1130522266074546232) (lf 7315497005) (lf 7315497005))) (node (node (lf 1286173) (lf 3342697) (lf 1286173) (lf 1286173)) (node (lf 1116994424628740264) (lf 94569274638376) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 53332287332425) (lf 9298077846437966217268) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028021) (lf 1130537662727225452) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 9463472261) (lf 16711884985) (lf 9076545763175022510100) (lf 9463472261)) (node (lf 57728185999399) (lf 15033172035) (lf 57728185999399) (lf 57728185999399)) (node (lf 125358017413252) (lf 14227767374) (lf 125358017413252) (lf 125358017413252)) (node (lf 17114587351) (lf 936833944040112140) (lf 17114587351) (lf 17114587351))) (node (node (lf 95117487743109) (lf 3195149) (lf 9076734941847163109446) (lf 95117487743109)) (node (lf 4362461229) (lf 117653516173347) (lf 4362461229) (lf 4362461229)) (node (lf 100344827939109294114947084) (lf 1134993975837835294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927751) (lf 1062934734277804054) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 3227975) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161703) (lf 7822284257551779889168) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544200349672429731860) (lf 7822230229749414133804) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523735147) (lf 1044943975603830854) (lf 8523735147) (lf 8523735147))) (node (node (lf 14966579343) (lf 3219847) (lf 14966579343) (lf 14966579343)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 136904298930389) (lf 1116998268757852224) (lf 136904298930389) (lf 136904298930389)) (node (lf 69827109511223) (lf 8559928836122088685576) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 4764852231) (lf 2089087) (lf 7969930271034297679894) (lf 4764852231)) (node (lf 128105521160359) (lf 864777994370547742) (lf 128105521160359) (lf 128105521160359)) (node (lf 126458200129735) (lf 139653010145376) (lf 126458200129735) (lf 126458200129735)) (node (lf 15101272273) (lf 738675560569667598) (lf 15101272273) (lf 15101272273))) (node (node (lf 25840603766799) (lf 3326231) (lf 9003056061838852423768) (lf 25840603766799)) (node (lf 532521) (lf 98965710602256) (lf 532521) (lf 532521)) (node (lf 44535523106831) (lf 9372080983420424912926) (lf 44535523106831) (lf 44535523106831)) (node (lf 1908841) (lf 1130522264732368932) (lf 1908841) (lf 1908841))) (node (node (lf 954848892909928580) (lf 3539285) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 9371900831738748370960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 954863182198259758) (lf 48934106488855) (lf 48934106488855)) (node (lf 909417) (lf 1044949473161969744) (lf 909417) (lf 909417))) (node (node (lf 123158188507280) (lf 10939924496) (lf 123158188507280) (lf 123158188507280)) (node (lf 4094009373) (lf 639022) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 1144030862041055310) (lf 1810635) (lf 1810635)) (node (lf 140204444672215) (lf 9076545756577952743432) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 109960827576452) (lf 17114603713) (lf 8707800041680603316260) (lf 109960827576452)) (node (lf 15772000427) (lf 810742501865848876) (lf 15772000427) (lf 15772000427)) (node (lf 14027399367) (lf 7895981168451274506268) (lf 14027399367) (lf 14027399367)) (node (lf 1876131) (lf 1130538755930636302) (lf 1876131) (lf 1876131))) (node (node (lf 10604372106) (lf 3309861) (lf 10604372106) (lf 10604372106)) (node (lf 31339638464533) (lf 711647911196475408) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223439) (lf 1134999473395974184) (lf 6510223439) (lf 6510223439)) (node (lf 1049465172316979368) (lf 1130517866820010022) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10256777044239291965446) (lf 3375457) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524816023593) (lf 138548935098396) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116164759) (lf 136347495546926) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 1071975466825269336) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414894044026257412) (lf 10940039198) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 139650057355316) (lf 4228309039) (lf 4228309039)) (node (lf 8389402717) (lf 1130493675550572552) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957162926262) (lf 7674521151578461880332) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1335429) (lf 16712130777) (lf 8781695092272004923406) (lf 1335429)) (node (lf 126455112851618) (lf 13422362691) (lf 126455112851618) (lf 126455112851618)) (node (lf 614467) (lf 13422411848) (lf 614467) (lf 614467)) (node (lf 6510338127) (lf 1130538755527983112) (lf 6510338127) (lf 6510338127))) (node (node (lf 42333143932933) (lf 3416479) (lf 9076734934150581715000) (lf 42333143932933)) (node (lf 3154468903) (lf 963875879145463872) (lf 3154468903) (lf 3154468903)) (node (lf 1663051) (lf 9371909845535072895004) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 1130538756333289492) (lf 16443613413) (lf 16443613413))) (node (node (lf 14026940557) (lf 3359035) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 918813493921431568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102158438002440724053245970) (lf 1116985074618318888) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 130307900154029) (lf 1130534360702631992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14832345229) (lf 3178869) (lf 14832345229) (lf 14832345229)) (node (lf 1007677) (lf 105564391079976) (lf 1007677) (lf 1007677)) (node (lf 103972048137830297584173128) (lf 864791189248278582) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 139104664461525) (lf 1130538762238869612) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000375941) (lf 1040507) (lf 7969930269934786052116) (lf 10000375941)) (node (lf 7046766629) (lf 16912449603) (lf 7046766629) (lf 7046766629)) (node (lf 47834058006599) (lf 16912449614) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 1044920335097200652) (lf 1843297) (lf 1843297))) (node (node (lf 112711552868493) (lf 3244303) (lf 8707836094666878156880) (lf 112711552868493)) (node (lf 3154452497) (lf 1008922871206674499) (lf 3154452497) (lf 3154452497)) (node (lf 13758980237) (lf 9150449838557864919070) (lf 13758980237) (lf 13758980237)) (node (lf 6912794663) (lf 1130538756467507222) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190509587) (lf 3424585) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 7896107262643771342864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916693) (lf 963864884029276204) (lf 14295916693) (lf 14295916693)) (node (lf 7449731119) (lf 1130533262130511942) (lf 7449731119) (lf 7449731119))) (node (node (lf 12953313437) (lf 3441021) (lf 12953313437) (lf 12953313437)) (node (lf 1466523) (lf 11543363628) (lf 1466523) (lf 1466523)) (node (lf 1117012018962530504) (lf 9372062987713613070400) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 69826975031351) (lf 6125057697579801018376) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1122313) (lf 14093884496544365527102) (lf 7674593222366639472676) (lf 1122313)) (node (lf 128104447385737) (lf 963857187447791646) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 6346391615862070296604) (lf 57729796874311) (lf 57729796874311)) (node (lf 942181) (lf 891790796242771982) (lf 942181) (lf 942181))) (node (node (lf 43432789794827) (lf 3473693) (lf 8781713156148537688168) (lf 43432789794827)) (node (lf 3691405331) (lf 112159850332176) (lf 3691405331) (lf 3691405331)) (node (lf 100948774286038799349235726) (lf 7379472340983537303592) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8121032745) (lf 1130533259848810532) (lf 8121032745) (lf 8121032745))) (node (node (lf 954862087519248516) (lf 3490135) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651826838) (lf 92369446043676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1135007169977434158) (lf 65426780905495) (lf 65426780905495)) (node (lf 860241) (lf 1071971070926241872) (lf 860241) (lf 860241))) (node (node (lf 352291) (lf 774708755769425936) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 16643981358) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1144052852273938510) (lf 1827019) (lf 1827019)) (node (lf 136905775308983) (lf 7674737322161552801800) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1138699) (lf 16711950529) (lf 9076861023945032040484) (lf 1138699)) (node (lf 3020201997) (lf 954857684640227372) (lf 3020201997) (lf 3020201997)) (node (lf 119311039013063) (lf 963856087935991836) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990891) (lf 1130493676355878932) (lf 1990891) (lf 1990891))) (node (node (lf 1140973577) (lf 3260711) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337380) (lf 756683905322778640) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 7379508369780556333096) (lf 6510223437) (lf 6510223437)) (node (lf 1925227) (lf 1062940781927301158) (lf 1925227) (lf 1925227))) (node (node (lf 118209782210711) (lf 3490145) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511308769138242388008) (lf 10603577374) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9076798002144061571270) (lf 1144031961552699438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867093) (lf 1108004263844298840) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99517145063557) (lf 11274838056) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341871) (lf 12214452278) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 828747552714588168) (lf 6241820701) (lf 6241820701)) (node (lf 66528440393817) (lf 7969930265536739541004) (lf 66528440393817) (lf 66528440393817)))))) (node (node (node (node (node (lf 155653) (lf 66528306077785) (lf 8781388847497343172622) (lf 155653)) (node (lf 8412490009117514285188) (lf 548910) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 138550679928886) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 1130517864806744072) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476787339) (lf 139654621561024) (lf 9076626837863919976486) (lf 11476787339)) (node (lf 130303739125925) (lf 136347495456814) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 9371846795140289593372) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 891797948303196180) (lf 7315726437) (lf 7315726437))) (node (node (lf 5435957261) (lf 3195187) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 756683907470262288) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223377) (lf 7379517376979811090472) (lf 6510223377) (lf 6510223377)) (node (lf 16040943819) (lf 1130537658029604902) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870386419851410) (lf 3260771) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 136902151184567) (lf 10603839518) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 819754093462863924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 1130534363923857512) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1089541) (lf 16712114409) (lf 9002686729286012026900) (lf 1089541)) (node (lf 31338833174565) (lf 1335374) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369674953) (lf 13690847308) (lf 15369674953) (lf 15369674953)) (node (lf 6376054815) (lf 738675560435449868) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720907) (lf 3383707) (lf 9003056044246666379320) (lf 86321394720907)) (node (lf 7449468943) (lf 109956397858883) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 9371702681051725103134) (lf 13758980235) (lf 13758980235)) (node (lf 1876133) (lf 1130504671606538262) (lf 1876133) (lf 1876133))) (node (node (lf 5570207763) (lf 3375425) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 1143993478645399568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 864785690750468140) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413930598604) (lf 936857584546742342) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10551960982613777399830) (lf 3252619) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 117659019165736) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509781) (lf 1116992771199713334) (lf 123709622509781) (lf 123709622509781)) (node (lf 9298276040563618382004) (lf 1130538762775740532) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1351813) (lf 2072701) (lf 6125057705276382412822) (lf 1351813)) (node (lf 7046897705) (lf 774708756574732316) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 139652204838996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348688) (lf 1130534357749841932) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 6346382602072256233604) (lf 3227925) (lf 8781695128555888640080) (lf 6346382602072256233604)) (node (lf 4362444841) (lf 1135030259721961539) (lf 4362444841) (lf 4362444841)) (node (lf 130306960662733) (lf 9371864810638310735902) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577847527) (lf 891802896575283236) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 3490125) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 9298077826646756917264) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482325) (lf 819754091852234798) (lf 16443482325) (lf 16443482325)) (node (lf 16040935654) (lf 1098987168984891462) (lf 16040935654) (lf 16040935654))) (node (node (lf 12953297041) (lf 3383707) (lf 12953297041) (lf 12953297041)) (node (lf 9224227824150015983770) (lf 138550008840236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761931) (lf 9372062992111659581512) (lf 761931) (lf 761931)) (node (lf 113038991888536552793096246) (lf 9002749773083725561864) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 9740205152083120300038) (lf 17114718399) (lf 7674674287159932289060) (lf 9740205152083120300038)) (node (lf 8560118005452542083208) (lf 92369915854888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333810761) (lf 9297870667660967264284) (lf 57730333810761) (lf 57730333810761)) (node (lf 876611) (lf 972862741193359374) (lf 876611) (lf 876611))) (node (node (lf 81604190059559036492267526) (lf 3440927) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 136349106503696) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 810740295393460264) (lf 44535523156041) (lf 44535523156041)) (node (lf 128108608430249) (lf 1107975678689460260) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 30238650327047) (lf 3342681) (lf 30238650327047) (lf 30238650327047)) (node (lf 66524279136309) (lf 105563585773596) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748119) (lf 1135012667535654958) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 1130538760359821392) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 79170072240144) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 109963242962996) (lf 16980091053) (lf 16980091053)) (node (lf 1728667) (lf 1130480481410842632) (lf 1728667) (lf 1728667)) (node (lf 140204310323383) (lf 8707800026287440527368) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 548871) (lf 13872496543863466164312) (lf 7674737325460087685134) (lf 548871)) (node (lf 30239724216359) (lf 12214255651) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592313) (lf 12885540928) (lf 4362592313) (lf 4362592313)) (node (lf 16980353237) (lf 1130531058946473992) (lf 16980353237) (lf 16980353237))) (node (node (lf 1155085) (lf 3195139) (lf 8781623047872106397734) (lf 1155085)) (node (lf 130303739076749) (lf 1116991674574110772) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 9371864809538799108124) (lf 15638143177) (lf 15638143177)) (node (lf 7315693605) (lf 1130522263658627092) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731956877) (lf 3424567) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 774698303832293392) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329734856) (lf 9371765736944066543656) (lf 123159329734856) (lf 123159329734856)) (node (lf 8389501029) (lf 1130512370469748792) (lf 8389501029) (lf 8389501029))) (node (node (lf 1302683) (lf 3211625) (lf 1302683) (lf 1302683)) (node (lf 136901614280873) (lf 136350046027806) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287348809) (lf 7896107282434980642868) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 1071986464089030764) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409392645) (lf 136905641238713) (lf 6789149498030877360148) (lf 1409392645)) (node (lf 2751782921) (lf 14362632278) (lf 2751782921) (lf 2751782921)) (node (lf 14295867525) (lf 136353133035596) (lf 14295867525) (lf 14295867525)) (node (lf 15101321431) (lf 828747552983023628) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479093899) (lf 3293449) (lf 7969930297422576746566) (lf 112710479093899)) (node (lf 61026049777679) (lf 1008918473160097859) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 819741997224280094) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274567) (lf 1130517865746268182) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013707411) (lf 3547567) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 7379517363785671557136) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076821) (lf 1144008871808188460) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298226494919463764140) (lf 972886381565771846) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12819095703) (lf 3424633) (lf 12819095703) (lf 12819095703)) (node (lf 1548443) (lf 139649252048936) (lf 1548443) (lf 1548443)) (node (lf 136904298930391) (lf 9371909859828724056118) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 6789041405042750504968) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764803079) (lf 16980549869) (lf 7305658333195195957270) (lf 4764803079)) (node (lf 92919941079177) (lf 1134992876326379548) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200129735) (lf 139652339056726) (lf 126458200129735) (lf 126458200129735)) (node (lf 15101321425) (lf 1130538755796418572) (lf 15101321425) (lf 15101321425))) (node (node (lf 7527046286980775231620) (lf 3211543) (lf 9076861048134287851600) (lf 7527046286980775231620)) (node (lf 532525) (lf 92368640737296) (lf 532525) (lf 532525)) (node (lf 15906480269) (lf 8265105202209998159902) (lf 15906480269) (lf 15906480269)) (node (lf 16577781927) (lf 936838890701586468) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136348821) (lf 3342675) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 1134986279256702992) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1135006070465789998) (lf 1761367) (lf 1761367)) (node (lf 7449976937) (lf 972891879123910736) (lf 7449976937) (lf 7449976937))) (node (node (lf 105563720745104) (lf 3506559) (lf 105563720745104) (lf 105563720745104)) (node (lf 4094074925) (lf 12885426222) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 9371909871923351961676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775538391) (lf 7969741112153366380552) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 110512261111941) (lf 17114833089) (lf 7674737337554715590692) (lf 110512261111941)) (node (lf 3154485291) (lf 1134999476013858856) (lf 3154485291) (lf 3154485291)) (node (lf 12101532535098593321030) (lf 9150341751067296202780) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1892581) (lf 1071941932995690510) (lf 1892581) (lf 1892581))) (node (node (lf 86871083442314) (lf 3178789) (lf 86871083442314) (lf 86871083442314)) (node (lf 1482805) (lf 6198817656675055681552) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 92364211601448) (lf 53331750412361) (lf 53331750412361)) (node (lf 136904835670185) (lf 891803996086911014) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10256632915856606773254) (lf 3490139) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953542185) (lf 117658213859356) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 1135019264605519918) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 1062968269717995608) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414894044227608610) (lf 1143993478645571600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 123157382692916) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 698140414741495816) (lf 1810525) (lf 1810525)) (node (lf 9372063017957968363702) (lf 6789041407241773760524) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905775554793) (lf 8781587005880947834894) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 12886237248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581245) (lf 136352327729216) (lf 1581245) (lf 1581245)) (node (lf 16980353181) (lf 1130534357481406472) (lf 16980353181) (lf 16980353181))) (node (node (lf 24740957921293) (lf 3285391) (lf 8707800052675719594040) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 918839882200670272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311039013001) (lf 9298113862040845713436) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 1071941933398343700) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026940559) (lf 3277113) (lf 14026940559) (lf 14026940559)) (node (lf 103915996881045) (lf 819734300642885648) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008921229187940496) (lf 9298059825442386935848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68726792233005) (lf 1130531062167699512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10478164998020038606868) (lf 3285391) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1116998273120780456) (lf 11274666024) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526963769429) (lf 1116991671688085556) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641205973) (lf 1108015258624950299) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 10000343173) (lf 136904835801273) (lf 7674674278363839266836) (lf 10000343173)) (node (lf 57727112241161) (lf 16643981347) (lf 57727112241161) (lf 57727112241161)) (node (lf 125358554284164) (lf 14362001486) (lf 125358554284164) (lf 125358554284164)) (node (lf 14967038111) (lf 1130517865075179532) (lf 14967038111) (lf 14967038111))) (node (node (lf 112709673787525) (lf 3244301) (lf 8560262136579375169606) (lf 112709673787525)) (node (lf 3154485265) (lf 117653516173379) (lf 3154485265) (lf 3154485265)) (node (lf 14027432139) (lf 1144001175226794014) (lf 14027432139) (lf 14027432139)) (node (lf 7449927719) (lf 1130533258909286422) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3260743) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 9298023783451228373008) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 864785691690139692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735143) (lf 1044943973456347206) (lf 8523735143) (lf 8523735143))) (node (node (lf 105014031999119) (lf 3375485) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564827) (lf 105564659515436) (lf 1564827) (lf 1564827)) (node (lf 136903762026697) (lf 1135012667535769664) (lf 136903762026697) (lf 136903762026697)) (node (lf 66528440148023) (lf 7674512142180183867400) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 2617434119) (lf 14093884496544902529118) (lf 9076734915458884042774) (lf 2617434119)) (node (lf 128104447402121) (lf 900806791725080606) (lf 128104447402121) (lf 128104447402121)) (node (lf 15436792007) (lf 138555109113976) (lf 15436792007) (lf 15436792007)) (node (lf 1843417) (lf 747682759824424974) (lf 1843417) (lf 1843417))) (node (node (lf 43432789811215) (lf 3375389) (lf 9076843038133824847960) (lf 43432789811215)) (node (lf 335889) (lf 100065222246416) (lf 335889) (lf 335889)) (node (lf 61028331806735) (lf 774711497971826728) (lf 61028331806735) (lf 61028331806735)) (node (lf 66527500738633) (lf 1044925283906158628) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 954862087519248530) (lf 3359063) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925158) (lf 9150548910053085855760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 963870381587218478) (lf 65426915254295) (lf 65426915254295)) (node (lf 909393) (lf 1130531063778312272) (lf 909393) (lf 909393))) (node (node (lf 123158188490896) (lf 9664225296) (lf 123158188490896) (lf 123158188490896)) (node (lf 8389107757) (lf 14227767342) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 1008923970718318670) (lf 2056413) (lf 2056413)) (node (lf 140204444672183) (lf 7674674271766769500168) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 900812294115631236) (lf 16980582625) (lf 8781587017975575740452) (lf 900812294115631236)) (node (lf 15771984011) (lf 819749701120606252) (lf 15771984011) (lf 15771984011)) (node (lf 14564270279) (lf 9297933718055750565916) (lf 14564270279) (lf 14564270279)) (node (lf 1925351) (lf 698140415546802196) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 3162407) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 9150296708473952649232) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412305) (lf 1144006672784932904) (lf 53331750412305) (lf 53331750412305)) (node (lf 9150634525732254580904) (lf 1130522264866586662) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 100615985488019) (lf 3408225) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511056563710617616424) (lf 139648446742556) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804653068487) (lf 139646433083438) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867123) (lf 1130534362850115672) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99517413531813) (lf 10603749406) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 105565330604086) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 747682759421771784) (lf 6510321693) (lf 6510321693)) (node (lf 9372058511608756486326) (lf 7674584201973245181964) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1204363) (lf 16712130745) (lf 9076861011850404134926) (lf 1204363)) (node (lf 1035927981128999074) (lf 13690830883) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 680003) (lf 117661166649416) (lf 680003) (lf 680003)) (node (lf 8523620447) (lf 698136016963354636) (lf 8523620447) (lf 8523620447))) (node (node (lf 42334217805837) (lf 3449251) (lf 8560262128882793775160) (lf 42334217805837)) (node (lf 3154468879) (lf 1008911876090257472) (lf 3154468879) (lf 3154468879)) (node (lf 5302231115) (lf 9372062967922403770396) (lf 5302231115) (lf 5302231115)) (node (lf 1941733) (lf 738675561106538518) (lf 1941733) (lf 1941733))) (node (node (lf 14026940553) (lf 3391803) (lf 14026940553) (lf 14026940553)) (node (lf 9002857885867424759972) (lf 79170072068112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 9150593959243499175976) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590605) (lf 1098979474550980664) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 121506572181645) (lf 3195253) (lf 121506572181645) (lf 121506572181645)) (node (lf 516147) (lf 109962437656616) (lf 516147) (lf 516147)) (node (lf 12691900407449987498068) (lf 900819986267308086) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 139104664461493) (lf 1099009161364930670) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074117765) (lf 2072827) (lf 8781587009179482718228) (lf 11074117765)) (node (lf 31338833158153) (lf 17046683683) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687948871) (lf 17046683726) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332555800657) (lf 1130531059214909452) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 95118293049477) (lf 3457297) (lf 8781623070961850581072) (lf 95118293049477)) (node (lf 385065) (lf 1117009266760155220) (lf 385065) (lf 385065)) (node (lf 130305886871693) (lf 900806792127774750) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040927463) (lf 747687708499165220) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004465157) (lf 3457353) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730988573316399126) (lf 9150485859658302554128) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832836821) (lf 1135001672419491884) (lf 14832836821) (lf 14832836821)) (node (lf 61030076637231) (lf 1071965573368102982) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 15100797085) (lf 3473789) (lf 15100797085) (lf 15100797085)) (node (lf 2056371) (lf 116559775957036) (lf 2056371) (lf 2056371)) (node (lf 1117015867454570696) (lf 1144024264971239496) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 65427854778423) (lf 6789140484234552836104) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 9740061023700435124228) (lf 115457101795695841518534718) (lf 7969741127546529169444) (lf 9740061023700435124228)) (node (lf 128105521160329) (lf 1116979577060089886) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 711654506118758428) (lf 44535120453641) (lf 44535120453641)) (node (lf 827459) (lf 891797947900542990) (lf 827459) (lf 827459))) (node (node (lf 43433863536651) (lf 3490077) (lf 9076861061328427384936) (lf 43433863536651)) (node (lf 92487031301390908245950482) (lf 9664315408) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 7527046293573482151976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7047028777) (lf 1071946881670430756) (lf 7047028777) (lf 7047028777))) (node (node (lf 1237015) (lf 3178841) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 94568469331996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 1144014369366392878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657385143260479568) (lf 1130534362313244752) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 417827) (lf 89619861717008) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 16912449582) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 9372062998708729348180) (lf 2056415) (lf 2056415)) (node (lf 140204310421719) (lf 7969885227341442498568) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1006739467) (lf 139654890193120) (lf 7674674288259443916838) (lf 1006739467)) (node (lf 7315234853) (lf 1116987276527599660) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035271) (lf 1116978477548290076) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 747682760227078164) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898505) (lf 3309863) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 6641584550441164013584) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395921) (lf 8264952085320225423400) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976939) (lf 1130533259983028262) (lf 7449976939) (lf 7449976939))) (node (node (lf 100066162565266) (lf 3514795) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115288719541) (lf 98966650126366) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 1117015860944044078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867061) (lf 1130538760896692312) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99517413499013) (lf 11544059948) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 116560447045686) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 1130504670667014152) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393785) (lf 9076861010750892507148) (lf 66528440393785) (lf 66528440393785)))))) (node (node (node (node (node (lf 548869) (lf 66528306077753) (lf 7674593210272011567118) (lf 548869)) (node (lf 8412526037914533249156) (lf 12080021539) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 139650191573046) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 972862740790706184) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624270987) (lf 138555109933248) (lf 7969930279830390702118) (lf 13624270987)) (node (lf 130303739125901) (lf 138546787147822) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564335817) (lf 918820091125661724) (lf 14564335817) (lf 14564335817)) (node (lf 7852597349) (lf 1130512368053829652) (lf 7852597349) (lf 7852597349))) (node (node (lf 5435957257) (lf 3391797) (lf 5435957257) (lf 5435957257)) (node (lf 134702322573477) (lf 9150341744470226436112) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 8264961092519480180776) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943787) (lf 1107976778201088038) (lf 16040943787) (lf 16040943787))) (node (node (lf 237595) (lf 3309923) (lf 237595) (lf 237595)) (node (lf 136901614297257) (lf 116558836432926) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 7896026217641687826484) (lf 1777753) (lf 1777753)) (node (lf 136905641320661) (lf 1099005862830047336) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 872488965) (lf 16712114393) (lf 9076473705580984451092) (lf 872488965)) (node (lf 22542605918217) (lf 639043) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295834757) (lf 116561923440716) (lf 14295834757) (lf 14295834757)) (node (lf 8523604047) (lf 1130493675819008012) (lf 8523604047) (lf 8523604047))) (node (node (lf 95117487743115) (lf 3178761) (lf 9076843020541638803512) (lf 95117487743115)) (node (lf 25841409253391) (lf 1135017065582231619) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 6641602572536254922782) (lf 15772246155) (lf 15772246155)) (node (lf 1892455) (lf 891797948437413910) (lf 1892455) (lf 1892455))) (node (node (lf 3422740499) (lf 3408193) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 7379508356586416799760) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 900814488306303020) (lf 16309182611) (lf 16309182611)) (node (lf 1135037413930598572) (lf 936857582399258694) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10551960982613777399822) (lf 3277175) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564861) (lf 123156577386536) (lf 1564861) (lf 1564861)) (node (lf 119311441764553) (lf 9298113876334496874550) (lf 119311441764553) (lf 119311441764553)) (node (lf 9150688575524852891828) (lf 5239505895649074839560) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1006706695) (lf 14020088513050675347548) (lf 7674584207470803320854) (lf 1006706695)) (node (lf 7046766601) (lf 900805692213452828) (lf 7046766601) (lf 7046766601)) (node (lf 98531217821732469624815622) (lf 123159664394326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457315920) (lf 1098963530625744908) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7526974222789667537028) (lf 3277077) (lf 9003056057440805912656) (lf 7526974222789667537028)) (node (lf 3020234769) (lf 1135043456478969976) (lf 3020234769) (lf 3020234769)) (node (lf 130306155323533) (lf 963857187447881758) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911047) (lf 1130512369127571492) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 3359055) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 9371864802941729341456) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803989) (lf 864790088797028398) (lf 14832803989) (lf 14832803989)) (node (lf 17047609578) (lf 1130537660177088582) (lf 17047609578) (lf 17047609578))) (node (node (lf 15100780689) (lf 3408255) (lf 15100780689) (lf 15100780689)) (node (lf 4362575925) (lf 139649520484396) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 1117004865827618892) (lf 778323) (lf 778323)) (node (lf 113039213253971785714155574) (lf 6789149491433807593480) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 9740205152083120300036) (lf 9408965512754617893054) (lf 7969822192339821985828) (lf 9740205152083120300036)) (node (lf 1044936279962468488) (lf 810740302842593320) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852041) (lf 9371657643955939688476) (lf 48933703852041) (lf 48933703852041)) (node (lf 942147) (lf 1044920335231418382) (lf 942147) (lf 942147))) (node (node (lf 81605370723237347941498886) (lf 3473695) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308953267) (lf 138548129792016) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 819747494782418984) (lf 53331750412365) (lf 53331750412365)) (node (lf 136904835899593) (lf 1130538757407031332) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 47830836371463) (lf 3359067) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558569) (lf 112160655638556) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610110881943) (lf 1144019866924613678) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662547) (lf 1044953871208480856) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351717) (lf 954842291477438480) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 112162266251316) (lf 16980091037) (lf 16980091037)) (node (lf 2056395) (lf 698136016694919176) (lf 2056395) (lf 2056395)) (node (lf 140204310192311) (lf 8560262102494514708488) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 155659) (lf 13872496543862660726840) (lf 7969930266636251168782) (lf 155659)) (node (lf 30239724199943) (lf 12215148598) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 116561118134336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832803997) (lf 1062934733338279944) (lf 14832803997) (lf 14832803997))) (node (node (lf 15944059559947) (lf 3219847) (lf 9076861025044543668262) (lf 15944059559947)) (node (lf 846771849111306380) (lf 1135006073083625524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564270217) (lf 954848888547295260) (lf 14564270217) (lf 14564270217)) (node (lf 7852564517) (lf 1044920335634071572) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697059469) (lf 3522871) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973625493) (lf 7084324422609508073488) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229187940496) (lf 900812289685913640) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389501005) (lf 936849887965347896) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269907) (lf 3260777) (lf 1269907) (lf 1269907)) (node (lf 136902151184553) (lf 138549069316126) (lf 136902151184553) (lf 136902151184553)) (node (lf 66526963769431) (lf 9150485879449511854132) (lf 66526963769431) (lf 66526963769431)) (node (lf 134706483601589) (lf 1130534364192292972) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483134469) (lf 16712016089) (lf 7674593213570546450452) (lf 2483134469)) (node (lf 7046766631) (lf 14362001475) (lf 7046766631) (lf 7046766631)) (node (lf 125358554317000) (lf 138552156323916) (lf 125358554317000) (lf 125358554317000)) (node (lf 17114603743) (lf 1130504670935449612) (lf 17114603743) (lf 17114603743))) (node (node (lf 112711552835723) (lf 3326217) (lf 8560226107782356140102) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 1135019264605519939) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249124504285802504266) (lf 86866653462558) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7047274535) (lf 1130522263792844822) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 7379562399781945344016) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610133) (lf 7379508371979579588652) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135037413527748780) (lf 972886379418288198) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (node (lf 2056381) (lf 11543101484) (lf 2056381) (lf 2056381)) (node (lf 136903762043081) (lf 918839882334961728) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440377431) (lf 7674485120582419595272) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 1543626759) (lf 16980484317) (lf 7674593214670058078230) (lf 1543626759)) (node (lf 128104447402149) (lf 1144000075715338268) (lf 128104447402149) (lf 128104447402149)) (node (lf 14362935495) (lf 136354475212896) (lf 14362935495) (lf 14362935495)) (node (lf 1843423) (lf 1130484879860072462) (lf 1843423) (lf 1843423))) (node (node (lf 7527046286980976582788) (lf 3277079) (lf 9003083079038570184784) (lf 7527046286980976582788)) (node (lf 368657) (lf 94567664025616) (lf 368657) (lf 368657)) (node (lf 8707854109071898132620) (lf 9371909846634584522782) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15503777959) (lf 1130517866685792292) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 3391829) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 1143993478645661712) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587207) (lf 900819985864507438) (lf 48934106587207) (lf 48934106587207)) (node (lf 909421) (lf 972891876976427088) (lf 909421) (lf 909421))) (node (node (lf 123155906789520) (lf 3539327) (lf 123155906789520) (lf 123155906789520)) (node (lf 4094074909) (lf 13422362670) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1117009263874179150) (lf 1827037) (lf 1827037)) (node (lf 136905775538359) (lf 8560036922513145774088) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 110512261177481) (lf 17114800353) (lf 7969930278730879074340) (lf 110512261177481)) (node (lf 90068884478223274941366282) (lf 1144006675268616232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101460473106039095304) (lf 9371702679952213475356) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925349) (lf 1130534357884059662) (lf 1925349) (lf 1925349))) (node (node (lf 9664848010) (lf 3195173) (lf 9664848010) (lf 9664848010)) (node (lf 64325255864371) (lf 711647909048991760) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465225) (lf 1008898681950552104) (lf 5436465225) (lf 5436465225)) (node (lf 1117020816129425608) (lf 1130512369261789222) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10256777044239291965458) (lf 3539291) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 66524816023605) (lf 123155772080156) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164807) (lf 117653516173358) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 1130533263338471512) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274378863047984037892) (lf 10940022812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 136351522422836) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 1130485978969063432) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968232630) (lf 7674485122781442850828) (lf 9372063017957968232630) (lf 9372063017957968232630))))) (node (node (node (node (lf 1138821) (lf 136905775554745) (lf 9002947934765865107470) (lf 1138821)) (node (lf 127005875314855) (lf 12885450816) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581241) (lf 138551351017536) (lf 1581241) (lf 1581241)) (node (lf 9298167940976408625308) (lf 1098963530357309448) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 42333143965709) (lf 3293443) (lf 8781587028970692018232) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 105558351306816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 9371900838335818137628) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908965) (lf 1130534358286712852) (lf 1908965) (lf 1908965))) (node (node (lf 9731940489) (lf 3309881) (lf 9731940489) (lf 9731940489)) (node (lf 134702859460773) (lf 864770297587679248) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 9371846801737359360040) (lf 1728595) (lf 1728595)) (node (lf 139104127639757) (lf 1062950677531951160) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10478164998020038606860) (lf 3457393) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1116998273120764072) (lf 98967321215016) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 66526426865737) (lf 1135006070466002996) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641205941) (lf 1108015261108060268) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11074084997) (lf 9187586568371679461560) (lf 8560117993903508357140) (lf 11074084997)) (node (lf 3825541157) (lf 16643981379) (lf 3825541157) (lf 3825541157)) (node (lf 125358554316932) (lf 15033172046) (lf 125358554316932) (lf 125358554316932)) (node (lf 17114587295) (lf 972862741059141644) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293082253) (lf 3162383) (lf 9076861042636729712710) (lf 95118293082253)) (node (lf 385069) (lf 138546787237955) (lf 385069) (lf 385069)) (node (lf 130306155323595) (lf 7527082316872943042590) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798663) (lf 1130534358420930582) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3293511) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 7527172381168909221904) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368595) (lf 7822284272944942678060) (lf 14564368595) (lf 14564368595)) (node (lf 8523735119) (lf 1130531063107223622) (lf 8523735119) (lf 8523735119))) (node (node (lf 8191210140077751713934) (lf 3391869) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056383) (lf 109962706092076) (lf 2056383) (lf 2056383)) (node (lf 1008925627905638600) (lf 9298113881832055013440) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975260759) (lf 6124994647185017716744) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4764917767) (lf 14093884496544902529086) (lf 9076861016248450646038) (lf 4764917767)) (node (lf 101716168319113) (lf 918821190502998046) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 139654620758136) (lf 1646665) (lf 1646665)) (node (lf 1843409) (lf 1130494775464869902) (lf 1843409) (lf 1843409))) (node (node (lf 43433863553039) (lf 3391773) (lf 9076861052532334362712) (lf 43433863553039)) (node (lf 532497) (lf 105562780467216) (lf 532497) (lf 532497)) (node (lf 61028197523471) (lf 6641602578033813061672) (lf 61028197523471) (lf 61028197523471)) (node (lf 57731139051561) (lf 1130531060825522212) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 954862087049461892) (lf 3408215) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 9372062961325334003728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 1008906378532012078) (lf 65426781003847) (lf 65426781003847)) (node (lf 893033) (lf 1062963871671484496) (lf 893033) (lf 893033))) (node (node (lf 303139) (lf 711647910458277904) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 14362001454) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 1135024762163740750) (lf 1810587) (lf 1810587)) (node (lf 136905775440087) (lf 7969822176946659196936) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 109962438189188) (lf 16980582593) (lf 9002947946860493013028) (lf 109962438189188)) (node (lf 1053936882281627786) (lf 94568939372588) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15638012103) (lf 819740897712652316) (lf 15638012103) (lf 15638012103)) (node (lf 1990887) (lf 1130485979774369812) (lf 1990887) (lf 1990887))) (node (node (lf 9346855575561) (lf 3211559) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 9371657637358869921808) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465169) (lf 6715425583125804515368) (lf 5436465169) (lf 5436465169)) (node (lf 1117020816129196200) (lf 1044926383417786406) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 118208171532435) (lf 3440993) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511308765289750364200) (lf 92369580261406) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 122609976533143) (lf 1117009263874179118) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329415253) (lf 1098997064589541464) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95119098552453) (lf 11274616867) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341879) (lf 109963377180726) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 747672313188892680) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 7674674273965792755724) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1335435) (lf 136905775456473) (lf 6051207677487115059220) (lf 1335435)) (node (lf 126456052375714) (lf 13691543628) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295867593) (lf 123158724870216) (lf 14295867593) (lf 14295867593)) (node (lf 6510338079) (lf 698139315498287116) (lf 6510338079) (lf 6510338079))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 9002983986652628320312) (lf 80999653353768227677749252)) (node (lf 3154436111) (lf 1116998268757762112) (lf 3154436111) (lf 3154436111)) (node (lf 5167996939) (lf 756691601904173086) (lf 5167996939) (lf 5167996939)) (node (lf 15906676901) (lf 1130493676490096662) (lf 15906676901) (lf 15906676901))) (node (node (lf 936828446616682632) (lf 3440955) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759956) (lf 954842291477266448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 9298275998224501112872) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590573) (lf 1130537659237564472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8117414155484147122316) (lf 3228021) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516123) (lf 112161460944936) (lf 516123) (lf 516123)) (node (lf 12691900403601495457864) (lf 9150485880549023481910) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104664330421) (lf 1130537662861443182) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1155205) (lf 2089211) (lf 9002947938064399990804) (lf 1155205)) (node (lf 57728185999397) (lf 17046986878) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834057990151) (lf 117661971955796) (lf 47834057990151) (lf 47834057990151)) (node (lf 12986944728738600517712) (lf 1062934733606715404) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479093893) (lf 3424531) (lf 9002983999846767853648) (lf 112710479093893)) (node (lf 4362461201) (lf 1135023665269669972) (lf 4362461201) (lf 4362461201)) (node (lf 14832771277) (lf 918821190637289502) (lf 14832771277) (lf 14832771277)) (node (lf 16577798375) (lf 1130494776941264932) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801187861) (lf 3375437) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 918813494055895056) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443449557) (lf 1144008871808450604) (lf 16443449557) (lf 16443449557)) (node (lf 69826438094895) (lf 1071965571220619334) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12953313425) (lf 3506557) (lf 12953313425) (lf 12953313425)) (node (lf 1400987) (lf 117659287601196) (lf 1400987) (lf 1400987)) (node (lf 1117015867454554312) (lf 9150548940839411433544) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 113039213253971786519593046) (lf 7674584199774221926408) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 9740205138888510980100) (lf 17114783983) (lf 8560036937906308562980) (lf 9740205138888510980100)) (node (lf 828755251310133384) (lf 1134993975838007326) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745223) (lf 711654508266242076) (lf 57730333745223) (lf 57730333745223)) (node (lf 827427) (lf 1130512367651176462) (lf 827427) (lf 827427))) (node (node (lf 25840603750407) (lf 3522845) (lf 9076897090125446414440) (lf 25840603750407)) (node (lf 12282405043) (lf 116557896908816) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929432590) (lf 7895981175048344272936) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 108807751456828358694338600) (lf 1130534359360454692) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 30238650327059) (lf 3211609) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 10469359644) (lf 1515577) (lf 1515577)) (node (lf 103366625961301253300994070) (lf 918839882200645678) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1990771) (lf 1098992668690514000) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 864770297789153296) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 17046683694) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 9372081013107238862932) (lf 1826971) (lf 1826971)) (node (lf 140204310421687) (lf 8560181037701221892104) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 9597722763) (lf 139654890193088) (lf 7969822193439333613606) (lf 9597722763)) (node (lf 7315234829) (lf 1135001675037114412) (lf 7315234829) (lf 7315234829)) (node (lf 114912455614601) (lf 1144000075715166236) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 1130494775867523092) (lf 1990819) (lf 1990819))) (node (node (lf 5435957263) (lf 3326247) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593222676) (lf 7084306408210998558736) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 9150395800859894513704) (lf 5436448785) (lf 5436448785)) (node (lf 16040960235) (lf 1071947981182058534) (lf 16040960235) (lf 16040960235))) (node (node (lf 117658348609682) (lf 3539297) (lf 117658348609682) (lf 117658348609682)) (node (lf 101717107974313) (lf 105563719991326) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571222) (lf 1144050653250650158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305913909) (lf 1062977065811017832) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125906229502117) (lf 11543273516) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 117659958689846) (lf 12953575607) (lf 12953575607)) (node (lf 6241755165) (lf 891797947497889800) (lf 6241755165) (lf 6241755165)) (node (lf 66528440295513) (lf 7674512145478718750734) (lf 66528440295513) (lf 66528440295513)))))))
set_option maxRecDepth 524288 in
private def p37850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47260eb91c8a4bb1e84171872ea4b7076492652599352196c3df88530e8d495e0ec829f0426039492ac8f924a7269445d52518ad6114a927c01902f9493635780550429492e3b288170fe149260ec8123065a0854923c17111f60c964ca88ce83f7097424b8078829f07ec0a78321864a0ea419052458c6a15fa921c48924831a5c377523f86da1eae5f7837317c51e9609581508e5f1eac33887a48e571cbc337872aa47b1ab436f523b91ea24bc10980d721b148e635282088a7714ec2f5523780fe031291ac76524671a843d15231880a087a916c6a50412050c0a68023015a10da863d0bf245a431c85c522f825605fa914c4f7245148b685f9092a18f2024863522ba126425c3a69094a453035c39d9014a44f248c4c941ef83ae00bc14081eea17f489c85f88072121489e40588052131404e8098757202148960a6831ea44701fc0645221825601fc01147f3907e20f444047ef8fde19dc3f9521f83c24876366821ea43703bc138807f052d48663018605086d24861d2892d1241485e19d9215939224364d7890ca4271b1442f87eca4230a4414c8271018d483e3f687eb06a215f2906c07f018d482e0c8818b018d4826498899d93662672903c07f01d948160f182710045480e8f58064a3df01348f75201865e085286cc6bb088b106422250a1a1b2201c40290a0a1b342ac40590d8a3ff106402c8446a3fb0b7c1e251fb8ffa1fec84e51f98086054a8fbc1e10d921a028f4c749114d2cae22e91e8965347dc595877b165147de3be877f16a147d629b91dea3e70184477c8ef136622a28f8c749131547a68ec91e900c147be20c844523db01848f5c92f23d326c445351e788d2116c70051e589e6141458251e39e3e0bcc74c51e18a6226ec4a8c9af12a1477e24791dd807210d28edc68110821dac2f551d98832076447a892f042a1ed422351d7891a1bba8eac043086926de35e86f0913726dc44d89750c8526b61e4840e913b22744d651d3883211028e8c9b1125d34161978d04a39f075c0f751cd8d7a1bba3b3c8410ecd472e45a88f08ecf1d9c2f551c985e61a2401881f0a38f0ddc47a89b1122147160958152819f12742f884b08197032c00b80cea38706241fc80e3034d47063cd878b0d0146fe41d87b110a946f61ea8715109546ee4bd897d125146e641e860d0f2221428dbc561227223920adc1870c8614bc0ca415582aa00640ad51b5808610c28d9c01d0c6a03b2447c015111e22328d8c705095115ce2b985eaa35f191442d91ada1e225ca8d5c5790d9611528d4c697085d469e34c824f0de546960f0834104a608728d1c68903dd46865ca873f175924562a185b8912b14e42a285ea81d70214075488b9222245444588951346263c8cfc7c50cb61b7a8cec1d30c1207328cdc2e70789466630584cea32f1e6441b519585be0d528c8c1ab232203aa864c04302ad426e864909121261ffc84d50c9a32a42e440190c8a32b202c40090c0922745cc48951938ad611528c8c01d02fd463e1f083e50411463644a89610b3d44ee0c5913aa31704ac0c04867907e219a8c4c9951229461e0ef80450045461628e85eaa3070c1c18b83c4a30314ac2cf517f88ee45a2484c00b00022422461c9b3118545f67378e6d0bd545ee8b9898ca2f31a940228432a2ef1b1c22a5175803a03aa484c1411212167a8b9c9b311dd45c62a6859ea2df06ac078516d8ad611ec227516b88fa45a63608450a2cf15ac23d8452a203010418c8156919306ac880489991322322045c191011545964ca8960a27717ac1d7819e91c344ec470516383ee008a8a8d15111c1458626d915f913e239a452c8a511c1211e41c8846a20303b400e817c929744044a5515d907e087c36486cd10cd456e3678450a2b3078410f5157826205f28aac12b02f9454e5bf81bd16c9251e4a39151938a25ca8a7c14b028a008a8a6c1c303922d628a5d13d0c8945263678454a28f0784367821e916b269445a5145938a251a463c995118d242648488c2a2871b3c10e514192e625564e28954a27f235c4ba489f913e252a452c8a512e6191289ed0fb12e944ee4e289b492b725f44ad5139913a256289bcb91183206ec5ba49099366257a46cc909135e236289ac18d032203b2899c77d07a22122898c6ff0e4d1be635f86ee8def1bdc33686f8a25f19dc896c67b0e8144ae45089bea2531b143f64997913e265a887c3d3221d449e87889b4a24b20ec313873710a944761e7911ca247078c0f283c4a24312942f5511f907a0f943918850a20b20e4882511d907218043be8848a237442c2075119924e235e4dc88d6a22f07d41ee828e920f26e448351158b16146429a5113885a008a888c1370ee6152a887c6010e22212a886c1870c020652885d0fb124d44263da910785b20cea882c6011091440e3508434a1eb23b43a4c9b111e91d1e3a386750e9124ae06a90f49147228c49549819116260433551019332272a481c999120543fe0958022a1fb14742a550fb937226da87ac83b21e943e649290f7938a238287ac62903121cdc1fe885b034e43ce4e688e992fa23a2878c9c5138543be0468294a1db0f741484cc99386271449248dd8c36187c66448a191422372875c4f321d3186c32250e7830e17d41e481948c93062430f83ef0349191e32485c10c8d439627984fb1b8d) (ReplayFast.packedGroup 6 0x209483b512d8fee1b043768453081a1534330859f0b4218742f792b890430a84968481f8d724802033c6ff0e510196032800100cd1ee61a1821c8ebf1b04349873d88ee1bba37dc7af20e241b420c804d2556416c35d86fb0e7a4abc35f882120ca4ac48238065115e22b44918971127223f422392a70a9a0c9c95d927d20e91cf602692c1103e20d4030907920ca22b4197897111fa4a9a37dd06d0d7644b402684190d264b2c83286fb004a00a493492c1205641bc95784cd086e14ac39e92030a9a154c8c590468e7b01341938345254e411c47f85531246475237dc6bb03b2013420c806123de22a445788ad1366248c4b88983127223f422392a704261d7c83c87b90cd61bec39e92c68ebf1aec0ec821308321d7a965d06d0d76013420c92b1208e4b2c014902b0256019445788ad124625c449c88fd088e4a9c96dc54d25b30c9c0c052cb8d760764026841900c247bc45488af115a26cc4918971130624e447e92a704260cbc96552aba0e24aac836804d105e41bc03288af124624e495192c8a55741c436181e120da01343d792ab20de4b5e03288af124624e410f92a320f21b0c20c8351208e154c22386b325a341d495dc6ff0e894aae83886c325ae1eba896d06d009a1fdc95d906525b2416c0ec86bb25564a9c109832725b64b0495786bf225a4b4296dc6bb03b2013495582130fee106403091ef115222bc45389b3124626c44c1893923b24b2e83c875f8d7e4acc33d875f0cd61cf496552ab809a4aaa96cc7f70d261b0c12986f0a5771fdc0268419257641bc9608061115222bc45688a71366248c4b889b1130624e447e92d920b6076435d90d9254e084c8ec832720f21afc959875f0cd61cf48969074a5b34aec83786c30fee4b5e34991d6a4ff49fc39252d58eca21343d052d38fe20d4482347afa0e245fc3d752d1854241d2964c81920f14b0e2bc9046a3ab25942cf47c78a5e475481547c388ee1142330c7c70cc21f0a95ccecd104a41dc3b087c50f861ac48d74b578d822d5624084508f5f41cc838906d16aa41c402692c100c222bc491893908321ebc823926720f24ae402690712582018445789231272106496187f7088e153432a848d0b79286602192be8f5f01349608061115a25c447e8b57064e4a9c82d92c3115e248c49c88a91366260c20c92c920f21adc22387af0d864b44335848d14314b4637d86fd25971d1483a52a783b21aec10a4b57a5861fdc02692c100c222bc491893908324b2c823926720f21afc5ab92a720b54b2e45489b31306229c4d892caa59f1b0c8d252cba59641e435b91d920b64b363619158a5971fdc20c86bf259215b482d87ef0fe2076435d875f0cd61bf442f9074a58720bc96152a985822f6a5abc6c3256a4aa43598b5720e94aa620c84470a9a4aa2964c81f06a215b4954c7ef10be4aa2960c02500524b02963d075258b1af43a252c3891a3082960d02b0a821a5c95fc48d08694ac60ec832d255b0854955d2ab11e92d56836804d20e641bc5aa92bb20ca4ac482d81e10d86094c10e834325594ac6837906d009a106435d92af25624aec83283450d7e1fdc02692a700c94af614f8212a5771fdc026841910062024032907920ee22bc45686bf0eca248c4b8893911fa4acc82d92b506a2411c2a9844725731acc95bd07510be1d1a95ac4190fe2484c2a690750d66111a959c41903b21aec10a8447064e15343f852b1a08e154c901d203088d4a9e35d81d9083222a445789b31246260c49c84470a9a4a9c3f852afa0da41bc02692ada0f2480c95152ab9362229c0324ec9926e4a3c1094b55a0da2d5482d86bb03b241bc026841900ca22bc456892312e224e447e92a3088e085410990790a9a0c9c1508ec8a54f19ec3af87450cd61bf483a4ec9a0ea217c9454b55a0de41b40f086c316aa094c8d2821d208e0d0c2a9858117492d56836804d20de419403288af124624e49519079114e26c446588ad12e2245c4b286c303c22d5476492a6a5531d3c83a4ec9a54641e40f084191d92154c221859f0b42186c2f7921d064e0de40b9840d114a069a5aad06d009a41bc03288af124624e495190790d8607845aa92a7a08e0d4410f52a5833200ec8e252a388321adc2a8844696ab0344836804d20de019445389b1119622bc49189651272106402d855324ce111c2cf90790d6614ac83a906d20de154c361869716aa047c836906f0aa6078401f84370152008c0908171064e087a5aac81903c22d543a387e724394a863698260a53f048c0b6523b83b248ea92dc32d100e0bdc8e3925aa53b1abc196880b24b647c4946529b93624a664538062a52f09945ce52958caa16e2949c7f70ada4a4632a85bca51f25c447e512d90be44b4909528d8d0a1b7a945c6c5225a1fd2944c5670aca17aa943c6df23a2262a942c34520f14a0e1508212a5031c9c93fc67b0f4149f6359804d115e248c49c844509ae49ee80192798356060a8eec85f0fdd2d5e42f912e8bb32d2c39b8b568b0711e48ee45818b0217642c152778a3a15fa93ac7650d421a02939c6a10a7e477a938c04902e20014031526f807649b60cc920ca4d70cd492d52698056009c7fa4325864a24d2933c6b70ab6111a932d23d009a2644031926392e222b21adc6cb08a50d661ac83b106b5498634a882b0de9497e34a882d0de9)) (q (ReplayFast.packedGroup 6 0x1a5c50c531da0e21a5c98e49a191fe1e0c49189a0a64306ac0bf531da4fa4c747df905b20ca08ac35d805903b20dcc22b9071264e400c14f821311f2269445d93250dde1af483a84d701ce01f49905327a4fa4c747df932706e6115c997c111265b01cc995c01725bd4ca60888072a64f41c434b927d20b60164832822b208e16ec47f892312724c747df86bb08320dcc22b9071264e41e42ad9249089240ac98581112006135c8e69074a64f0dcc22b86f920e14c9607c9321a5da3fd298ec37308ae41c402d825f0d2e1bd435f931d20f149f693e932120dd49f61b9907108c249f2991c2550ded49f693e8fbea64341c436191d69433150450c531da63a4c7e32a85be9237271448d83a4a63b41942a0853f20560c8483b82f70ffa2fba98dc8cf132a22aa8ebc69723ad4c6637486808e7b1b0439e5317864e105c1ca52bd83b208b495e530d8aa64c3298ac69300cd4c4e35984d708894c3e33d8744a61b106411886bb25e616ee19692a686e741c42dd8fbf260e0dca985c03500e50dce2dd8fbf20e20dcc985825d01ea4c32985d06d20ca4c2c82380f5261e4c462488072a61f03d400b80331fea03e496f9002a61703d4985930d892201e2985c057083203d4110825520b61aec19692a711fe248c49c84470aa641bc24b9309807201ca1b9c5bb1f7e41c41b993078d821214228530583c2450a981c81f0ec21f1496588fea5931f6c1ac43738b763efc83883731062124496452f5806a01c2593d2f11fea04445939002a59341b4832930120b64bd4832882f20de088496492e580b24b92980c25525ff00e403b4be5a056419483b832105ee2f9297dc7db0b010dce83885bb1f7e0dcc24892faa50b15342a8928503014bee12e86f6964f08ac59352f3a51e111a977c0e724a624ca1b9d06520da4bbc1b9904725e61bdc24b906f25f24bec82d52fd8cde1d1297dc22b17522024401907720f21a5435f86f0a5f30784361821aa5ef17842ed857aa5eb08ac5ce52f384aa416c2488ff515b20884593811120052c9e35d805903b2106414f807d0426495c47b88ff034226cc491888d1272111c2a6922f02fe40ac090802d00290dce832906d0832015c979927d20b61aec1968373092e41bc2a98447126e25c447e822b254d0dce83292f500ea2c0459e8b2d006a0dc41b98b27165e0b7c1ec831aa5eb416c8328111200608ac14f8ceaa5e7015c83284190442095482d81d90d760cb410a88ff124624e4223854d0aa641bc24b9290a5e300cc08b8070a5df124408b8ad8a5db00cc08b8072a4fb1b0c12a849124f91f1e4d888ca8b771f1c2dd52eb865a0852956c03f25594ae632e865b0cb2156c9338331126e4ae43e252e98ada0d140c152e7868a0e52186c30d06060f12972d2a3251e207e0ec881ea5870cbc19692c320f14b8e0918170a5c306640e652518d82120492852df835603b296ec67900454b5e19388c8a5a7106419a9267254e4a3e9478936a5a3013407a80fb0202400c7fa92d1126e25c447e92a7064e0cd44649046a5a310649339047258306ac90352b38d2600fc23b92ad899a10ca936c1011fea00a481584cd16a9480e26591d9897617aa39ec6970e7946962b785eaa2e346cc2f5512d81ea1bea5abc6bb08320c9c1a292a7208e23fc2a989231272111a325c64b0b792d5601d80f501f649b480147c781ea03ec08090030df63fd23afc1990076031a37dc07f01dd16ee83886fb0b76480c2dd8b570b760884341865f8d861bc22ddc65f0cb216ec8d290790ebe416c8b8804b065e4ab23afd1a50b761f1c83282530ebd1f1e36191a50b7647648368b5520de019445788ad124625c44b289ab122e41e436181e10fee1a0c8968327043a1bb43e391d4a25b1b0c341912d240147668d2907923b241bc41092afa3d601928ecc82f0b75469640c85ba8f971f2c3404821809a4a8a2ddc6830b761b0439e434f86920d3c1e245bb8cbe1964836804d0b761b0c35e86bf20b641d495792c100c222b44b888fd25051f0e37f87af909a1c9a1bac2ed06e916ee83685bb0f5e1f0c82d804d00ca197c32c88ad12e223f441082128f870784837906d009a4b5a3d7c68323ad16ee8bf865920da01342dd86c30d7e416c83c92af2582123403088a71362476461045bb809a41cc34590770cba19642dd906f00ca22bc4918939254641e43b2865d0cb222bc456892312e224e447e8447256615342a992d320b516ee02692c1091a14fc03088af124624e4223854d0b751bee83887af0df51d7e41a906f20f20784361821d234a0c9c823875f0f8641b23afc6b70ebd4b2e49189aaa58f26cc4c1866aa57325c44d452ab83c208724d1c9b113451ebe8bf87aea4fb1a5c37a5203848645c23d7d06d0486419411087af16af08b482d475f809a10642a9875f088d1ebe026841903c21b0c8d2821d208e0c9c1a1907924ce156c3afc92f126a26c44ca88a7119e017c00281708df741c43d786fb0ebe2d5c8b8c83120c92d5e3af87f716ae41bc3498065115e22b4491897112ca23f4901905b03b2012c8b89077102a207c83c51718d8211dc3e3c4530f8e45c2901c75f0d820784901821d0dda11423e3c52b0f8d44b63fb912d06f1480e5ab906f0ebe206483c8065115a25c448b88af124626ac4b287f70d821a4c1938379225a480623b86f2a3ab) (q (ReplayFast.packedGroup 6 0x25c44d889651356245c465859f0b421d4c1bc81730bde103430f8661235e41e43ed87e71a414c6e024931726364b8a95ac00508d61064356804d25694c7e0cc8150a63b1a1c402923ca55f078495753178052018a974d2e9000a1d4c8bb9074a5d300147df819d0b0e1b4c836849925d2098c002824708d62e72974c04d000a11ac98e92a323d14b662a98446a52b09a45ce5283902641da0ced06f25b220cc0ce48bb8d9e1b1c82d907506270764941419da5b20c4c837819d1f7e00141239065117616bc2b4856b20f2411c1988b9922b64b2245dd2d9062641bc7df92e9205611d483284530d961b3c83c905b009622ec94a53018d8e114a974c31320de11d42a08043086a19b422652d9862641bc0ce8fbf25b2115c974856920f200141238ba90ff241dc32a853f0b7d4ba683792d908ae4a4295bc04b256e078482d52d9862641bc0ce8fbf000a091c23a8b9c92b315742e68959135e25aa968c6c7264d4ade025804920b6411c957c341228549a635792bc8b73020c2f54313a0de0c4c7df906d0b721fdc0028463048e00a49328687252916e68378fbf20da0c4c2dc9047009a001423182472056206c83c8541254a3fd4934810100c222bc491899325a24a564139076967b040403045b9809a00142318419263a499c1c9c81b20f10c4e7df906d009a001423186ad08320674123839320b62cf483283130a9a111c49b897111fa4c5c9534313967a41941c9905b20da00147df8463033a091c9579047062640ac01485b920f24adc96890770a7e4a52968c6870ff248f295bc04d000a118c123899112e222b496880608b73105c9734313a55e411c59e90650726416c8368fbf009a001423182470256150402185b9238a055c18990770d0e4adc83c87f9247a262c4d888f525b24a9a95bc1bd25d14abe1c9905b20da3efc002824708c60134949d2d3249741e43a992b6967b3efc0ce8005048e00145d48807100241dc83c86a10a7e4b549804393800a41b435684191f7e118c026931f07251ee636687b887274a4c832906d1f7e0e4c59e904687274a4c832906d1f7e013400284630832067498e926720f21b341a18393072a1fbc92587f107b219c43b6876b255e0c8a98fc54d256b4c742235293a0da3efc0ce9293208e01340028463048e4c745d48807100241dc83c87650d9a0d4495a5293809a00142318419263a499c8f4d0790d9a464e00287570ea641cc83a91718dfe217c3a04b3b8e0217aa0cec0050da609a441980050da6098c8f49047033a2cb63679192833b0014369826923d2411c13181e11f7e091c7678ecb20da10643568463009a2cb459e854d0b4e111c49789b1114e2cec815812b00862d548e2802300c249a40ce808325112cf6026800508c60d040f08181030604ac8158b3b115e06ac491900312724c4c83a86c9043d2cb6026800508c61ab420c8341165a1534223892f1362229c59d931f20552cee026800508c60d04123802900c203d407d88c920052cb62de8183038206ac80180fb16762cf459687b5252641e25aac04303c23b3c76580f501f604048018ff500fe2d5401184cb097604bc8b8531f8a824c7a8f4d1e908ea47a422b8fbf00920014369826904c641b420c86ad263a499c22390790a9a0d0c99852af800a1ab420c931d088e15347678ecb0a82010c2dc84370c5e48642f584b9260147a67df80050da609a413191e9064e4cd49575227a44e22ba99ac049000a10643568463263a499c223907926671534998c7ef10be4c9e3a99074a63b00142318247125e26c4453930380c6019493693018eae41ca8f4d1e9255f456c83651e980920014123841908c62fdc1a1838320f230245e79267057e4aba8d2d1e900b915d62ba91a4a4fb03ec02e52478af2114a8eac055249141c6305854a86e708c402586b90ffa4c0a002d071000a1b041b991c788ae1142330c66106f20fc44d2c61d235d22ee17b87fd001d0016836837308ae41c400289a5106a22ea4d2c00520da26941b9906f20e2115c2308fbf20ca1fdc980905b00b21aec11591c720f21544197881f11fe248c4d587c50ec247528e3c81920e12696002882f20e1003e118832f238e207a002d06d06e6115c8388005001e22ee83784611f7e097497f48b7936222da007d071001e09741b984570dee41c2007cfbf20e20dcc50c902b001e1b0c82d86bf20f208b448890470d4e01340ec86bd20ea0a8410988f9134a22ec34b8457248e00fc7fa810124fa06840d5900300fa039293ec37308ae3efc8388697001e1b0c82d86bd20ea286481586bf20f208b44889047248e006433a8ecf1d9605fc2b2931f002e14f421684a90c95491e7678ecb086610d430585370c9612e43a7907292230134091859c8c974a2432585ea8b3b0cd42ad9247254d0016836931d20ca49f482d906f06e611847df90710d2e115c01c8435086612ac0029047045614ac35d80590832003c35e86bf20ea41e42a88803065e207c47f88f5124626c449c8965122211242ce837909ae18ec2059003035604440e9400f86e641c434b84570ddd0016115852b0d76016419685530b76492447b88ff11ea23ec81589b3124626c44ca85491166259448888cf20ee05c40b98809000a003c0d0859d06f218ec20581d303a203d408b819301423fd298ed31d20d94c9601a80769433) (ReplayFast.packedGroup 6 0xcac837845f033a087c01a905b043a14b483282510f7201c483c85512546312449785811362232c4ae91808a5b0cac836906f043a001422f8c21033a09145d4806f15ca0b0c5ed421d833a416c002906d065641bc22f821f006a14b412887b900e241e42a892a3125e26c44ae859f0a56232c2c0819d04a22e940f0800505a61d4c6089075070a1b2410e48cb86824714411c1b922a914b6836832b20de087c832852d208e0014356841908be154c223893712e226440f082450ea648f483a92b90d92487483c452da0ca41bc836812b0a5a24dc4b88991000a117c3568245247a4c7494687530d0641dc83990750a921bfc864878923ed14b6002845f0d5a106422392a30a9a41e41a881808657087c2a0819d23be1a74839875700090c9625284ce843f0014836902b043e0cac29687f70ffe201483c90770eca1674002845f0d5a10641938345208e154c9718325088d167646580048a5b1674002906d0656117c296905b043e1ab420c819d104626ae8238553111b22342234823935641e41a2800508be1ab420c819d104625c449b9333088d26ae0ce800508be1ab4951888d926e25c4411c8fd184207641178ba9042601bc1618ae48b3b41b4195821f20561674325c81d20f11676002845f0aa24a8c49789b112ba167c297882920ed0cae0ce906f06561efa151c7610ab60cd4151432b800a41bc836832b08ae087c296905b20560884325904702461674925464b833a001401c8ecf1d9620cc3ab90730d3a47d48ef84330a7a12e4325432b843e41bc296905b000a41b41958823208e2234117929d0339260e03888cf802e03ba45dc6c51175223600282212525208e3fb906f000a208c83b87f920f20d142b6933090470674939906e865741bc836821f0a5a416c195819d0f7f00e4247807686570674110832b208e4b4c83c8823091e3082195c22103b200143568419065641dc343923d131626c447a892f042a084c2238327053e153493d452d843e40ac002906d033a09443dc90790a5a41bc22f85510ffe4a8c4978935136226544ae88cf0b3e14ac29790770d421efc193834125c6411a3dfc19d04a20784002821d0cee1b2483a88290f422134957452d833a087c128852d08ae4bfa296c19d043e09443dc907920560014836852d0ff24a6a296c19d04a21ee483c81e1000a1ab420c87bf208e048c2ad9267126224dc49a89b312e226544c189a9119e05c4193821d0d9214b483a47bf833a196e12881e106820862296c32b20ee1a1c3b087bf0e6619ac4198a34865749cc0ce421fa0da087c837906520560014356832b20b608cc29690470aa64922296c19d000a41bc22f90650656416c01c852d00e203d4593452d800a4a84195d02b20ca47a4002880b08be06742a892a3126224dc49789b312e226c444688b3132226a44ae859f0b4214ac296852f20ee1a8401c84370956067401c819d000a1ab420c832b00e24bc407a81111fea400c016824500fa27dc00a813b01410cae0028ecd04421b7c32d87530f8a1efc19589a4843f087c5f243938466496a151c1710f8a4b2c469421fa05641940ce800524e641dc17b83210da6087c82d823304c22e5a10fc00520ca06749399077100e2fbc1c99065033a0014836927320ee1d8422b803900ee01cc4038bef0b0e1ab4766865502222fb4801864712e627144e1821f04420c9c1bb8bc912320a8c152892313561f043e2862310b5087e50492b50b52477c336821ea56b2fac21d8be8a56308cc400881f23e21b7a957c74d20e546460889190a53b123c5ce529ba4e641da5f2c19d091e06749398be48f7307843dc527190664a4292cc975129f26e44a751af866a46ba92bc41925b1151e3b385eb026614a229dc5470a75487602180050dbe4a34341868720e641dc3b2854924ea10dc38b88130f41450e35591429f7f076410a4ec983b21abc9754b5587c20f12156c1d926260ab476448bb90be1faa456c0f700c119860f083512439103634d92d4833b3efc0028247033a11ac974854d256a41b42068b55256e198482d86af1176411c2bc90790ffe22b498b902b235e0c9c8aa81a10356400c07d9257000601828d7c6af03b2085447f89232287264c4d5919e915b00143578247115e22b4491897113261b7c3a9925920e922ee00282470a9a4ad4836866120b64adc2359303000a1abc12388ad12e223f445d926b232641e2330c00508d607848a192af064e19848238923115e234c9384b55881a3efc0ce92e90a9a0014369826316aa46bc823526d8086008a8d7d2b520da0d048a34b55800a11ac1238049235e019498b8b55205546be2a692b520da00142358247115e248c33091469a431b3c8c948cba4264c9a330c9ab13260014193834320f21aac3ff919e881b3efc0ce92e90a9a4ad4836800508d6091c3698ecd20ca09a420690470af241e4465930520b6012c961881f11fe248c33048cb800a153495a906d20ca1034823857920f21aac405846b048e3b34193888b06f2198449188af05ae0192330c80b0d56222c4b289ab0b3e16843a985ef0cc110362a692b520da001423582470092103482d81d90d5e4b0c94e92b1042a41cc47a926d253510362a692b520da0014235824703c2450c193931b205610345aa8064881b0c9c02480051016153423582471d9a22bc45688a71246)))) (q (q (ReplayFast.packedGroup 6 0x155c918c643117e25d2916c05316ae0a94977521d85be0c6a907c6cd043547ee2a48436a3eb19d439251e98e0e020413b51df84564b928eec63b03a1472634a86bf102a1bc28e2c4070789470e31d81cea37f459449a51bd883e054a8d7c69d086d087602a821ca34f241446a500580a240128d1c81d23b9467e3ad8004a327163c570518f82c2223a5ffc3310aaa2ffa45dc765102622ea831c81320c546060a38134a2bb1a1c40386dea2a73efc9478446a29b150421a5143853e084a448c89101cd44ce01c869708653fd614f8ff4a23f0b8409a4ecd9d9a41a411790589123494c448510f91d61732882c07d111d43662a49102a0f318dc0db5077894a022a763cec51d8e17aa825c32d065e412a83ac58f183941ce028829f0d5e084a837c9c320db4a3c593506580a6416e35d829f1d9f3b3c4e150478d3a10ca815c0a50045401669086bb053e3b3a801c4d309a240127fac0e724aa084a767c939043e084a766c2450456417a595c6c90435231e41791d6802b231c00a44538d9e114a4e2c6b91655056e2fa815a93731b3490749b388c649924d8c1df245926be35792b0855b1acc156400f8096003a4d3c059261926660f0915c932b117c98e4989808e49a21b9c32f06e5261e02592bc930b0164969497d8832499a2ddc0590b7525ee205923e92e31fe48fd496f83ae468a4b6c839237925ae31191be819f139c0674969a29a454a0cac1870329069e0c481a683db075c0f641f383ae07ca0f5c1d703d507c60eb81f0832f061c0cb41a9831206a20d2c1890349068e0c481a2888f1064223421383b2084a108c1d90421215e41d885690bb20ec42e48599076216242ac83b10a9259e41c910e925b20e4899484990722122221c4190885112620c8448909720e4425485b9076216a206c8130819243e496890e91d724b447548df925a237a480c97d120125164be897a924725f44a2491992462462457c923115d225e4b8889692c725c44b1493792e224da468c97111a11a464cc8690928726644a1493d933224f245ec999117904a64d78128927726bc49d48bf937222fa449c9b9112525064dc8940920b2714482490b938a242a4a6c995134d0b764d982dc84df26cc13748b3936622ca444c9b111111a464c486908cd7261c335491f930a19aa2e6c96f0b9924764b585cc920b259c2e6490192da173245fc9690b99146e4a6851a874b247c1d24893923a0e9216ec90505b909be480826e825322fc094401591260052448c891002922264448014912f225c00a4ecb909a1a6c9404ec98cf61c9a690c6bb00b22f96269844496af014c9894b2780b24a9a410c461104128d60f0923093ef077c91c41ef8d1a07ba4e1c05921b126ae31491c2932708fc8e4496183be463a4aec6c3234d04d60c781348ee321043b8427783c609da10dc1e10435067e0c5819e8413077c104420783be081a101c1df040508160ef82048433078410c470990861c22175c1e505d506de0c681b690a320f4428492f87ae441247ac6cb248d234e308911e8533130c219421587720ecc1aa4005853241b410a805320060674088829920da08540ce800511a6014c801932b00e1234e14c906d042a014c801819d000a234c47a806f119205ec07848f5833a0a64836821500a6400c088819d053241b410a805320064cb400248d3833a0a64836821500a6400c8c8800488831ab420c92870881232e088916e85330a64469488b910a1e44441429988f20672002c005208e0a6402b906d0d9e11440ce90470532015c23c906c8533232c002821511161b3c8e3429385260eac14c48cba08e232c002819d00ae41b43678822919700140ce8251042a11e4465482388f21142002d04720b6001402a821511ea115c411906f045e1d4c83a892f0d8e115483c854d0ffe46ba497c055042a1b2c8c948ff8d96114247ac055042a234e22892d10009232e97f819c90470154411488b904641bc8238215033a0014832880b1116416c0ec86af04660cb492688ff124625944c986df0d0611e42c1852b0b3e15342aa835b20f1223601c847900ed222e0029065048a208c83790471016067444686ab0aaa0cc4445914306ee248c17688d325c605c48158121006a055c295859f12c2258c4ca8971131e26a48cf488da0f2348410a4823833a085400293270c97120c2cec6c708a114b6241856906b50cae34e92ac842b41b40ce8005042a1fdc195906f08be202c3ff880520ca41e483b852d0eca416c2ce822f16ad14b612887b8843f248c47f421d84663b2210ac00520da0cac837845f033a087c3568419043a14b44d58215000a117c0ce86ad083204ac942888c842b001422f8c2103b21ab40ce906504662ea4972806f20f22b94325898b136223d491d8ec9042a400c96b90468c97001422f86ad247a4c74946868320ee41cc2a492d48a5b0874002906d065641bc22f86ad083214b441190470aa6111c49b897111fa0014117926b0c95208e296800520da0cac837845f033a087c01a86ad083204ac9428447125e26c44ae859f0a5647140ab838d0702208c038452d843a0014836832b20de117c356841920ca08cc29690470aa64bcc764452da0ca41b4195906f000a117c10e823325ca41e410f86ad025614b44d8898b263a4a0a296c1d9083223d4497821525b6111a10ec00520da) (ReplayFast.packedGroup 6 0x42c7f58ffd004e017266dd0e125ae42dc359810b1fd6013412e869719b6423c1508ecf0426433447e848924c60a6403080271ff9336e87092d7216e1acc0858feb009a0974986907b19b600ac94e90cc99b71a5c24482991ffa042c7f5907b005601844549173052609ec97581eb19b61a3c12990e321520bcc821931b8086436214cc03f05314b7e08a92dea627094c92f531182163fac2338a1921ad4c3612792f89feb1a5c7fa43138d6a0c4a96bd0e122d64b5a983c10b1fd60094015802920f6410c981c2590d324bce1878206a5df45fc85b52e9a5c6438c95ac2f525694b8e34a88250ddd4b5e3aa90cca5a3214c44252cb821601747f552c38e92261a95cd26300b94ad634781f0a56320b487152afa3a248fc8b79056a55b209487141038d66009c081929d89a247ba934c4a30e1147ae36086f2a1eb0b7c1ab491392260dda325c03f0c953fd623b843292671b3c10d46a983f61112325c10b1fd6115c22e929c84bb042c7f5825d045a423a12ec22102163fac12392f921b907ee8f5805e821724cc87a810b0442097408b8078821724cc12e810b216e120c976410b84ba24cc32590a90216437408b81fa84a31fdc934410b84ba00cc32590a9256201dc03982510232042c84790cd203a116c802425d8c9642a44998ffd0d52415c7fa822104ae0974128907b21ba423c13d802f0d5e01544b788ed0e92450c80e92ad08ae120c0378163216d4ab67fa82210c9642a4128908f0d52415c02a825d21ba1abc12b907b1ffa00bc13d896f11da1d248a1901d0eb6433408992e29163222445880a2a4af044403c50f5892a125c95646a99ffa24cc3df864b2152088412b825d04a241ec86e908f0d124bac476874920e6407492a8933092a044c996464b92661aa424b93090c963fd63df893299ff0cb45cc464b8d52095484792cb01ea43d467f90cd12661aa424b864b25a201447fa807d258543d63548237045641ec96b908e99ff33fc87092af24ae423c11589330d52125c325851301ea04640898ffd203a45ac03e8051216e135c7fa4cffa55e495c847822b12661aa424b864b19fe1fdc35e86f70a261bbc12d811902261a0c83d8ffd203a4bac02890f522854abe3298932a4d3194c2de525792661aa424b8cff0fee4c8a354d0dd24ae4ad486e464b926649a486e86a90d5a438432590b6a4d324cc24b8cff0fee49a4991908ea4d324cc24b926899ff24cc67f908f255e437424b92b924d31aec93452b9a5724ba2975c02f04f6473a95cc93325d641ec34792b8a5d74abc86e92f312654ba695790dd19fe423c115835f12664ba482b8359065a4b6c47b917325d641ec12d882f1a114bae95790dd19fe423c115893324e62864871904305ee4baa974d2af21ba33fc847822b1266494485b805925d240748a188f722e64bba979c497006e096c03b52efa55e437467f908f045624cc9398a190f7e438c821825b05ee41ec975c03103e14ba695790dd1266125c99752e3919e01ca96dc055065a3efa957c933255e42dc2419280a5ab15ac22752af9266123c957845b219a047495ec6510a254abe499927321c61a1c2478cff211e1abc11586df13161d2496a930899ff24cc67f90dd255e125492a52b9a4e6438a957ccff21ba00e40399257823a4952929c6a3040d33fe9298933092e095496b86c3264a41ec9309043046e438c17c882f19fd494e499927305da0d7c871925320f60c8434792af24ae456c85b5257a0f608dc92b825521ba4abc98592b908b64af295cc6ad247a26344c5917323a207c4000802f088a3ff40858119203a134c8665257a55e4c92929c037049a4abc03b493392664ae486e925724a549ee2e7857ea4a749ec92952d98cda081295cd307126549ee49992b900de49ec83d825b2502437296ad073259524ce93d907b2572435c85b893321ba117c96a8221049a423c965900525794b569579253a4f641ec6b8c03700ed24ce95790b724f641ec95c80f521ae096c34c92d7211e1aec02c92d508b243348bc81130232142c80e8ffd0de60a7c03e86bd21c2135c0738d7124a616344998448a5ab4ae496592b9257a49ec83d825b0d324abc85b92b901ea045c96a52d784b64be296ac4d31ffa01f491690e125a71af437952cb82224072957c49109164ab293dd2b9257a4b2c82b92af03ce4ae486b84e3022e3ff4149827b24f601bc5c9527b9ffa09ec0f3829324f54b2e95c811725954b462699268a5974b2c0f390d71ffa0a4c13d927b1ffa09ec0f3829302ba4ae486b8479092201bc85b858121ba154c11d8cdea4f7433493d8bb6a597047495c52c3822e3ff295ec11d21994ae601c92b52622437295ac03925694ade15b8212a56b01cc958c48b24a94abe11d8223046e437484792cf21514ab692a90dca5031d4c94052a789ce2b72950c4c321994a76866869705314a6e0198072a527154c22c8446a50f00dc14952858ea64382941c6a5040d46363528204926b463449a52818b3a438293dc46508b24374934d169216d499e01b8070a4cb00740ab525b8cae144a92bc47f24ab1d6c866524d8d5e08d4109524b809608d498b41638d7601640ec84190e9247440778b27088e01ec0b188889d9f1aec02c82a109a23b3a924c6c922b1491e2028356a3a70bb40aa51bfa37e474a91fc05724ad48ee36492baa473)) (q (ReplayFast.packedGroup 6 0x18c45391d1247e4afc86b4133803a04cc3b886810e0e0f140da80f2825302840948cff003a23da67fccdb01422cac84786bb02163fac0258be5208600a412e8063114e4744223854d0e922c9c1938129035606125f2c80721ba336c595908f00824c0c094812b0d76042c7f5804b04ba02840d5932122aa1534193915290cb01041879282900f201c66d80a11f363e5c4c4830106161d1c43283c5010a03bc5d2c75b022a43324c4c6a511570114103480799b60284595908f0d76042c7f5804b04ba3e6c7cb90a90252201c821802900c6229c931874923a226443528b27088e0c9c2a6915d21c6262400e88ab036a06124c4c0a111ef06ac07948ab802e02148c18206900f0974050810b1fd64a0409590e3100e1a1c4d980271ffa01fc8c3444d8d4a121c14c412999b62cac847905704ba42a41ac8cfe81cb03d495e40a1974a0394847810b1fd64074023804301423ff4226812921ae28642a090dd115641ec01588f71312018422b8469254246d24c4c10b01f63faa47bc8a70e922622455c0e5211e2e94021844d0252435c2a080a11ffa4074352932f035e10d426190b708ae4014866444d974a0394847810b1fd6089c118823520f642a498190dc825302847fe8ba5203a042c7f5844d21ba438486680fd262204a2226c10b1fd6407423580fb025304a49994319a1c60c642a482db841210dc153c0c302a904a6072908f02163fac80e88a70e9204a44c490dc825322ac8b288a723a202847fe8ba500860394847901d19b61af434b90e1219a4c4469090b708ee10d4295844d0a9a167c3fb91cc81432e9402180e5211e40740858feb0252437411a86af054e436487186870142435c2358805115a489c36f40a1825243745d28043054e4364871868701ca423c357810b1fd608d480e80f700fa150421a84310d4a12ac83d80a111ee261a050c10b1fd6009c4599173014207c40c991d2854f115c15342ab8cee4c3a153c0e5211e042c7f5901d025243743578235115a4b0c4534129a03a042c7f580f7004e2e94072908f008e286486b917f216e1aec2308129091243340fd8be482532e9450c90d702163fac8bf90b708c2039484786bb08321a5c66d86bd203a03dc03e8027008604dc0ec80471f2a3e6421984ab0de6088445688a9114e22cc447874923a2028c0508213164e48fc22383d3054e0aac16d854f02520e9298ec03d04094ab617981ea974b410c5d292ad21b94bbe352931ca55b0394847810b1fd608d4014901d008e03ec8d29072974b4074072908f02163fac07d822d0052011c02e88a70e92450c35d92ee81cb042c7f5901d008e336c07d80e521ba4ab48549307259e094c99f905721c62e9482192cb20f61a644ae89b708ae1fdc41a805f21ae22ac29791650b3e154c99a52cb84721a3c17c9322974b039486e92ad2152094c9678cdb0d92042c7f592cb20f608e45d252cb80824c0a5d2c69714321bcc23b8ba4a55b039486e901d19b61b249a1907b255a4d0482b52ad81ca43740858feb04864d0c83d802b203a011c07d92cb115245cc95a90e30d2a336c36481e1266e0bb4179904302564ab437793391ffa0a4c13d8acf0912047a956d34320f6407407290dd02163fac121802b008e03ec96588a922e64ad4956534381ca4c3486e4ba5a1ae42dc2c090570aa62e929a0c10b1fd6090c34b80fb008e00ac99b82f325960bd482188a721c628642a4804323a2435c21a845708ee122485b90cd0aa6134c221533f8d2a094c41689b6a67b0f1499dc76905d54ce601d8549004610dc0568158a66f042c7f58243005603ec023805d115245cc95a90e3114e47440f881eb0cb209ec7fe90e1219a4b8c5f2c10b1fd6011c22b847717ca42da99ac477216d4c8e0f892b9a57223ca940c0410d460c6410340e581ca2cac66d40e581ca45362a390b6916f00fc2184547a5021d6c128c473219906be23a914c81cb042c7f58247203a03ec23186ad01ca435c0d7802b004e41ec7fe9337098649520d7c6ad02163fac2318247203a03ec8f784d3219a121c0d786830d121a1c83d932321c506be0858feb08c61ab480e8047048e03ec03088a723a2111c2a691ef09a6433424392631322094491e40e582163fac23186ad203a03ec99a88a723a248fc82b8cdb0d920394854834122b103960858feb048e407402380fb08c64cd49318991132a438c35688a723a2111426990cd247e415c223854d1156459445b88a911661b4c1af880b04d2039429585450a72168c31d8cdb0d923e6c7cb81af0bd61c143a241af90c606bc31c40e5808a1a840858feb01f6011c66d8f9b1f2e4cbc21a84ab0a0e12fc25a84c30a8e3ff44318639004e01f405181a1056e039299bc10b1fd645e499784870a82433482184d3005247ba99ac2212667042c0328feaa6631a24975532f8d4a011421b51b1810646c2996c45726571a5c379466f8cf619bc3d348ad804e011c456532780960c4a992c10100c94c8e29f931d808a10d2960c10d25814c4e08581071fd54a16239829899b7336c94290dca5af152486b899521c5336e0858feb19b6041c08090cd1ffa438634b84890531336e12e90e102163fac96b90b7009a336c22b864b08c23ff486b80271432410c94e88a9114e45cc3a48313211e1b0c986907b04f64bac0f5868f05e6438c98990a8a53b) (q (ReplayFast.packedGroup 6 0x453614790e38d3e081a86ec3d70c021c2c42550d983ea433486bc84d052143360fa831ca16f14742be50a98ee60c7a847c49d09b941ee4df89450c7d415e05d8294a09b457c26e50438b1e191a80ec3fd10b23ff687981a69fd7252c26c4fc98e7e216a7dcc9c721f624b27dbc85b129613727cdc3b905213e662fc877b10913e563bd892e99ff449c4244cdb920227325f2c9510a612e963dd885896ab0fdc4adc7b310b1248e46d84b09227449c42c48db9286236a486c95b139923de49189be915712a42f54863937a250c259482b851e201e13987248c97010c823431982ba1eb41ab42a7917a239a12ec25d054e016402b8fb6854f09747e480551f710976024804b009a4132128cadd15a2038c5654129846e4baa085c6972401039695a82f512250286023927c80f702840858feb04ba0c64072880700f604a42a3825080f7192c8548129054e336c03d86bd0d061a3c95886ee8c970394094880719b60a9c18c807b0d7a09740858feb00c622a48b992e881cb04a44038cdb054e167485b831900f61af412e810b1fd6192c230845d21ae43349218835105642a487192b511e6498c072929c8253336c153859d216e01ec35e810b1fd604a4230845d21ae4334185c82f248504a603d812920f609648548cdb01420a9c2ce90b7049e423c35d88070632097418588a70e924744455480799b60284153859d216e01ec094810b1fd600940158029004e4c1c83d90431ffa42a40ef824f143201fc325908f21ae269c87f9056854f201c03d8489219a115c12e810b054e3faa403c07b08ee42dc094825d0142042c7f588a70e92201c0158029004e4c1c83d90431ffa42a4127807f211e16ec82b812b230d201e03d8477216e229c3a491d10912433424690d708ae0c64094825d0142218c8548253211e1aec5939293100d218e03d88a723a21d2423b90b70252115c18c8cdb0d7a097405087450e8e19ec382870710c641ec12788f7211d218e085807b06be22a48b981290dda1bac12e8cdb1f363e5c0f392b504be438c9248407121a151429c88630bd524363d387a105be2d5247bc6bb115716ec5938807888e150c82b4547a5d604048f94543864e0e962a692788633336c03d810b1fd6013485b82db88ee167203dc10b1fd6437403d804d229901ee86e807b22990a9e9898064826704b4175407b82163fac03d80250052009c8218ffd026643740858feb08c601ec0138ffd014201fc12e899124c601940b1c0f501dd04ce099907b0d4a042c7f590dd08c61ab40b1830f05b609742a092d682c704cc83d86a521ba0974854915d06310486153820880f7042c7f590dd08c61ab420c813320f604a412e8cdb061622a445392630e9247443e38991088e0e9491f90d702c64934847824b249242a4193915d21c6028403d81a1024101ee50080f316f601ec8c7416382163fac86e84630616229c1d28543064e097466d80a12492423c0858feb21ba118c5d281628a8704cc83d810b1fd64374231830b114e474435683a5247e435c3a48447088a498c4c887c711521064094825d0142336c3988b27211e092c854915d21c6151c090d29f02da410c09085432201151e06881a1135605841fc80f311ce01ec481888f03b60aba1d2d0dd0d5a042c7f584630616229c8e884470a9a1d2412e80a120ae0e948478b27064e49e21d2c0a102163fac86e84630616229c35691d1088e153466d9249074a00740ba80f2874b4c84050415987c60562185c25d0216018c7f5413382163fac86e8133216e118c026825d06163ff419fc02b020247cc998430ba1ba028403f80ef021e4952099c0a10266094619d8ffc836b49240bd80f28267437466d86c7238e042c7f5802b03ce04a412e8101266209a413188f32492498c1a080610092415a094c13302163fac66d8b2b211e012c12e812920f600ac1288061115245cc0da859d067e3ff4998830a867f028419dc07f021a03ba185c47721b9094666d81b50b3a4c4c12841b5867606d4185848721990c2e0858feb020e42dc1858cdb1656423c35d813302163fac094907b0056012c12e80611152229c8b98749256e473a19dd0b70616336c595908f0d7604cc0858feb025241ec015804b04ba3e547cc90d7067e03d403088a9114e498c8b9874923a226448e781f1164e084c91f83cd05b20fcc13683a5121a0cec1b292b50dbe438c86e81d98d2a076219fd0d7216e336c099810b1fd604a483d802b1656423c025825d2532336c0508b2b211e1aec09992ae861704a483d868921ba336c341868f21c6076635e88250de106d60da90dd19b61af499541b5825241ec344875b219a06d407a925a836b04cc0858feb025241ec0158cdb01422cac847804b04ba2c04030810f11523ff48b992ea8267336c0858feb08ae167485b846321ba336c35e932c8253336c0858feb0252115c2ce90b708c6437435e86990de504a609490b719b6167423b854721b904a60508f9b1f2e201c86e8699025204cc0ec905711560c041858045040a48141e281b5067e05f2455c80721ba1a6445541d98266042c7f58be5208600a466d8b2b211e106402581d904ba048c03188a9111e01ec8c341338252042c7f58be5208600a440390dd0d32336c35e80a11656423c35d81df009609747cd8f970032081c1808311061604cc82b81350a42) (ReplayFast.packedGroup 6 0x12402e41d7a64a1184233846b1e723d5c8b58f7e825338fc11c88a922e6473c0f59331255a1a3c1768f7f1e2e3e4441681d71eda04a439e8f3883af14fc9ab91d6825311845db40a18072383c08080451db208e40218e93004a10a421380a11152229c8b991d1239e07ac99892ad0d1e0bb47bf8f171f2211dc2468f39105a3db441087a70eca3e5a050c45700c9027e9b88039013e4dc465480a10d1a04a402181f30956175c2f291a919ba152a094c0a119524dc410181d70d1a09fc0129383008637a409488f1116a22249b78de6911301f407c80a28d1b4dc4050820303ae12240f9c7571c15075e13f83ad077e0a542f485d703ad027e1d683bf052a4dc4050820304fe17a42eb8039013e075e2678e6d1c05027e1d683bf052a4dc465480a10072080c13f80252706079c0eb8043090e37a409484870b3a37fc20c81f326de379c03e80f9013d07ce0c8805300ae379c96f8dec82531a340f3827f03de07cc094822126ea08ec17c8dfb0d92382c92f8e16813f37a41d683bb11da23c444488b5013e04ec09c8bbd176214fc19142db8ca6073a101c0391bc502866549371004a02841018e310d8e38b471d8685048e4e0416d88f308a2498c22b92e89c5b02841018e3122d64df2101c0a119524dc49bd8e1d0eae38ec35e82031c5a11742308e33061638da716c02501f6013403088a922e64e04712868d05b5080e71d83ad077e0a54110822d0472090c7148e251c5a4aac34c820307021bc216dd36b239e3892050cca926e2028416d8e85009a04040128757008a3b5411c92b903dd3a1646387571e65231e363847308a10b6e05087590eae3d4a050c10119524dc401280a10d1a08e497588f324c6231c69982390d1a4bac479926311e222d4080827f004a0b6c22b805d0012028c2568ce085b708e434692eb11e222d4080827f0a8e002405184ad05b63c92463c0a119524dc48b5932b04721a3497588f324c61af40808025118e34ce026805c918f0eb413f83bf052a231c7a181e7075a175c1dd85e51e5a010c1918e850a960be42978d32a65708e434692eb11e6498c47888b5020209fc012932b0146002402e5385a70a3c942338f2ca70b11742308f4ca65708e43468025095a337422b848908ee151c0268f2499c316747924cdd8d7a4b8a050cca9031e06440508cdd230e016c12f86bd19c220c49214ce18eb2001266ec0a1020209fc02d8ca9075a0efc14a938126ea2be40ec86bd075a175c4288ce10eb21c3c0028cdd0a124caa050cca901421af410d40a1849e4dec9c3810104fe016c9b880251ca64e1403e80a1115222cc051848927110286121802501414e2625586570a194e1e9c3824f04a63b029c3cb2b19514e161d683bf052a17a42eb84cf023e00142568b12a707011401c8df099534dc41d683bf052a4e043a78ca8a68f187c9a34e6d895a2ee2654d36b1dba32a401c8e1299534e0c7218025020208e457c81ef11e223cc45a92631c8604046548115014239b2654ce430bd2175c65453839c86009411081ef11e6498c01c8d291c2532a62678f5b095a32a2694c2210bd2177c2eb85e5032206340509382995317a42ef85d70bca06440c68d291952028c06c938381e645f29c0c18f0322461a9bfc2a1045a33529b8c18f0322461c9b8536ba7024dac71f5371a6e20eb41df8295031e064401181e126f639549b6938126fe38fa9c0c27b04fe3b6272ace55054a0a7c77f4e558bd2177c2eb85e51caa0a848be537f9c523874712829f04fa4db29bec7591c654dee0c8818d01e54de61f7840ea6ef044489a5375a6ea088c11c8df4a6eb3af41168df0a6e74dcc11d822f1d794dce76a82231ded4dc60c8818f004619f433c8744a6df045489a536d831e06445388022a6d709f471253699322498c974c191031a019405080f501da387249ac551126a4a8a04ec09d032d236e27385f1013a065c46d92e8a6cf17cc88d884aa6cb18d43ed817b0afd4d8e42187050bd54d860bb8022a6bf187441d81870bea22fa9aec5810b0a14742df52e98be24ba29adc78d0f3a1a029acc61d12b646b432153578cee19b43d3495b87ee256a9aac5f5012a44fc322535381aa13d40d39351a2a2191a9a7d31b033d4d36350931b086a4d2e05f819ea69317842ed857ea68f069c9a2d1510c8502561e98095032d4d0e20084091109496e41c925aa68346c42f5525da4ba0c6a92dd25b10954cfe87d8f94a6731b3495553378be624b299ac525026906a631583fd0f7606a296bd2d713754cce39c932d87fa18ac42d53238db62042854c13721514c862fe884aa6271db409941a982d2217487981a8a6230b641b282faa61f17bc2ca863ea60f04dc29a495b8c3a256a981d0f1231d25b62fe896ca5d31274259458b8a32162c2b052d792a214d28c1c62323054b0e3b9892ea57f0fc442c518f8c4e463a1b5c327041a0dac84091d321454ade1e8878110914ac60fa82e10635244e31283fd0f62244c7ca40a78166029a957c62907fa463a950c1f506354a7e39c885a814f029c011529d83ea097a94cc2df063d4a0e2ed84cea4fb1a7421a525b920226fa5aac62b16a949562f084cea49b212c47bc8f7095d485690a8858a44f127425752018d4210ca8e9c6c92555471e878885a92a7237c4a9518f8e6e216a8c1c7b110b1454e31480e30351))))) (q (q (q (ReplayFast.packedGroup 6 0x12604f800901422cb445986930092115c22e93850eaa07cc79e404981422c640048b2d1166063c0c880491c62017c11c81fa80bf063c0c8805f03f7461c712405f809a027c34983bf075a079c015828f00c2229c8e887551c861bfc98a87270f0a38a4690937b1c390126024805f075a0efc0f3828f17720eb41df81e7051e028458c818f032207ec01187af13b507ee1d683bf03ce0a3c0508b1908461ebc588405f804e028458c8009165a22cc04f85e9077e0eb42ef85d70bca4e041478ec7009a017c12181fb1c75017e026802716321a4c08180611dba229c37f931523a23a3a024c0a100122cb4459818f032209ec02488a723a2017c8c38e3b8bd2177c2eb85e51d8e3b040268e3b04a64b3c3dc8e9d12fa3b9202fc049114e474413d82790142027c0048b2d11661a4c121805f02064e0476e86ff262a3a3e39387851c773af4690937b1ca51e1635e818f077617940c881e123ee008c21187850ddd017e13d818f0322461c762404981422c640048b2d1166017c026804b00923bb475392cf1e16090c032405f804e028458c805e9167063c0c88e3b116609ec74748b39c76382c7a98f331632063c0c888b31d1f461c76a48b39d2a013422e80270322063411c8061115222cc4448e8e9d2b013422e8027031e06448c38ed50472151c32c84e923dd2cb6050800922fe3d4c59687551f052cb604f86ff0322063c59681e100460efc1d6869d230e0a3c39484230b393a163aa8e129cdb010c7444e518096469418947858f0a20643b84b2da2fe028400483bf031e0eb40c88e3b1c163bdc080822d230e0a3c76a826304f62be43d7d37b023d02863d780090142382c71d8b2d1f060efc0c783ad032211cc9bd8e67054a39448c3828f1daa09ec7838cd49ca3088411689331ded1ebe00480a11e6600240508e0b165a3e0c3d781e11c76027c0c78191031a1a748c384c10046010c7288e851ece11847368e8f81e6399a742c4871e0539467478ed5009a040401392cb1f0d1ebe596800901423e0c7058e3b077e063c1d681911dee461c1478ed504c609ec9bf40a1877e063c1d681910f5e028404f472b8e56391e16082b7161d387e0c5818d039d1cae58682cd162d0c2e11c82431d81028634985d70bca1304244864b085e1ca43958675061602849214d2987020c7a670c8310de12cb604f88ad00cd23ce01580271c4922b61df818f075a06443d7d187051d114e02691ed104107ce35e81f28013027c1df818f075a06442298009230e0a3c033400988a6002422b87af1c06116c2ce8dfe8f5f0024229845708d2118c670445388a6002474284691cc9114e0048457013e0efc1d69381051e3a1423584531c6e3894015869d0982192c217937b1c3e14fc7598e1d1c8e011c9654453848e0eb41dd80270ea63b747b8827b26621a74260864b085e23cc74a853f24c63e741918d2905f2335a19fc8a900b900260c78191230e0022094c7531e790026456809f077e0eb414787530012390c033c69d00cd00263a988ad0f5e091c00486d3004e04040948e510d5a013419f80611da2229c8e88e2d0a9a121c93892948253091c2f485df0bae1794596812908a63b7419f8047022a45f2596cb2d1da13c1e8ad82629e0714fc21748ad915a1d6c71948ad831e06448c388ac9ccb1d4c7ad48ad8f5e2c6412380091cca39448cf9331165a23cc93188ac9ccb009c1238191031a1ab402691ef067e001426980f31ca5394612386d30bd2177c2eb85e51d8e0cfc3a9804b00923cf47768ea7165649241a08268965b091c19f804726f63992456c027115a01840248b2d26f6394258cc107020238ca229d13508f60efc1d683b507763acc5808b191caa1b3c8ac845322ce15a41ab824b07060a3c59782b316213ace07d81011c393a163a98e129cdb01f407c84d72459231e11d93308f5f027c1df818f075a06448c3828f0ea6384c37f869d0e5213040dac75b1c05002604f83bf031e0eb40c880091bc61a748c3828f1be208ec998875322e6384c4c686ff036a20143d78e16836b06440c791871be208ec344923d0eb637fc4638e02801339b4123809f077e063c1d68191230e0a3c0048e2500564da40da4e7180861e920dac191031e461c71286890ea648f43ad8e431c62231c71940098d3a091c73881b5001139c60c8818f230e1a743a9875b1dba0014033c4c100cd06d6344933122f62eda004c101004e091c13d9331067e1d4c47888f30012013402588b524c6028c2558729036a1bfc79e4e6d848e027c1df818f075a064440588050ffe461c1478e711cda391c78e8ee1067e1d4c0258f9d1e060d0c9244e71848e392c772833f008e4dec7384e6d881a213434e818f03221c9c395867d222506d60da86c70d963e82716c04d088d06d62c385df0bca064422a8e2d1e0e15fc7d08e4b036a22b47384e2da2e24c947214ded8dfe47da699c11d0cae073a66ec11d00e532a634e868e976f1aac3ff86de965b063c0c6856b02fd20b634e84870d1f1304219468d809a08f40314203831e064496e41f3905e1bba0ebc32f19ed02863c8854a813f4dc41d683bf052a027c050412988f61672050ce3f004a011401c804326d63b647078e9304720404050812903ae3db40f98eb304063dfc992805d08c6012c79c8b2d1df5080e01281f31d6649446998f3883e7) (ReplayFast.packedGroup 6 0x1334066920b04f20a3476a819d1c2e3bda0cec02b01ea012c03088a9114e45cc3a491cf0cb2261c9bd8e66808f011c1d68009008e1d6c04f8e650d3a4a12094c0fb1cc1011e004809f0252011c012802b005238a43ad805b0616027c0c58191099a38cc066828d033a39e434e8437105a15247688d271dc21aa48f88994808f027c0c58191007e011c07a84cd018d011e3ad803f0616027c0c58191008e013403088a922e6133406684c704f225bc71944c78616013403088a70e9222a48b9809f0dfe062c2eb85e50322033413c828d12de001435481e10d921a7421b882d0e4a349c8e0854a808f0c2c04f818b03223c9426383bf021e033472e8279051a011c762806111de25ba094c12901ea17a42ef85d70bca03ec3a9913522f904a60048e3102520c2c04f818b0322013403088a922e61d4c01f8e25099a25bc13c80cc9c6713340c581911c26031c066810f051a0012718c09f004a00ac3a98e249c5317a40c585df0bae17940c88e0f1d8d38960c581911c1e3b72709c18b0322394c707c4cd051a03321ddc3bb0bca21343b84dfb88e632a26f8c47311e5378e95d809e99c3452c42548f3898245e21d6c8f3013d0c2e04f822106160eb4670824704723b521d6c30b075a08840048e0b117608ec6f8430b84420c2c670c009117700f445d430b875a08849ba86c3061637c411b8ce11bf50c2e1d6937504420c2c3618ce18d263382693c1e1031e06449364b199bba1cdc6e748bb8d3e0a3410246b7822e00221dfc4c724150eb611092f100110d0e019800881fb200c49a409f813e03f47ab811b01fa3d5c26183bf075a062c0c880c7019600f414840fd81fa2c6471f9381077e0eb414881171bc503f66938e6b1c1e011c07e93811db200ac11c8e1300c20d0c45488a71e2e45cc8e892b51f22389479c84d323de2d5c22186b71f1a153445d8f969c4b4e0476c8e0f005608e46938e6b01fa011c7098061114e1d2458c8e3f068600fc70e8efb04be41cc14f8ceb08ee3dfa709cd271cd6011c07e93811db200ac58c8e3f007e115c22e846908ce3ce47bf8f6d0d2e06bc21a8e930a7e4b2c7c843438686384c79c4e1d831e064470bc1e10045384e3ad8f7f10621cf21a1d3811db200ac11c8d271cd603f40238061114e4744269905b23de2d5c2218efb0d6e3e342a68f970686468a6f4d1f3239d378e0c58191007e0312693cb191c7e33b60c68cc7821a03c2596c24900c92c660468008962318ac0d34a839eb60c4c7784a798c020f5c4254a77a1f2103a538c9db09aa134c79e49dd8c02212a4edc5e90bbe175c2f28e6122fa134472e49a791be2704425410388ba040a00ac015028123ce36392ba9167130414a47af836a382a347c461134d0b6e0c5818d05b501260248cb101ae331a024c0d317ad0026024809f03e600222a3c57f089d094e32b851483e71a7401c848b0d1d028667582c91a4d0126004804903c2094a034c4830afd0126024913500920444004404980d20eb41df9381051e0124004809f03e6151c72a878526e61ebc017827b1166231c47888b5020a1a7401c825313b6028403784330956222472e80390406208a459ce67053e3bda3d7cebd053e394a3c2c6ff2589151e0f983bf00d20eb49c0828f0012151c33c8a7104f6208c76246a99d7a4dcc8398ed48a8f0024129c18f032207ee01c802283e701a49c08049001238c47148e1d1c4a088c07f829f031e064401c820300461144532806f13b901a69c080490012063c0c881f303f638a470e8e25044603fc269829f19da2a0c58e8069004507ee1df81f3075a4e0414780490012063c0c880390406008c33e87451caa29c4541827b200507ce9bb8008809300240c781910092077c01b8022809301247788e3300120efc1d6828f000a09ec11181111cc20a7c66a806926d9012671991351cc203e402440a1831e0644531802280933bc47198009077e063c1d681911cc20a7c4ee8023006e0a3c002827b161900260c8818d01422cb40248e031e4a2c640f98f5b00123bc407982a1023e398426b8b1c801302840248e03165a3c9402681fb163238cc00488b3077e063c1d6819103c2151c9c0828f000a09ec354825324da3c3c74492b925591aa6002827b1e4a151c36181e1031e177c2f2819100461aa496787b90b0a3aac7b1855b19bd1aa6002827b1e4a01341d683bb1e1e1aa422b938524c23d7c18e82f519ad1aa613d8061115245cc9568e6c8a8f063c0c88239230e00120f9c09f0dfe00240508b2d258a22ca02fc22d0d7647ba024c04900be07ec27481f283f7063c0c8918711e507ce02f8b2d03e638c422e80a11632027c0fd86a70d661adc72191711c9507ee02686a883e7017c01380a1163201242558009165a22cc04f83bf031e0eb40c89187051e4c543aa84f91dba3cf411c804d23de19642a3405f809212ac00480a1165a22cc04f83bf031e0eb40c89187051e4c547424049831e0644024805f230e37c202fc3ad077e079c14780491bc609ec04f800901422cb44598693031e062c0f98de903f61bfc35e93150e4e1e1402191bd00bd07ee6ff818f0322384c2688a7724d907ce74283ad077e079c1478de304f6027c00480a1165a22cc349818f03221bfc35e93150e4e1e1402f841f091a108c703802314f214bc4268e1680bf1bbc379883104bd)) (q (ReplayFast.packedGroup 6 0x4202925c3d72219491e3618268a487148c3e6878905c541d61fe862b20ea4cb291bc83f10f948b61fb93029e4b0f5c79244b389fe12ca839c3d70c0241ca912c28507893b76019807090c30b0c5ec47f18fe2218476e51fb81ea073a8f9c725242147c66fe82451c1947be3d0831ca3db1afc43351d781d6481c14a51bd90122122736c60f1cd946de1e285e70115469635f87ec8a5314a42f551a38c4a0ff45d2816920e93bee1fc8efa860b0c141e2519f87ba07f40a4831aa31b0b7c3ea8354a30f43340c0517f80660a3a8bdc1ff0fa145c690f82609df71ce477d90f32659459e2978848a297188c7215143817a0a3a89ac7db226705ec1ab4ed18c1e3b4288dc5fd095a212a792d10d125e04dc792511384e60a4287cc63708122662866c2e102560c6a854c3cb1091215e3f3886685530aa442b4e6587ba399418d50a183ea0a4a6e5c4ff1b95427e1e486aa9f93189c7e450799d2a273a83ad0f303490c6669383190349269e0f289a6a0e7212c82dd12b0f5d40762e792829e73210c13983c48f2f0f740ff879706393bee3158efa8747030c79c4339811a4662154c3a305520ce2801c3f9034d3e5e30083d71f2e06527d0c7e706ad3e760a4934a9f37034c1fc8e92921f243c4e04f97a25624ba7c8c19b01864d027c6c7a1063d3e1e0a1814900453e0e87d92c29eff0f7c9124f718dfe0a427b6c3dd07720c141474f638cda4bf27afcc4702d22e2a7adc3b907560c72171c2e30ee13d5e18e831f008208127a1c487099d3cf61ee814d0c1e067c1468320934f0b84011409587aa18044d380949e73184c0cf4f2d91760c8a792c77306453ace3f28eb29e2f128c25282769e1f00f491b4f0b872a3c0e0fa82629dff0b8c1e24efb81a6069a77bc27101dd3bc601f84369ddb00740c0476b8ed61a02772c08504ed3b8606a8629034d3b762d390b69db307f41494ed58c6e10244334ed1829a067a762c301052d3ace3ef86809d5709cc9344ea787d6446a74ac8a3081d3a4e31281a69d1f0fbc0d34e8987c6030c14a4e85880a0f1273cc1690c4a0692736c3dd029a030c0cf4e6b8e1e4c8204ac6010129399e4b3860122560252732c3b9052d1f663e787d90d01398616f92469cbb07d41344e558c264d3a090c03b0241269641d89a486871aec1a14e51845a3942729c3cb26cd392e30d935291b70f4c46d468d88c21a32229c46108a526c602189b09a531e646944ced8d4233b2721c3fb253d04a634381289c7f18ac80e4e3b87ba433271cc46b249538de02b92929c67166483a405180a2450a28dc41d0a350b760ee82dc84df076c137409d87a60272693c62b1a4d2e961fb8ba48f5f0f5c3d74e318bf24ada085c6c1021506be02181ae9c5308bc839497d80ae25f2712d0a10ff220043ff909e8bd31a7c2f443bb8d420eea70bc0452319384e248913293ef01144fb4e0fa55e46b48754dff8be213ec322409d8bfe02726fad17906560a3a6f3c14b033d34a616f814d1a51378e152932c9a4f0ff442c4d2187ae180446b90fb032a42a44974ba58c462e92676c42f0c264d32355c5ff0d55331e30e8642995318642fa8642950738e471b85ea94e346dc0d2401580fa00b400a49db8c8623be8d6885891530ee41d481f505211f461ee8f9b06391f2e1e58f988f5f18040cb46b7808614ec93e46b38c76074a355c097032d1aa63e887ca8cb3102483c45e9807a0a3410445d7897213242f544c7821a49ba23dc1b101e10efe314916103450eee02191fa868748fc94792da85b71b1c3a041b58d3649fa0cec65110f904a635587f90dbd027e40286de808f13043924003800604a40da8009013e011c9598dfe808f04a4001819d1c064dec6f380471c0e0024185818f032211648028df503c20eea0dac12900061ebc0cec09f001200fc0ce41298d6e0d0c04f8009099a482a023c0470252120c26340478252000c023847b09021eba094c0090252046c16d4129877e000c0da81290006382c1dfc3bf098f4bb400443bf891e0efa156c05905590efe22b80030616027c0048dff090e380c1df803f099a37d49059005021a379a1dfc1e1031e06441ddc03f004504a62468047813e0cac00440038012000c22b832b013d000e04f80470bd2196400183bb1e4a04a404f804700120efc36181e10d261bfc2668681098e1c921dfc003077600242f4809f077e079c71443bf8776000c776804b1e4a041c04f804706163b140158061114e1d2418987851e790eee00480472566027a094c7551e79000e004809f008e17a409486590056000c349830b077e001408384cd24160434709900509a648b475e8edd03c21b0c37f87410e4a0eec34043bf813e17a40c581911c1d04a62f48047013e19643598009009a10e42f480470616027c1df86a919da04a403088a723a2175c4ed8a7116ae3d6a2ebc04d0616018404f818b0322175c13c84cd01991aa612788ba877f063466386a9087204a48f789db14e20efc7784129820e04a2359c0470d7a378a263c6bd098d0eee42f83ba8d531acc35d8efe8cb3122465445e9807e00222ebc8a9114e45cc8e884450cb21acc8e78edc898f45c41dd43bf8096082c07d8061114e1d248e883131506348479e43ad95a604fc5644047813e002402384570655067608d83be808f0024023830b013e063c0c58191007e) (q (ReplayFast.packedGroup 6 0xc6aa11c3d5109129c65388196a843187430f8619199d507e3508436a83b14fc18f53d181a64f42a0dd12b12d9506646b87af011a0f7414a83b91a4143be69087af077243ba4d6c3ef1359400e06990028deb4fa437a4fa981f603e407f8fa89f4f041c0828fa6a7bf4f7c32253ff8d9e1a027f8c1a701fe19127d8cc570b32308a7d5cfab1f6204047f84ef1899a3bc2844d3ff15b1090612082272111505e13a870885770aeca0a81071f61505615d900e9f5703e407d8faaa82717842e9854aa8230f8442848ef91de19128e3d1c712e5503e32191410abd503630e92be825f04bc0a9540b844608e47e542af841a0abaa00c1df2801502630a8850a80f0fc44d25405a28e099a768c3df1da14fae9f58ad8a30314848c04e85831a3a12a01c153064147c68f88243048e3c52a00c1e305214ffe2c98adea7fb086490790f4968317c42f78b40a13b427412182451fcd42767eb824721394fee34b8434a42b17cc2f78db6867b485419e53f9981e162460853f79886162462553f587fe451a644c5f50be217bc6444c779a4231da912c3dd244949461f0935b10a1276e30e89da9fb349447ec822f048a3f1a7ecd2511f9e08ac7ec53f390520c8a9f8c3df134e0c7c18e81df1f0d497692e8320a7df05749a253e983be4fa29f6c61f114a068a9f5c59915c902d605a8022a3030b848c04c8b8be617d42f88c8a968b17cc2f88b44a327464c5724c958be617d42f78c94874f0e9c43353e983c2097a9f3c8d701394f9685690b908c63f829f1c40710cd4f8634e842e9de31a7477853dfa2a206929a2c61f268a0692846d08d0b1e165461f51c5907e0b7c8e253dd8c32190a5cecb9d0b322ea2846cc490b12310266cc3b907560c8a661c63b03a90b162f985f119850ac616282b0857703ec07f8fe08563423415d82b119b142366928ce9058e2c5a805c2a5053e4232162d00b05894f6e33b866d0f4147be0ef81e523dd4f665c68595170d47be33f867323dd4f5e2ca8ba2a7ab187c1f793d38c8a45440d353d187f24d1a158c2b1056a2bfa6e4c5f30be217bc6e453cf816e074a719cc0f0b2a3052610ce331892163461052ab863e1d947c6d2ab1f192c3615f82d117291e564a28646858b1e5458682c515f5402e16582bf05a233527fcc6190ab92be68058fd701ee3fe23cac2b305722be215dc2bb05622c3a3c3c7870f294f1e0c693c7036d27761eb88d721f61ebc4ee808d27410bf63bf82fca24f390c8938e6aa79b449c4254f5f9ebe30029e5c6a30f454f26075834ea78f04c41e24185a2ea06128a1c69304c10d2e0fb914282630d2c09840ed802e03b23b5c76b0bd54f1617583c4826304c49e1c76d05d54ede31380d7276d485e0b4921687470f8c1d153c182f64bea6f3c60f07c602f46f3422984523f8a0b9c3f702e513ae8af84eaa77f18d493b417f8fb605fa9ded3b90f514eee1e5884aa7731f34291857aa3b7149409a83bd0bd50f3636591da84db09b41e68892a76f1cfc27553b58cda1a7c94a5265802e49929cfc1f7273d4ece1f283c4a763182c9d184cea75f1a843d353ad8d3e1c9217ec3cf05fa4daa9d5c5eb2753021c25453a7803a03ba9c5c7d327154e963ea8866a747107c28951d98c1647629d0c70b05254d4e1eb9352a73f0304147539d8ede1494175525387ca1c8c92988d2a7370b9c1aa507987e241e2974c5270ee14ace959825e8a3f147c2a541738c464ba20b7c7c702e6002c0b753738f22234a886d10d125e04dc9b95399a6d644ac71853978c6a4e2a4e7c3d7138e273c74ad34d1d294e560ef81e104c113ae24e84eb09b90bf609f82fca72707dc0608292a72303bc0db538f8066031a9c6c2e506ad4e2e2d4927685e326d446a83cf221a0bc4497538987e24e1e1b7840ea70b13dc26c53838eca1fb242bc40710ad4dfe360868085f71dcc17d537d8e761372937c40524dd4dee3b293570fd94dde3768266a6e71dcc949534d87ae4d3290bc3f70f76485c5d2536f8d3e4dba9b8c699040d4dbe01b820685f7079c17d536d8d320a4a9b5c3cf0bf604fc0ca5369924e4d9e1f5840ea6a7497c8958e6a9cf30fd473c4fb98cda1e8a5aac6011f722d529a7c3f7231d4d3646b90fb221a0bdc49748d98d2a1e8a17ec8d905f91e563ca8680a4a70a54148803d24a54d0611d82391fb14cc601e803b06354cae1f8918e8e831b243a04f5787c23d5c4285321863e010418e531d8c560ff40d2531587c21e7c306885096230ff458853038896126283cd07910b54bae3198866a55b0f7c768814d25593ff699683fd0c563ff2974c7bb10b94b7e33a8726a5bb05d401152cf8c164a4a77fc8411dfd461630591849f3b184c1ef8f9ca5974bd476e819e9f4310240bd8fa0a58b14742a585a706554b0e486855ca57314942f552b78f3e3dfa959c6ed00e544d62029134a53f1e64307929ea55b4aac98e831a863318ac1fe90f721e20c62955c31b0d460c7a742c2df1d094a7e0a692929eaf0c7434f8f56a52b456413042a987e643c448582a912354a4e2d490fca50718d40db527f8faa0d5a938d10b125d44ce16f9132a4df18d40bd81b6a3db22844e651198d7a47b2538d119081d18963128a70a4db1d1c3684fb78c4e3eda912c3b9060e0a42180c3dd06024892930c3dd03fa450a92fc3d70d5549461218247045a) (ReplayFast.packedGroup 6 0x3be4150829f1f0a044c734405584b6015c02a820f1e6d015602b825b0442084c3a482571e2a093477c80551d62474441f80590d762c9c8ff831300a20c9c4ce854d25163e12107c0571bf504a63a78f80822746ac6ce4055908620fc02a92db06261a9c3a58f8480af084c8e8874904ae09341108843076e20fc1de812906a6015c357820f022621042ee883f0bc63a941088ebb29023aa42be80590fea0c4c3628eb684233abc2ee85e30f5a0cbc972857f04223aa415091771d6d083e357820f1d4a14b475d832f164e084475482a10906167475b452d907e14b4754805923fe0c4c2a6928b1d6d083e3578843107e044e02a92db24d60c4c78d94711e45015e12683bd076e095c09483530426474401b8841107e3a8410794731dde48fc02b897d1dea111c2228f090a9a1fd436294611e02395c2688ef302261254039420f8252093475082571dd60ef41db8353006e17742f194770d961b1c7848f010662083c77a857f17fd083e2418d4f054a4ca472b412982521a9ca3b41298442084c3a48841107e083c0948e291f7e0c9c4ce8da10d9615e43fa4da1a3a208843a483131f7e0c9c71485e7108217742ea883f0bc651fc3fa86c51b4245f2a3fc54d088e368472f499d864e095c4ce8da11cb1267611082130e92207c6d08e728253083c1268257042647441db83bd28fe3bbc223854d133a46441aa8128a323210c41f9470933b51848c88e56825309348c58e7f1dde095c7758221042604a44c6899d23a23c249518ef5091e200497792730a563c14343876105ee1e0aa3fc24d04ae3bac1108129131e4594a408f09100251dc33684790b0614ac227854d0ad6167c77a420f841e51fca40c6cb28ed51fe10782130e92210c41f948100b251fca4182a128e23d02a41c22104220c9c6d05481849a3bbc02988cb1cad083e126825704261d24107947d28fe3bbc0298e56a8ff38a402c8e5ea8fb0ef41db83551b4151e678680591dd541be77980591e51083e1de83b7049a095c1aa820f1b4304444644d9d877a0edc126825706aa51f42ce420f9b3a093412b82130e9200dc1078da11c5239cc1978e589b43395c6d08ef308fe33726d0c0ff179e01bc568420f841e41ba6cec3bd076e093412b835504261d24421883f1b3a36848378e2905420b6c737506f908620fc72b82a505b63c026d0c2210422353c72b847f00de3bcc07f8b149b3b0ef41db824d04ae0d546ce947d1a9d36761268843107e367478482a105b63e8a6cec3bd076e093412b835528f220fca3d8d9d28fa16746d0906f1e0151f603788c8a8f720043ff8f129b3b093412b821305420ef41db8355134636740378843108220fc0ef80ef1dda153422587c50d021d2c3b086a31f3d3676126825705420ef41db835501a210e441f8da11b3a189c7e489cb113e1d6c26f547989064b52837c73f1b39084e4c58257049a096c01b8221076e0ef40948f151df237ec79b805904261eb49728985065e207c1aa8f6b1d6241bc47e893723fe15340c181ab1cd2134c7aa849519b9084e12d824d0442095c4c581291bf63cdc7c5947904261b14a3b42139df21aec02c821311fa24dc8ff8f15076e0ef47c282ad1d9e39a47aa811301e206ac1a98eb10aa60cb47b584951a9d51e612d8f8b049a3be4421883f054251c47c25477908621040ef86a50d0137ee12d824d04ae37eaa3ac2a1179537ee77c8f151086179c42083c30bba0edc2ea83bd03be1a9423c83cd0d023e2c1aa86c7065e3e141508d4e825300dc421884103be04a435286810d8e1d5c3a9875b1f1e37ec7ae546b8eae3bf2094c12928d551ce35686af1ddd51c63628742a8df20fc3a34129806e210c42081df0d4a1a0435386c502521d5c77e81f3176f1d6c779412982522edc3ab875b28de4b9479d81f31e5151be03d81f31ec92ede7918bb70d0a1d6ca334129a8de3c4c791927302523c7aa37c75722ba51bc3ad9464a8df123c93984331f2613043ad8f60a8db1d4c7a0546b8ea61d5c7c781f328d31d6c7ae54679e3207cc78854659ede07cc7a85463a8c21d4c7375461a3a21d247148f0116ae3bba03ac037049a01d2a2fc4fb0e1e3382a2ec6bd0d92098aa2dc0570ab61122a2cccc723764d9aa2bc7391349515628280d328a1514e1ea871119c1514630f85f327a5513e46b90fb128a056c497544d86d24d9a76ec24d1db9512e1ee8f390e89512616b837891f3014444488b511f1061608a81ab0309511e25184cea88b08840314b3d804e08b459e5443809608b403051ff8d7647faa20c61f0c8a46b469348ef8c3a23ba59bc5010a0a2cdaa1fc0bb052550f60e28152a1fb180c2d290fc9d8b0f741dc8ec4a877180431f913d125d2cee34e872510862ceaa1cc61d07960fc4322897312ea25fc87890fb11464afc424840f0f5a1dcc1af8836a86f16543bd85fd0a3218649878975129e14c2a08c793282150d62fa8ac8a86746b432354318e3a1e6c428542f87fa460aa16c3c7270d4136071904ca85718642c786428b5b16b40e752d79c621e0496b52e9879e06528c6c38123191a36015868c9f930fec7e44d2987be34a2174c2e925d1496e1e5925aa1b30f7486c42a380b20a8a4e2c059138933862f98ce0a8530f7c7c389a70645509e6048593181d29c61e48a70a2f71a548bd51c78c3a471c3215425a636)))) (q (q (ReplayFast.packedGroup 6 0x115c02b825900aa383477c822107820ebc352947725de45e435384ab02360e9479b846108ba3dac7aa8541053223cc71e87791f020a5413f88f913ee39a41bf811511910e96977805704b217542f1812913ee0c4418792d50a95046ea3b86a50236015c12c8ef91086179c1e185dd076e17541de81df1d620e9479b83cd0d8e0d747c58f85066a51d21d2c45725de011412c80551c1a08841e08841075e20fc230845d1ed63d54226882d0a8238f414a8e910ef204044fb891106fe39447c591291f09046e02b82591df2015470683c1075e0e3408d8eb1074a01144fb81291e6e118422e8f6b1eaa2ffe226882d05290e961c68259044227dc0948f37130a20747c5411b80ae0e1c1c6825900aa3834110811a843f03d446440619df2012c7c28313055a23f47349263167a01848968e3c823727dc40e8ef902523cdc022804b07820ebc7c5811b1c7a0a54013810108a63dac4168f5508ba2cf480288a71cd247441d291fe823704a479b94770d4e01140ef8bff089a3dac4108939043e261c734811b11912ffe7aa810708ba4014734807f004604ac748802908a620cc7b54129a8ee1b1c7c28bff1c7a0a340944bffa8ee1b1c7c283c1075e023414a8df1164f1d547aa405780aa015c13349b3908220fc3f587ed0a9a0c9c4d0405780ae17741db83bd0bc6077c34c899d28ee1b8c35f8355136620f441f887d10fe070c0c149b3822615ea4d0d06d23fd2676421884126fd1ffe34289b28ef3009c0148e208d1f1a94420883d0a7e209c3d045bb8e9247445938543088d151e36082668a5b20f43fb87f928f63c7c29f93da89a7507497744d18a7e1e82224cef31dde37c477e43939e623dd41bcc6c728ed0a8e3fb89b284bb3dac2318e0880af015411085dd0bc6077c133869900ae51dc35386e30d7a1b042c2825d1c363c8c7848ebb1e961a3c0898f7c84bb09741db83bd06a60a8c1bc883f1dde3d04197844886f320fc1bc8ea11e020cc42ad83930e7236b21bcc83f103e0cbc47e893706f23adc224c2a1072735646aa87b11ab90de6197883f0ab6516c6d48dad23aa200c39b8e9714323dd2151c3b7077a0d4c7758ea51e1a3c6c19a855b09a1095e19783351d49044e41e883f0caa21f202bc84310821afc3404055849a095c02a845700ae044c15188ff06f20ef41db83531082177441f85e30afa1fd4362946d08be11221bcc45725de150493983bd076e0d4c41f881b0fde43f416dc83d246d0a8e089805700aa115c12b824d04b608841bc82db0bba178c2c292ef24e614ac2a082a31e463c2475d8e9b07263e92151c3af077a0c7ca3983b706a6134c7758ea51e1a3a0c78f81230ff20a8a269d47309a63a847778e7f1e0a0cc42ad82f71b0d134e400832f09a63ae473b8ea90d0e0bdc3b089a1164d134e400821d11f62534269855b1e8e0e4c74344d3865e20f48ea8dab1b0e1f143bc8e9885b717742f1858528e60ef41db835308ae0b6c79892ef1e1a3bbc7548f4b04260cb42aa91d51b523a1c2a4883686f3044c02a84570bba178c1bc854689a30a846aa43798226015422b80370782179c1de85e303be4bb403981110116008c09a81af8d4a06ba089c05508ae044c96a811300ae51dc363837908931d4c7ba4379822651dc363805508ae00dc02b846519ba08421bac83d107e21fa109c7ff10163c8a108c7531eb9044e02b805504ae093401b8221022608441098f3108ca3ca2108c03700aa115c66e411388ae00dc10892ef00e615b42a081128423115c01b83b7077a08441aa918b06ea01cc089d47308ae00dc1e083af077a1a94977843324e614ac18f820901760a5438581f306f2116c7b2811328ce41bc7798e8b1ec20cbc40087611f7e0bdc4d043798eb63ca21bac457006e0b6c798846519ba3ca216dc45f08b61d5ca324211842251dc01b86c528da084e22b845f08b633747a8421188ae206c948420f85320a52089c6850d0e3d840f98f9280af015412b824d04b600dc110883f1e2a3be402b8f3700b21aec089820f064e0cbc7c594770cda1b147c2831311fa24dc108918b0fde206c22b83c1075e17542f18f6b08b23d5497781f30532152c14a879913ed084622b854d08921344108420f88ae00dc1078ef91e6e115c01b83b7077a0d54a3b86c51f0a0a8466e8f5509a22f4a108ccdd1ea9083e79b8ef919ba01cc7aa81111cd20a7c2698d508227096c1268ef900ae3cdc35d82571e2a015422b8037044217741db883d107e0ef41a98eb10b760cb447e8937265239a40db829f195a356c6ae83fd0226102c1078d570fe617cc1088587238e276c26b945a842317cc7b584592871083e32b86551eaa38dc7b5411384b6093477c82571e2a3ac419683b7044200dc02a845700ae3cdc1de83530b7623ec8c49329107e39a414f8d5d0bba06dc656862b07fa20f46ad83af041e3e240898d590efa1ff43bd8d4510b2354c7bf8c77138d044e1108112841f210441e83752796044e3fb837880af096c1268ef900aa115c12b805702260a842ce8f848227115c01b93291df23c54758832d077a0edc1a98457006e044c66e820e8227210c41f82da80af096c1268ef904ae3c5402a8457006e210c1db883f077a23d47c58355065e015c0898cdd05b6083e7aa8e691f0a13546a84113849a095c02a845711ea51f202bc25b049a) (q (ReplayFast.packedGroup 6 0xf041d78118843f115c8bc845725de14b4226805500821a641028449043e115c1e083af1432150c47985bb89860a522a1c5431c023ca42338f308a5b113422b80550a5a1bda2a1c5431c0a1164704454388ba11847a8452d889a01544c483af0baa0ef42f187990a9620d418f444d8a5a112410f8e0d1e6e118422e825d089a3d52296c21f0892135c2968e0108be1134704452d843e112426b846308d6113479844d7a3ce38142318f288233046414a44c78eaa3d02226c0550d6a385a224c45706890dd67988f6b08b6519210fc457043e0d141ba421f843e04a618980550252385a1bcc99b133e260445a80110145087e22b846908d60de410f82470891087e02a87f71c2e51dc22688010ff214b410f8f610d6a3de2226c5dd03be175442185e707861a941e680551c2e3df435a8f64889310e402a88430bce0f0c2ee85d503be1a944c4947725de06141e682ed0d8e14ac22487531eba3dd47d1853f1f3e1d843c1899b0e9249ac8b68eb6889311243a68f0086f310e422b88430bce0f0c2ee85d503be1a0c36b86850daa06141e6844900aa0edc1de898925de16ec18887990a7e0d547898f7d065e34221bad4770d8e385422b83131c1a1d4470280551c2e1a941e083af1be2083a127ce151bf208bc127434580aa35c2189c1df0d322672127c2a119cd015e3ab8f5880ab015402b824f108621040ef86a523ee06147a087531e6d0616421884127fd015602a818500ae093c7068843107e1d4c3a08e14861f15b403342a38eb6383212cd2ef0a8250720c2c0570496093c1d783bd030a096422b846108ba4bbc7b58f550a7e150418f872c84b3015c127818504963c54026822110862104352947723ee1b347c28f8b04b224e44579445004e38f41518f6b01fa01942958107265e130c7aa42a3889a2c9a12cc18500ae093ca3b86cd1f16210c42086a523ee3e1410b86a71c5a2d5c4be854d1cd249e4758418580ae088442188410d5a118c352947723ee1b340c2825922ba011c40588011efa1a3c7d24047908620f4946875b0ea63d740238f8e84b3061402b94770d9a085c11084630d5a01344c591d11c5a15344c89263054609644109317264a019474d8f651c9a03ec26184c71ce50a8e231899124c6041c5964259809a018c01380290546019407a80fb04b10a8e1518e4d12fa388a151c2a312fa3df42268f6485473abc2268eac84b33bb40c080ef0256393a0c2c0571086210435291f70496046e3a98f1a80cf210441f86cd06a21fd202bc067023651dc02b8eef0d8e0c4a02bc06702362edc033822100ae046c02a8df9061e3bd4231843928ee1a9c12c8027005238ac73f84c307763c144ca898b23a238b4410923f0a9a3c2475086c5068a0614a31425980ce088402b811b00aa37e4187804504b221042ea883d0bc60dd407a810101f638ac72b84c32446131c9978f03051a152c77e93cb0d0a0a8a1bac0670442046c02a8df9061e3bd4a3b84531e121b14189c7531e010c3e3ad8ef3090e23cca35406780aa019c08d86a5013d087e420883d06f1027e421883d0eb61d5c70280471c2101ee70284651c11019e02b811b043e23f493187491316027c231830f126e47fc2a6804b04422cf43ab8067132a392426b854280cf046c2f385dd0baa178c189806706ea3dbc2f48a8280cf1fdca3b84390236015c12c883f06fe07d426b87ef0ff21b443ad807b00ce3d921bac72d0eb60dd22a1c5e91f250dd67ac85e91c690c4e08d8057044248f4343875b1ef2135c3968f60813f087c3a4898b0236015c1108375013e0c4ca3b430f908220f42a1409f89c6210441e809f0a8616ea04fc841107a150c357830f1be223cc7a38f3108ae027a187c30f08e60e4e3ab8f3a861f1a941e083af0baa178c97782990a960a5418743758236015ca3b831306ea1cb2189c75b1e521b1c108421f8096046c02b8221043e115c234846b08c60e4c1898375871a0e241ba431386261ae4396c6b513ed1ae67ae859d1e511ad602283c1075e2ffa2ddc6850d0e3e4c7b08df11e8d0e4e18983928a870c4441493ca843f012c08d82210626087ca37946889af1a94421883d062207d47c98e49099a1cb21bcc3112795087e110811b1c52012c189821f1322498c59e946f021f39bc722810f0df5087e110804b062651dc35280450236015c12c80551086179c42083c30bba175441e81df0eae087c36283cd1f1e3d0441684c11eea1cb44ca8f031f3e205c9e5421f8eae012c189947706f21b1c10f4379a8ee1b446f88f8e843f51dc41f926c8237015c12c80550442077c7068ef902360de426b804528ee1a9c36386c51e6e3e2c4c28eb10a8623f44c38e6911f2087a2a1c04b24c624dc59e88211c7a11347b5421f8096210c41f91911f161ae47df83270e961b1c79b8543127222bc10f94428a87150c8ff44d786f2046c02b825900aa383411080619df2012c7c2831311fa498c59e8e3d007a24dc35a81df0d4a11349428f6b1e6e270c26b923f1cd23ac447c806086f3015c12c8f5506f20e963aa8f84861f0c3c4fb437980ae09647aa811b1df208841d283790b75229e20b87f28b7751dc12c8f370d7601547068f55020e012c11081df0d8a3e2c4c28eb1008a23e4a2185bb114d23e601380291c7a488474843a59df2210c41f8e690e9640143638f368237) (ReplayFast.packedGroup 6 0x1e568dd840e8ef34f9c4ba474d89ce1912396c89f12f2190236ec6330af91ae68a886408d1f4dac4a985348d0f02e47684685a2164de2326c6130172067a2ddc3e7033d15161ec8544863f0f8418f45b385be101c93f4583a0c208b47e2454585be0df418f453985be0df4297c3ff06a514b61fd91c68a1b0fc44ed44d392ea43ec71844c7880e4632245c4fd0c8912268d6863e840f096c10344538c5a15ea222c62d0af90f3608e8512874b08ac84343458f2a26fa189d2590a650a8e31985ea84b3187c1fa93de849318d40e841198232492a11ac2df07ba4a82119d41b0139087e1fc9454841f180447b8a78823703545884097812e248a08cd12b14f1040e3b981371f2d03f633686750e51018635f88190ddd0136026802b1bd1017e1ea87110be6212a02cc27b005e12b40f791cb1111015636e86d91945011e900854a804f130434d842f0a8a14e44268b3b0c9a1432007c1df1082210c02a821f0d4a2624a3b82ed004e016402f8f5100c2040c78880470a5603f47aa800f23ee0842007c8430bce0f0c2ee85d51de604642c183cd1c0a003c7b241199de6091479492e50ea63d943628f5c81fb017c01381031e2201647a89477043e0c4c35f86c31e523d948ef8ef2808f017c01381031e2201647a89477043e011c7aa83130d7e1b0c07e404780be009c0818f1100b23d44a3b821f008e3d7436386c90d8a03f6794906f01fa3d92023c059004e017c7a881031e22015403094770d4e262417686a5043e20f441f8731048a011c4c7918922ca0dec2d1840b021f18ec441410380c20164013805f1ea201544c482ed28ee1a9410f83110d0a3d84745852f021e3d5434382110d8e1b243628f2920de040c7b2410f80b2009c02f8f5100aa26241888f610d4a1a14745852f0baa178c2a592ef00c251dc41f86bd0dc22c647ae406180b2009c02f8f5128ee01544c4810f1e220c447b088050ff60182087c803101601867b286bf1ea9017e02f87f70cae0b6a02fc05f021e11cc030410f89821fba030c23500c2046c10780551312043c94094771c2e087c1e083af023216ec99741af8fae15ea08cc2ed0a561e645d48249046637ac7008df90dae1b3470d406180aa385c08c811b00aa2624087831105da51dc352821f1086179c1e185dd0baa077c03081af062606141e68e0d1df2003c7c541af9c023cdc24486ae80c3015470b83c1075e06bc08d820f00aa2624087928128ee0bb410f852b00be12247488e0d0dae3e2c36286cd1df208c4030411b841e01544c4810f062251dc10f82351bfa046c78a83130d7e1b0c24486af1e4651e4977852b126908d602a8e170233122c0f98118823701544c4810f06221a9410f81df1bfa046c786818508e63bac97782350f32344a08dc055021e4a044c483111d0637f4014820f0d4a087c4218841009a046c7918821126a24e429588af265e38e403184c11dd614b48fb874d1e35046e02a810f13120c4408d9476841f195c08780551312083c3cc82da841f016402a8989021e0c44789928110820ebc41e83bd25de4cbc7c6848b091211cc26184c10fee38247b58f311ede1de412487fe821f015470b8059021e1a9434285d50bc6152c99784c3098220d2087c0551c2e0f041d7810f035f4cbc26188b2821f0164a3b805513120bb410f852b00be122c2448473021e37f478a8f131e3e3c344028687009a040c791811b8d8a046a087d477035e1b34362805f0912122c10f91f1021e0184706410f80be122c24491f128ee06bc36686c508e6016435386a5043e1cb4087804722ba20b47bc410f93161d240878eef264e3d02087d4770d4e087c4c591d1009a11144c8926300aa51841078f01167a043a107c83f234106be02f84730912122c02a898900b2465c0d7821323e22ea20d7c5dd0bc615ec7c48f6b1e6e3e2c40485511891017e02a83af0d4a385c1e088f3041d016602a8989075e0ef402f8059090e096202cc1af004e01647aa41af80be01544c483af077a123450c84d280b3009c3478f610d0e017c0138f1128ee01544c4821f075e0ef43b9831f035e3ca43a98f5d0d921b1477980591ec9084ea3d82131ef9093e1c0919682533d047d185511ee9009e3ad802682071d8495192090f05009e0138103092251bc1d24103868a009a04fce1b065e093a013c02728ee1d6c0948f370d7a131a013c43909c651dc02a89890d4a210c42085d50bc6009c36191f7013e0a8c24c92ef020647c418888a68547027ca3b80271086210435291f70d86017c8f881038eb61d6402a8f811f0a22ec0818e3c813f009ca3b86c30545017e32a86b8804f51dc3528027013e1d5470686bd1c29009e3ac9477043e0154083875b0eaa51bc7c28f8f1e0223e435f88bb12123e8c013805f08a627142798f75091a16cc97749118c7621f2484cecf1c8923e61168f00914f1a142a5483587820ebc14a46af9e1a0edc1de86bf0d863d2c3578eee905b20144058f1e902f1d647c045b3902e344c2d98d10902f16d42d88d1c8feb1d6c7c047ef908620f49d6474b938e4492396c7531c291b5e2a8890901f91b5611782451dd51ae641988a68d6b20f441f84170cae220a357c3550462341202cc059135d1a1602092f28a5b3c641248e10833b209c41e883f033911361618cea88931cec39c8dbc85430a84675411980f2))) (q (ReplayFast.packedGroup 6 0x15c00785e70bba17542f18ed31e261a2411f80a11e6207cc91e898d22e6264c746931b1ef2075c95a81ed005e2a0c195827d1edd07ce42085dd107e178c3fb89b9042502868ad802680f7195c7b040598096009c02c915b0da63cc412e875706e90166235845f08ca456c7008f2903e60e4a015c03519b9009e02586d300ae003c1e083c3075e0ef436a854304ca1ad403d8059014200ac1408df31c321a8498d802705320c6c6f58e111bca0a5c10e4281801e0f042f383c3075e17742ea83bd0bc611ac7698f790d424c6c013829906363a347b7829715060876179828119ad0286789846b1bf901666fc846b1de900ae00783bd075e1dcc18e86d304ca1b541db802b1be6382417a845f0142380447a83531bde0cb467b402b801e0ef41d78773063a1b5423584631da63cc401581d7256a016447688f50e92087475746b580ae012c36a86d3001e150c94b46af86c24d9a2a1c04b00ae003c369826125fd1346420883d24651126409923483af3c4c17a8f7883033d1c17a8f0c82530cc47504059877a0edc1aa8f131dea01647be40a19c36003c6f98dfd076e0ef46fc835500b308940eb404b8096016426880570d6a1a5c05040e5801e11246fe82371be50286420884301ca028433c86f28143210442180e525a6206441e899d0d02356c0c08d5b0bc617742bd88411086039441f8d590142150c870827f0892338c66a8cdf0e7204a2224c00f0472090c76140a19ab2210442180e5107e028435784491a7103969f480e48d6b015c34b800f1086210435a86810d86097c37b46b58cf21bd20fdc843107a1a4c39241eb904a23620cec00f033a3b0c77182f71cf506768f182f505f23a0a0c0c6930e4d016602580590d86095410d40778d2e473202cc0770cae07ac02b84d100b20ef41db8355103235440bc83c1075e003c976828f1086179c2ea883d11960604339819c83030f042f3808b03f501de0f5805709a201641de83b706aa206416d40598bba178c02c80770d6a1fcc8b4857b030606040df801900e51ad603b883d107e1ad492781c310fd1ad603981cb10fd01de02c884310821b1436b807700e61b8c37481c10d6a1a0236bc5dd0bc6006400d924f030207042bd80790dd22672362c059108621042ee883d107e178c36280190036493c0c0857b133a1ba444181bf00f11b1603b80730dc61ba44418681037e1ad6010817c89a320bc08941eb83d60a86088930884f708dc1118eea83d70edc2ee81b70bc64bb42f385d504f644ec69981ea84f74bb401a8073023a07ae34b85e707820ebc007828f1086175441e819d9c261c9c26740e58dc64c6202ec00f1dce0bcc74d40599032353a025c057001e0ebc1de804b00ba016418d92ed001e3b5c1e083af1c7a0a3c13d8bb080b30174025800f1dae3c5411b8035001e3b5c0398111022e04747348e3d1eaa0164017827b1f0207ac47888b5111212ac325405d9e2a003c76b82f505e63e2498d8e908097003c76b8f15046e0ebc1de826900960c747c482f5001e3b5c6ad8cd704fa09ec35a404b801e09a47068ed71e2a08dc02e804b1eaa35c48ad8ef901ca34147c5405d801e09a479b805d0dae003c76b8f15046e3be46828f8b102626cc36282a11f09012e70683b7077a012c8ad80e506a9012e00782691c1a3c5498280e51df23e2c197804a80bb383479b846109a1012e706804b001e3b5c78a8237103e23f493188fb231200ac0ce8f6b1006512402e4d7188ce13467b5882709a1039677c800f1dae00ac78a823d10820edc41f83bd11ea1b2c7588353065a1fb43fb881301ca3e2236bc1e1001e3b5c78a884310820ebc41e83bd26361a8418d8e910d021e8c3d482f30d9a1fdc413852b1f161b5c7b546b59c7a0cac7c0422f801e08ec1178ebe80af1ad402b44d1908220f435084d080f701ec234846b1ea1354e11d82231df124d67348e6308b6397a02bcd5300ad205e49a8f5880af35c440b80570eb6205e6b888171ea909fe0078d7b04fe3b6a6bdc27d04f639026b8cd5b108620f46aec69d0e4d356e00783c1075e0a3c19588b284ff09fc7134ca19942345c6758b371a1d356670a874f1c21355611182391bf134e600783c1075e0a442f185dd0af638547ba81291aaa118469c4d579aae1cec39b8d7a9aaf376439c8d6e9aab003c76f827d1f1d354e41e883f1062105c43f4d51908220fc35f87ea9a9f210441f91a49a0b0edc1de87ad06aa341268ec4f521d1342614a829100fe458a201c40325d532b61dc83ab063502d605480b4816302c481540a5814a054263bcb9b17520dbc5cb4bffa7f2304a5dbc76527352d5e1f79344967b04dc8734b379f9243cc4d54b2d904e234a593c3c928992c663d892be9433141432349c58bea19124e1c5f513350cf616c833c932b0ffc4ca49af8c3a390a4cfc50513370feca2b448b8c3a122a4cac37d21e9261e20b8268930b3b3411b823b044642024c0d1ad261d25f6496858f20f5254e8658753218524e61fd873f01ae3eda49bc89b109524d6007827d000922ce1e088b29247502c00249098472088c11d8fce91f341641168fbc91e7055c0cf48db87ee269245dd3cd265922ce0078290914f0ff48e3483587a609fc0cb47138e26236a416c3cb1cd520861e5861928bd201627d8b368fff19044a189788ff710ec26c47ef87de) (q (ReplayFast.packedGroup 6 0x282226bc1df09ae0d8c17b82f313f24124825859f902a4e5226bc59b14110ed600d80210316166c0a884d7141200840c683b502fa07840ef859f1dd23b047518e81066a0be479088131e39167e0f081df0b3e0bcc74e832d1d79167e73e832d1ce9135e50783b5876a06340f0802103ca135a2cdc01b004207940ef831d06361e640a9454388a216022a0ca7d14e61df453f44df90321bc226bc35302ff05fc1aa446389d2423a223c1f704bd110628084f3167104067d48fa71f5e04047f743f78bbe17942bd86551c3d0f0e28284f315b90ef627984fb18490ede391887c8727431c5d443798746073a123c379048e09141218fc2848f0de483482471f790de611b934086eb09844c28a62867b05a41b287b507ea441a199ca7703490ca63918e88861f188427882dd8876137a150c79f1e7a4c5214cc11b22a23472142c61903dd0a0629281770afd09f63f187dd0d0109962fa8cc684bb187c801414b87ce18540a5934a84af18742f7889b1c6108fe46b90fb221908ee738854a843b11dc41b421391ae43ec92591111091084687b89aa841741344d542078bf604fc34741f3850a0a2c1e241f18dfe1b1c3404127824e0ca416e88cd02e107be2f78642802b492c00a87ae83db146430c855e83030ef441e83af001e0c6c3d44129807e3bc421b86a110a1029638080a1810612a204fc4510cea12a202bc3790f05013601b82068097095c0948eea8063003c7918ee705ea3e92013c54121910006000802710360282013c04d0062015c02580270da6003c13080a50302495c26b859d013e11a4108409f801e1b4c13083bd076e0d5404f8dfc83033bcc23492571bf102960268115257a0002026c0a10062015c02580270daa00042c386d3001e0ebc1db883d107e0ef440d882706aa0c74130804d014a060472c8655053e33d46798cef19ca339c67485f307a251620c0c00f077a0ebc18e81811731029600783bd075e0c742c3883d107e3bac75f8f051cae0bd432a8cf91a02340c6728cfd07e20a942f991c6809b0edc00786d304c20ef41d7831d06aa1b5443d804d03da3bac75f8f0505ea33f428080a483db003c1de83af063a20f441f81811e463964199829f19ea33cc67785f30ea6471a0c0c00f065e3b9c7d28e7305ea0a7c672404d801e0ef41d7831d107a20fc67b8d0b1a1a341c1e88757005500c601386b4805717cc30e8936804f013402586d300ae003c0158269004e00c441f91f103563282026c04b0da6015c007802b04d2086c3648001006220fc8f88d17107a3454675915b0bce17742ea85e31a1e1cfc7e48f411dbe38548be89c70caa1a2407d90fb1a22017c026402780961b4c02b800f005609a41db83bd004d00ae0188057009600042f385dd076e17542f1818103da4bb432a81ef0056047489d8073039e005c9c841ef8ea651a20c0c1ed061e456c3df8221001e1d4c7a08edf1f463c6c34492ed100248f4722898d22e6231a018c0010226000432a800f077a0ebc02b8001104e0c7440d81810096456c36988430782177441e85e303de4bb4150828f079a24d401c803100e606740df81f11aba09fa0f8cd231a62038c65341ef907a20fc44141ed908620fc3a0418180ae012c000915b0da6003c8f8826909ae479c32880a1001e0ef41d78827063a206c2ee85e3014a00c40ce40a5907a20fc6728d011a0633f41fd85f328ad0286089800080b314642fc92d68063150486485b702561612017c03908610006000804b00ae003c122823b1d85009e907835704310006013915b005e016401381e100961b4c02b800f1086179c42085dd0baa178c0f980011d8e1ab405082ed00621b343408683247a262c8e8923f0cc23a7a018c5e30bce003c2ee85d51d8e00c44218841107a20fc2bd8dbf1b8620dc35091f70f523b7c2958d690b3e1cfc8df40a1804e00bc00085e30bce003c2ee85d51d8e00c402b804b03e6016436983af077a02843d6857b1b7e3634a1288368143009c01780010bc6179c00785dd0baa3b1c018805700b2078442183af077a3b9c3669275063a3634033c6610af900c6007854d0aa2154c77380671d3d000602b804b004e07cc02c81e1001e210c42083af0bba20fc1de85e30d120284350931b0d020c6c35386cd0dbe15ec4c69173000233ec6c88d8d03e2085c0188d810f763a6a000c04b0d12015c01381f300b2210442181e101421a8434086a70dbe263c8b2898b23a226348b9883d001e0ef41d7931b06361ea429585e30bba1b342bd8773005e20fc02e80a5254615440008dc31b8211042cd896f0be6508c6b489b521e23f22052cf0d05e63a1a02ec05d1e450286025868900ae009c0f9802f00b2078410586d3001e210c42083af0bba20fc1de85e3063a028434e86810d4e1b3436f857b106e262c6df8d131b8a363c8e88623042e060491f8d9f0aa20fdc19e40a1801e0ef41d78057063a012c344802703e600bc02c86d301423c6479d8f930d5a48f417a898d1316363c8b991d1106e07c491f80011d6a111c2a680668143003c1de83af00ae0c740258689004e07cc0178059014206040ce86ad247a010c4c6898b132245cc8e8926303de48fc0528e2f1d4a075e095931e814b078417a868d1c923ae470c812b0046029403940a1801e0ef41d78057063a016413e88b31a5d00be02c80270096) (ReplayFast.packedGroup 6 0x240f8427d801209f23b5c0091a1102c600480b0816b002405a4749801243fa3a0c00928511bd600492508de700243b546df80123e1a36bc0090f0d1b5600492dc8d8b002475946a980121aa235ac0090fb11ab600493608d5700249ad46a78012453a053c009014d1a8600491c08d03002434040238012008a347c1f304091a365fa8bb305662f2a344c0f3023d08de11582371f75077e31684548013077c00446858fa63b5233fc5f104b119f64a290ea85530fec2f982a88cf317cc68e46738a0a514a328c5f320f638c22fdccff285d17a628e85a50afd177e3c385d58c1e453c94945bb8c2221422dbc34d068e0f1210dd20525b2086a03ec04f00fa22422d9c2ed0bd106d642681b48b3f0b9499a45498a92440229bc7cf05ce0d5a25fc3e7281112d625f84b50a6e17aa2cdc28905060d3a2c1c36f0421150647190f721f625cc297d3bb0eb2191217cc72305f2234a0f6c58903d907ce00781f28503187458c41818c1a06020ebc635050100ee01d81d6897b0e042d941e18c2250c2052c4bd0149013634c804c830b07840c244d78e363aaa1dac00f1d7d0ebe0078df2870f1fc43f6437583163e421b5c22106d50d9e34993b48603003c18043638d2645ea19bc2e70ee10cd62f88b9f05a217d419a832f18d624ac637886d05ae31a219ac2cf17250cbe469872301860e8c17cd28105250bd682191ad285d0b462f98baa84231e5432141e5842225ca0f1c3e50e46415a0efc1e303ca0b441ed94010e16000c0ef841305b5077e1ed940103c6077c14782f5018619f4339872485eb0f6ca00870b03c6077c147808d05e90b461688a1485eb27bc8398a3885b720f49d942d18582280a11ccde31621088e47c822304723f1a163c3cf0d55012e1e3804a85531414a2b427f81c61cec274901484f70f5c1b3840e80f71dcc03d422f87963a9c424420d87960dbc342892c83d744f4a1541a98be642a20ced271081d054630d8642804316540f7400980120082062c5f30c8501ee09b90fc80bb06c4186404b99924e22018c6150b75008650a82cd13f9007e1ea87110a023382004c4130011006e39f80e303510026004801b05b6008400f8673001220f400d867d00021c9c01886570eb2205a018c6730cfe20f43d185d50bc63e4c10685b102a2152a010c01f0ce619fc004883d00361e8c33e854100421c9c7c9875900f50086004883d246e006e20b801f00ba002441e883f0cfa19cc393801b045e4e540628a6d14de29ac30e87110fea514a00dc67d0ce620f4393800103c2006c33f81e503d620643768355004209fc1648a6714d2067401881d7009500860f081df14e6298c53a836304f63b0a00fc009075e07940ef8021003e0e2c412831c803f00241d7883d0cfa19cc0f281df05520e249f4831d063647bc3938773026e053400f827f14fe3e5c52242a9804219e433986f08043002411782a9004227641618a6485530e249ca422f83c2077c1178d531dad008600483af107a19f433981e503be1c9c010831d07120b1c0f081df25e227e41178d551dad008600483af00420aa2163c27f13f9008600d802103ca077c1c58799287a0c6a154c83d107e072c43e40c583c2077c1ba4009855210540f181e5078a062c004801f8036007c08b80c48553078c0f28415078a105c0ef81e126ea4fa44fc420d841a2b1c547877f157d08361068a8b0ef62a320bfc17f0b0508363be8781157905fe11c82231fa1017610689d300ba0d7c0bf82a907960b1c1979379065e0fbc17c42c7855205fc02e83cb06be077c16582d113fa27e41c38335141d0aa643a8a3882ff017450a838f05aa27e20a8c01b004207240a8405d9412083419b81c90386274c17a817f141e017416383db13f905fe0f0802103ca0ffc0bf82a8866f285410689d305a20bd219ac9dd26d10bd617a89f8865f27cc0de89ee85f3249487b8ee114490bd60f0801b03be4acc9ca42a983c20794297429b870e1bb441b420d8382072c0e3887510de282451c89ef142a27cc51f83ef139e4abc51241818f224a4a02ec05d0042006c2cd8151076a07840ef818122463b0c775819d104a088c9ca89f88303060450a83eb13de0f3c0c382d900ba008400d859b02a20bd451f883b065e280c106815d26ce2494485891b05360cda106ca0303be135c10689f9055220648b842a990760f3c0c382d903be0cd481c82a920d604fc4da82f9145224bc855879114710cd63dd8335145a408c09f93971451135e0f081df205a416409f82f91452420c4098827210a4efc3dd8a2c865f28544f783cf05b200840be89f326f2485c4928927145a43c446b8d2726d61eb451485a90a3a0744327857e85eb102443781d085e718cc9c5418180ba104c010801b0b3605441da86730cfe448c2f1883d0baa17740ce8a390302000420f8b3b143e1c3c78c405d8042006c2cd8151076a0bd40be84d70802448c2cf8a09033a0bcc197881300b9167e010801b02a228240f08e7f065e3a6c409819c89af28241b08a1485eb166c26b8a090042006c0a881e103be0d8c4fc85b72042407c19782f5204e167c81245b786c627e40f081df065a0cc4814903305ea167c81842f383c2078c0f281df06c20bcc50a8ebf08020f1226bc59b03c2077c26b832d0662282417b82f320c6418226bc59b03c2077c26b904505e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cb426c402b8056284404b8a330c32107420c821d0abe05a419889f50376278450b402b805620e404b8a330c32107420d832703da27ac41c80971466199c009800d083a198c20d81a102da06ec46886432462285c4d48975073227843e090fb0ffa212210ec097133a28ca0f6c097136628ca015c839012e28cc30c841d0832188c3dd8a37142200ac51588c714160f7c1c0821d02ba07b44ab894f0a6614c409b87732531087616f809714660d5c20285b513e900ae04b8a330c4628dc41c8619083a10646948a0b07a227bc50b83f10c86278401591c712e625d41b6870b12aa43ec4fd855f109205743b9835f012e28cc30c85b513ea101420c87ff140a0d5c1ac821d054a0acc8ad83a907720b944ff876b1cb51ffe04b8a330c321ffa2dac41d083616d24f7c097146620e430c841d083606ec4f5c9f50b6b0624918421d883216d410e8f2a93b3107420d864313b225cc1cd8399120927862f983cb13b124fe279893e83d717cc0f5892c93b3107420d8211073e0e8491844b1883617c427e84b093af297c0dc89ea93730b3453d49b38832107430c940e933b44e44bb864282530f9c30a81290062010c1dd84370d3a12fa4c8c381063d263e4c78a528fff107420d923089631ffc258498f8372277a4bdc41d08323fe48a0828492b317bc1f386150a5610740f78975129e14cc29881370ee6067c4a4cef1097d188e311839f13f923d60dd8a5a8c4720ec20e84190836188c3d8895891b3107446c409791ea025c50b491d89461a02486ca271256290247cd24b0c02469a47ac991038623e44fa44f1964e2842270d1190ddd01ee87d88d7249601ec497409789c2286c47a84f1121a263c3fb891d0a3a180c04b8a210b0e18c40c68a2709c225ec52080010bd61294251842d08561ab413e93be921b289c277865511ea1fdc20c86d90cae2432278c9f5144e13c44ce897b148221ac51d8601129117a631685e8931f165c51549499072062420e841b129218a492d48f591ea28da4c5c79f11a523d647a84e11436289c4bdc4ef127d13fe47184fe926f155469344f189e224da4b7c0010bd524fe31384190836263a27fc4ff13e913e652f84f9156d24de1f784f8923b28bc2c88a36918f1074718878123c113fe08d8a2689f303544dc420f87da0fbc5284097841e025c1f7891d144d083e10788c7083627ba107c20f09c2071c27c420f812e0684255820e812f025c4ec893689f313e427f89e0923b106420d84e90c4e24748c7493789c2106c52a84f9126e27bc52f4937812e290c52c81c713e6275a04bc09713e923de41d841d083624da04bc09711ed24de313898a91ef07044ea45ff81c626e2107c20f144217fc526893710d6293a2ffca3b10d623dc4bd85fe921b42e439e90ac91ef20ec52045ff8bfe062420e841b120224144e6893f13664cb4520420f89c224344b783cb09c2106c1078a47149239ac38784f911ed083e270820f0e1e20e45518aa91293062420e8419083618a427788bf12921d3c26c420f8312107420d925b0c522a94554841b09f2083a486c41b14aa295c52184f91219274e39b907889c313840e089d293df0f2c2fe89ee93e727cc4358a6093e70fc44f94a0382f61f9c9df409789fe025a463c8c71475081e3bf820693fb107420c86230f624b0c8c149d393aa0b5c4e949f985be44d24f9d18f12961f2a4f7c70f249927660de89f093a7285c0e184e189c227d23e5c6270832106c39b938489c31f2c43584e0812f106c84f85ff012d26e620c841b0c5245840d344e19482289c957841b0e6e106431589cb113e13840718a049367106c3a78755095d26764f881c713a9263e48e932a926f18ac20c841b149613a4957891d8e6e3faa47dc3cb26f11f2e48e8a3b0f96263c41c818911f626744c783ef10de28dc49b898c91f728ec52088fb131d267647187d90c0227c40e38938926f18044f881c7126e27524c7c98f142e26464398a40931f0ff43158a171072062420e841b039607244f889d5144e18048878ee0931b0f2c41c8189083a106c4828925136a4de440490a89317336c8c7497b8c5218ac55c496f8c0217f452449358e1e29e248ec629144d2436387820e8f9728ec4868a37123a285c2fc8935145517e620e877b0bf247843e54935942e28ec49a893985ae275249bcee1144d24d60c4841d0836071c4f88601144e18a492d870f11e124764398a4111f3072c47c490d90f6285c4378a410c5623ee1fe818911f618044f881c711f123ee41c841d0836240492d89cd0e9e216a47cca271256275247ac86f148123c620f8a208fa31f44486942e919717e446548d98ef617e429848cb883a106c41c877b17ca2472463c86b148122ce47189aa913718d485b489187b247f2444c0bd0156008a40fc79117990c6e768814d07be4ab4141831a902f13d461d4815a62a1e7c79647f592f631da11cd0f721e208e218fc2df063d1fce3c885c512711fc611382c7a27e0b1a3ecc41b083a22fa3e8c5c30b821ec42ae47cf87ae33823dfc7170d011e8e1b4836517c51e565f7836118291e2637181f521da0d8c3e882730f121a023c8c3fb09ea08c639f89a4844f17c42454225844a3f5c1139066844b08941188fc0847b417411e907e8f0f01049b847838a0a4d522efc69b0e021a02004c0090bbd175600485d483e3) (ReplayFast.packedGroup 6 0xc4e015899d0bea187c20d841d030e173446f81970fb225d432284ad1441015e0158187083610744ce85f50c3e24044df892f0fb225d432285cd11be065c2568195114623ac3348667000e198c32e866507de0c4c207898d00ad17fe17b8a4089570bdc4ce84ab0961025e0d082f70056064c04b81d10bef21b4520452f8a5e26722f6c3d714750bde4ce802b05ee17d40c388f7144d0bde1fd8a0480af0bdc41a80568b6b1e642a244ff837e278a26ac7d70f9a1a021ccc02b030e107420d88f885fb101c3ef886685c7148c17142d985b20d9417e42a59daa147431b89590afd08761f180b7033d00ae015899c817f18d435681b6805700ac4f8404b89e60e62015c04b005602fc10e8a2b0bde187441d81a103121f6427f40bf8056012c4ea81c5142e06e41f8861d107628ac4fa85ef03121f644e388e312ea216c588864509aa289a015ca4100560a9402580bf14750ea61d48a2a85974554018414b87ce0b2c6768949006102fe43484b0815b02b405f802280970a94025814b0fa228ea0a5c04b054a28ec43b862280970a9451d8a3700560a942da820f0296161c50585ed13ea06ec50b83f1009627d430e885912b61eb450888c7277d17b651392af0e6e13cc4e5889f127516d651b852f8b1e28ba0a5ca3b148228dc2cc858f143628bc436820f142e282c27c83c7029627d430f9379125225146ff88f082972904436814a884f109c35644db8cb2021c07744b19456165451b44ab90e229021d4c589145d0e66875894712750a9615285f31072107420d81890c3e24144b989b50a5e187c41c85f30312106c20e890512e60e644ea8679144d0e660e28a168627187c2f983ef1fe10a964fa81bb029706e449c8a16805727c40a5899d00560a942f9883b11a2275410ec21d13e90a962f9883b037223444fa41818c1e1474396402b805628bc0a5899d13e206040dd89f5038a214c48689e509e650cc95741819476052c4ce861d13e2060409b8a17054a0e6418984ab127e14042ff43998c8e25cc878932b144d0b2e021931b24fa12fa152c61d08360a9451085f10c7e25d44a084af0e160eec25f42a59442187441d85f109fa16d4152418193e20f9c0a5899d0c3a20ec018808d03020e6454a864d13be14143238973228a1f2c54b418193e226740a58853012e0604165888b03d90b2e1f3864d074600c430e841d0596190c4ba894f099a12fc3b98531137106064f88129029626744f8820f03020ea42f8893f15510ea60a5899d0c3a276427c8a36859717bc16543998be212c4468898e8597279c2fb83a3059629ea189c41d0bde0c4c0f7420f91b24c541958ed08297025c0a58a3283db00c430a92c5097d052e0f68a37041e17bc515820f0be2288426d851d13e2083c2f681ed00560e6451d83a907ce20f40c580970296078452086330bd61294251827d135225440e98a1701723b4427c8a27141613cc1e387ef0c8d254604b895103a526a6319851d0d5a3b549df89598b0a169c2ce4951837227d21d4c86d037629840e289ed0a0a0ea455c420f805627c40f68399147627c4107886d037629840e289ed11a20e847258ab8841f083c50b48d98c2a14743cf814d0e5b169c2a5420f89b627c446c8a41041e276430d872d13b2186c30f81b914b1083e1af836914221f9c20388f521ea27d410793ee91b313e44ec861b0c3e29644f881b90e5b0b5c4f244f986de282a26dc02b145d0ea606a872d09b50e665178a41133a0ea4152899d09f225644fa85f3073224b44df8945037619e454b4399873206ec319883f03162a2454c851d1da22a5c046861b0962476454a48cb8c362a5a1ccc8d912a226ec7cc83991196186c0dd8a9692b32a7c0dd8a5c91eb10243f39132918f05ec4fa45ff95522ac420f8aa489f3102c4228097110d07b64f8802b012e1f4452084f90bfe07b44388a9c83db20e42f981ed1536234447a41ed90e217cc41c841d083607b44638a5283db21c43e985f31daa1cc40f68a968bff21c455044f9812e25645628ac30fa617fc2828a1912e6451427c8a5f1daa1cc449d8ab689f3025c56281a109f117fe4eb83ef156e025c56284f30bfe2a1a4acc2d712b2267604b8a3292b30ea44ac89f50fa63b5439885f3037227940f6c61b09e607b24acca5b037227a24abc61b156924ee20c841b0c361362468c41d0836231e0c4861f24611ffe29281770286447a3e8c86914811f06323893b12ed0ea630f83a88e5b251c32344db8832106c30d84da8bef025c3968abb0bee2ab2396c5ef0be22aaa074c0e9004513e61f78ab709ea13e21d4c1890836107441c85f3117e25d4062402b812e28cc4f8802b0be628ec1d48a3710d221dc5208623942e24fc51343a9875206e41d489d5043b0b5c10e43a9812e28cc01585ef145617c451085f314760f9c20c89f50fa2290443683a91416053432681d28753025c519802b0be628ec20c87d1148221b450b83ef06de0f1c2078929128a410c1b6c4f3144d08760dd8a168057025c5198419083a00ac3d6821c854b27d40dc89d48057025c5198419083a00ac10ecff9227225dc9ee402b812e28cc30c802b147608745208869146e1ed45088869146e21b450b8097146627644ac835f06de28ac50582df256d087604b8a330c3220ec3118a3710ee285c2da89f5037224e20f6c4190836)) (q (ReplayFast.packedGroup 6 0x266c5eb441b995a435c190432983ea445c149884d1eb5012657084190bf2225c02481c9188e1f1c43680310392030ca10866b08360ca487b89730ff10ca612e8bd6809317e40e4889708322b8402480f1116a23044628d570e8e12ac3e388d30652245413890190d4e4232462c5f910da1062460c41910ee17e245ac89701e22b8402485f903921fbc20c851110da355c3a39014883733042f8841a91633fec07c900e895712ac6f047f98ff219142f88dcc914b062c36f8f6d04e20b6a44bc1bb0bf1223e8468c468fdf14143f744eb856e2efa08dc0d50c52046c39b84ea908f135c340483598f613e464847f9844e30a220dc41b199d1fce4a384628fdf13dc6ea47d98e3e1c6434047d186fe07d416f8e85195a467c138814300451f2e30d80d70f931cec23147c785860b3c69544afa4be235c25747c5879e065a338c6711d911f064a28d1c8ccf197433347798be6191489e896c8ea3235c877472da23a23844d546798c3e229412e466b8a0a372a20ccae105ae1062313c62720f119a6420919a8cc71f144a6866280fb3b14a254007800e01f200ac0070029199e003866a8ccb001c9634663800e247a32ec007112d188e003888e883b09c436a441995c2106460881c3171210744398c4c80af43dc02b44b38e1e12ca153cb11054e04222ffc773108d106620c85f995c20b5c60845f79cba3c0c1bf90f88833106462345eda76e252c7e4452f8c3630d2257c9750cf1106662584af083221c45eb852f18922b849a98c2907ae14142f98c350c3643ac06b873b0f9e0c7c4b989750e1630fc8a288d709ba1ebc24d808d276116f69d8841f0b7a504a2e6d3a705d5106620c8c4a8a63107c610441995c22f5c20c8c4c8a5f06ec5b644198be6106227fc3d128bd13e627a87f289e317d464c44b185be3482257cc4715c2312c5c4821f17ad12b67ad8cad0ee606649d08846895733344958dd4883b3bec5eb441b933e32c220cc79118690ea69178994873318a439d80e31356457c231436d9116234a18fcf99227a0082189c4e705ef1cfca03426d89e61cdca03417189e6514a0b6c04f02b7036404bc8d721f6025a09ec3f909e6038ca2840a385e209b204bc00707ae180492581971cd6048c01688b080af180446a89b5106a29e2025c7791bfd00ae1d983188027001c3be804f223a3e5c4df8123027a22840b887af220a2332008c8e3138e349c98e87ad02ba2652003c007002214bc00385870bfe12ac0098a03133a004404b802b0bea289c30d804b0c8a25fc45184f1142d012e1b6899c80272674003804b096100460258a36800f012c04b8007153e0b045424007800e00ac4ce85f5030e107420d8011095a48c2008c0070bfe12ac04b802b133a17d430d85f7156e2a5c1eb85f915620ea4548944d06d20fac49389291ca629c487d89450e16023432384e322362aa48cc800d885610b425184a504fa26a2003c99d02b60034003802b133a17d432189d912ea0d7c1b484f911ae284459e831e801b025c4ce88cb005626742fa8187083a106c918800d005626742fa841d0836061c918809707322a4c2ff841900223cbc24684871e6a3c9c3fc87511e92217c79f4011812e0e6454985ff009611d4239873d1e9e3da43a887f91ee6217c7bd400d800e025c20c8f771e8a11d41cc8a92800f025c50b8773005626742fa841d0626190c4ba894f0a62106c0c392310736235c0ca819712fe228c4bb889d128225cc4aa83a100ae0bdc3338013001a001c3318419164e4e1c0a088c1118a1f1c4d188b502da157c3e4880d005626742fa8011000e106c16b82cd0eb61d5c25780a2875317fc25587e702f60a94558404b8bfe12ac2e683a900961eb42f6899d09fe188c4348ac08c4716244bd44ff875221a456143a98bda267427f802b10720ea2025c4ab005626742fa8187083a106c76a8869009620e41eb85f7120a25cc4da86450eb2212a1d4c99d0bea061c20e841b075248c22fbc4ff1339012e398802b133a17d40258ab68bdb17b44348a3a8bdb17b401583d7107226742fa8187083a106c5178619246224142c688d512e626d450d87af0c8a446c47845ed89561736015899d0bea1f4c76a87310096289a27fc61912ad12ae02b89f48733267420c86d90a021f04236409780ae27d404b8a3b107200ac4ce85f5030e289c30d87d912ea1d3404b8a3b00560f5c4ce85f5030e106c20e8839144e186c48089bf10961c2c2f684ab0b9a237c3d7808d073204dc2c3892f0ee6504c3ec89750c8a138c8cc867909fd17b64ce802b0bea107420d8097147620e40c39231062726740adc61b144d025e17b85f680af00ac4ce85f5012e015c25688d080af267430f802b0bea061c20e841b062617b441c83d70b9a24043ec88df137e25d4497884b02b6015c2558a98895b20e451d4313862620e42f643138056061c20d841d133a17d430f8901137e12b41898773125e17b604b8a3a895b267430f8097026e0e6451d43138056025c2f685870056061c20d841d133a17d430f8901137e025c189870b14f212b4557841f20e22a9c28e858d158512b60158187083610744ce85f50c3e24044df870b14f21f644ba809709590c4e015899d0bea187c20d841d030e173446f8197011a161ca0987d912ea19142718901137e025c8cc831314f22abc256c74d156d) (q (ReplayFast.packedGroup 6 0x89c0c5883f0c66185428e85eb041e379c1f1803112f649bc39083911fee424480485a701ee01cc7ea497b881218cc0d5808712f60a94254885726263ce2117c63b03a608bc16b8e32931f1c6433784be845f01744ab899d045e0b5c4c7422f81860e8c469881f26ae19bc32c926f0e8a08bc39083911daa25342b68af8933b18ec4ce81d293472f6c2ca8bd4933b0b5c31d805d12ae1ffc4c7cc0f18162f3460a8807181925ee38293a88fff1ffc20486150c660f8c06183a30e46234c7ce868b0d6e1e7413981a904fa143a390c97b0e422fd24bdc72112f526360bc80229303191c3218d1d09fa187c65f497b98060dbc5f0495996560d724abc63b110d143e2c2858126ba17847a1405d80ba2ba4287805d12ae17c456d495792ae01741368adc92af017456b4955870227e24a8d2a715b50cc61988ad49297174493d493f8e121a0248fc31303a51e5648f8ade8e431e8c3ca435d85be0d7238dc7210e361a02331c6630045247e2ca8ae491e717cc2f78b508a1f18ec479850e922b16a444d490d8356074a479c63b021e231e3c5888483530e8c0a18f9d07c6062c0d446b78e46234c880829683531adc9028efe80bb18ec442805d035218ec441878b8f26234a35bcf9d0746030c30983e303161b7c90284a5035a0a5c390871b0d02112c00085130a6b1adc26743e98fd21b4202ec63b03a606a43ff888900b90ec64198580861b1dec29a4305886e4cbc34e921a80bb18ec02e888484a7481414781ad801e0c1202ec1a9035a18ec0e988830c6a1e4c02e85af1066094c1d881b106190ec60db83b11c76231a02ec61528221c6438f84d524861f6401881490f2620f43ff863503161e2c9a486c10dbe481441b805d011506b631d88850c76074c18981ab03521ffc1f188f30c76074c0d685af062606ac98583e8861b229401841ad8c7606a40e981ad03560c32479c19f0ba623640fe88f292030ee493048f3851e0ee49f98cac91b31ab4902808a861b1ffc1898883061a2212189c0ab06250c3630a94110e321c7c26a92430fb21e4c41e818b0062052436f920501160c3497b86c1106d23462f985f1185d06a60c9863b03a606840d488d9226d0d86603836117e523362e8852511e51b9e37086e70d01231e03c81009117148c2bf485987c6062c0bb81ad03561ab40989205015646da425c2eb1e711e2e2c093b910261f5c49f46cb907a18d428e93bf11361e2c2f586cb0fda1a8493784a701dd027e04f85ea8a1f143c087481fa74e24020d4c63b0352143c44147c78dca456412f47618be617bc48644b7896e040237ed36309ad1ac621584d48d1706ac3568663a40a41da287c3a303a6089c44288d3165a204c245c1d721910d2e2258680844f20f41d186130c6a062c28e85eb094a1a9a0d4c63b03a60d2c0d485f10be6198c61741a98352379c31d81d30c6a0f8c0c5822702f605dc0d681ab0d5a4814055808b0bce4f1c1e282eb0cee18ec28e848b0af6114441184730201122e2d3807307d3143c080434b82ee05ec0c581a91bce48140d683e303561ab4055808b0bce0f1417586770c6a4f1c28e88850b5214442bd88230201089e31d81d30c6a0d2c0db83e90352147430e848b0b5215fc3d6822710b1122e33181a90c76074c31a834b036e0fa4937861d091623343e3864512e625d487890fb123e1e446b1892d1ac9122e28e848b0afe1eb4a068227939a251411346638352147431d81d30c6a0f8c49c85a9237215fc38f871909a9122e30e85870c8625cc4bf90f1114624543c88bdb285a2f221a5c63b03a606a431a834b0c1e14741f1818b01de021c2f5800f1676486a1a5c63b03a606a4307851d0c6a062c41e85eb010e12a438c888b097d06a60d485ef0be2309a117c177240a08ba189c0bd0d5906a61a589390fee15340d4422f82ee0f8c35681570156067c2e9808a8353089c4ba90fb12e643c430e848b11a20fc4a06822f0626216c35883270796212c0d482bf0d161bf43b08a810cc5089e1138d1d18490d2e1a58b0d103d0d2e31d81d31272231c31d8511069605dc4a480bd129a04021a5c635036e0ecc4a5834a929b02f401a80308697185441e818b097e1c6449d834b1291252e1f18827102621340eb8949017a07dc14b494982ae008c0558030927f1f6425f48c7a74e231c480c8cf02ad231e01880ab01dd122e46387c709f224046d8422f845e122a3b8c5230ee124ee00e8525115524e631d888491e313d4478434b87c60d2a48fcdb312b6366a48ac9151b2a1abc6d2491587e250b44ad8d848d5f0f1c357490d9ba213e46bc49019c6236d247ccc570b2a311247bcc390b2a30ca463cdc91aca351c6b088c71abd23c627e8c2491d72f6c27c8c3891b30afc5ef448b857e2f22117cdc911b2122c617822f17f123466e488d111b30afc5ea48d1891630943c88bd08917122c4ba82bf21f638c45ee481f903e3032466c4f509fa36ba189cd971a9a0c4c6c948cb89ea13f46e348c79c6244f4245422f86c21e0411748c5a3a64ce420148c189e6194245acb2104ff2bd45a1827f1695225e27d8b42906b139c4c08fc8900f13f430d87cb128e4c3a3fcc28f05261a4c40347ef8f521a6c90d47c79b12351c2f68d8a8cd718ec02481ce895717e420c886d10f2012457087ef188e19ac2fa84ab189919ae41a8c9a8957) (ReplayFast.packedGroup 6 0x63472e826701de456c138857d25f6279a4f9c38f10ee49bc4dc8073006607dc149929506ce47d24dcc4010c6a06dc937838f10ee39744c3826703f2451c33089b88ec3009c43b87608d73187c35c825c84af2f545e48bdf04ae2f722c9cbd50b262f3a115c22b1f9527961128fcc935309cc01184a713c91b5e8aa915725263ce436b4761804e1d844d481bb07463e7407889f18286089a4f7cca51336327a4d9cb950cf22dda425c2950d3e0a3a3b0c0271352105c20983a3037603c43b0884b0fb603c41d1804302af055c325938c8ec326a401381bb01e2105c1d1861301861d84425cde7028a089a3b0c3c30c7603c4425802710e21d1c26b876113de26ca425c5af109527be01383db10321f5c3e6921f09aa1c6c0208293003207e40388fd905a219e45ca49b3a2aa03c431d93490b02451c4f7851308fa11fc1338fd905a226cc5ca49ef899e0404021847924f91d865c8876113362dea4f6d12f0e861c6c24549eba2ae3ce24f4c61d1721279e2f1939d078926a601389a910e2276616189d893cb008c444808a93c703546ba49e18be617c46b6481b8b0a206c2be49df8a464e7479c868093b32f7c5bd8bd302362f424ebc4d527863ce22a1c26104be20bc40c86ed0dc601cc927854293ab05e490285b693734ef441b49b393362eb24d4c1bb004d25ee6a58d77027e31f248fcc0d12562dfa452c3d711492436071899c920313ec4cd48a5938e513c4e641e583ca43aa44dc0390931192e0bc82268697147444388850f3e4c5430686330e321c7c2a5827d0c9615ec171834a90b307d40369402903f1a043ffc74709ad198e42f86628b8f171c01047219ba6373c4ad8da28d63325c27c8c788cc7135c13e43459f2a16541a245d3992a107c64544c58b521ac49df44299b3237749b58c9c87771f9c21443098d321bba182c6a110a10c0e5a9899b163d0a5e0c792b884a7148c38d422f898a17aa013c0271985089e33180af004506a61d68ade82934bbc93e82968267187c30d8af28253421c196909080bb0fbca1640379faa08b483e40278c76074c31d805d004e275401b81290266083c44341338fc61f743f38de70c76216444387210722089c42f87d90a2212fc3cd8133070e11dc31d851112a248aa099c44100c248aa094c05d081218ec013818b107e18cc28e860f0bd6379c1f189a9054a3b5413880ab094e247c0bd83c51da204cc33b874481ef233c18240278c76074c07b863b00ba009c32c81490251052e79c827c82930e8c44387ff103d04a6094863b110e03de013805d0c761f4c0d485af113618cc4bd85850bc2174431d8513107e0f8c0c5822f077501f630d846280830a5414980412409009e31d81d3004e0174319883f031618ec2048177062601f407b856d0aca3b54443861525124d8c4528157002e12a446993570e8903de03e831302ee0174204802707c6062c31d814b04a603dc3ee87e32192052490281ad052e1f6444340f7862605dc07b42538c66062c2b8857908963b54443861526c61d120a5c63b0296221a03ec313004e18ec0188886804f18ec0e9805d07c6062c2048177062601f418180270292094a013c177004d0c0e02e807d0b5e1f4c1d18ed51ec610ba03ec05d0fa63b540bb84090c66062c03e85d313721b1c864847728960c2418188368ba7017476a831302ee18ec2ce80f7921a4bdc02188d880fb01743e98ed50c6618ec48f85d10af61b1c0bb85d3062605ec46488d90812062c03e8901289501f602e88690fa63b54319863b123e17442bd86c70b3a05dc189817b08124bf423b807d136620da01bc05d0c7603dc01b89d585e618cc28e818b107e183c2f58de707c621a448f81450d4e481444484a516760a5248fc3e3123e067a4cec61f27a50eee319819f0ba246744bd8584806f03dc02e88690c76074c01b805d01ee1f4c31983e31daa0eec21483130b3a15ec2e8819f035618ec425c513133910a64bd85808777017407b87d3006e075c76a84090c660f8c31d81a9062605ec4dc83bb0746067c2e981ab11b24cbc214847700fa20dc42589b385561ea2425d24303e2399203ec6c707c6062c03e82ab10961d1203ec6c7248607c403e43bb80ba03dc3e98ed50c6600dc204863b035226e436381d7031626cc1dd90c900863fd441b8303289526ce31d805d01ee00dc0d489b306261f4c0eb868b035600d408049b98626075c1f1857b25ee17440cf81ab11b2052486449b386261f4c0eb851107461a2c29acf9d219106a63e981d7081218cc1f1894b0cb222240cf81a900860c12245c273052906a61f1894b033e16040d4848a806f18ec0e9863b01ee16bc02e8513106614d40bd882f035626cc0398079006e43e413049b3862604024ced30b020114d607b85af00ba1f4c31d853503a625ee2ce8ed48a6b03dc2d7805d0a6a226e06188b68a6b18cc3e985850bc217442d7883f07c6062c31d819f0a2608be29a91b481ef18ec0e9805d12ae08bc113818b107e18cc30a851d0bd6083c6f3863b0a2223c44ce858714061c841c880f706260dd4052889b1fea48aa07bc227031620fc31986150a3a17ac1078de707c600c47fb897b09b6402442c80f70af63f5423c8072933b01744ab822f044e23c431d8511031620fc31986150a3a17ac107899d06ea029442b87210722425c3a79094933b)))) (q (q (ReplayFast.packedGroup 6 0x387c2c3841304420f6c2b385650ad60c4c0e78177055a00cc9c780c7240a020c43683c50bd6213c90888a91dba06d2156c63b004e052450d803f1c3e0a1c18981cf02ee15ac2b28567011a044c2df84570b0e104c11083db068621b421486e522b2097c14183c503ea06d6478864712ea235c4b990f10e8e32240da933b08861f14223877f202e42c486782ad2115111e3588720888732245f993591b0636142f68d4488534cbc4c3434390fa031c196d0f9088d0c4e2b3811308260f6c0dd819b02fa455c51242a78c661f9c2c2899511990a1e01f81490c7616fc0fdc48f020106d6323897511ae23ac21440cf91ba1ae43288c54807f009c31d803f019e02be06080ae819f00fc4f180270826286c0a4863b020201b4113801d0d3627ec1d1812b025a033c1e188b0819f23dc9ec84f501aa284480480cf06ae1eb43f38e3f11f1033e4f9900705860cb45e5403f93c6115c50d82210a9a18ec47883430b3e28840da9091215a00fc4f99053210e014e19689a0807f23c40da900f144242b40298a1b2122009c31d89e3007e0d0c2cf8e1f08ae104c110854d254a40ec0fd80cf20ca110c8438931049a09548b98005132642e20fdcf5107b606ec444819b22ae3ce41e2893b050e18cc85d87470e9e42f20daca210c7600fc1a1859f011a387c02d88f1004e104c0a483db11ee033c0dd888906260a9c29286dc819f288431d89e3007e0d0c2cf808d1c3e01b402d88f1004e104c50d814907b632244fd81cf1a3a0074138863512ea25e44a088bd0212035c067825b052206d40fd8859047b4f1c4f3857a819f08f486380cf1ad50c4e04683131112066c1539157107e18cc512cf3912750d0e4f1803f00da23c422b8a1b004e08840a4854d0c7622c447b8a210bce06ec9ec80d5201240341a183271342401c12691af05250d0e45881bb27b203545128a1113e60d0c80345e788260f6c4fd81cf04e2022c31a91170bce4f1c97b4a2582ba06ec9ec915501aa00c46e493ec9443278c23c803f93c604045108499007e1bac21b4a21820218ec510859fa4de073c444819902f2167a510c149143628268a3873d04cd02be05780c313f527fe2c0857d0c6621f49bd88d293c714144f1929b13fe22c24f2d11913f9278e28289ff28291d0e8ac83088a8f151c18443378fc20cda03ac29310a207e403a8bb70f4d0d9e1b386ff0e4a21b43a1430984ce0c2412f49b9a40a1daa35ccd4b0d7232e248acd931a92087c65b45738c6a063441f886d1daa185c2b942a7a7b223dc47c80d5054d16e6292920513cd031e30b80c7241616e2413c633133120964ef85848ec31d8406989e28ec3332c06b8cb48d37007400c93a7017d173e1ed818d0c6a10044ef838e845718d40e74037806e090c11545ad8d3620aa218c5d10b9e06ba11ec431093108964f28225047912de2f289de886300e4a0f438fa2d215ea12bd2ef048d05263b0838f0b5a1d840138877071e16a464a882f106616bc438863b080210c4289814900f2282451084b71fb2091c9fe89888293009c1c785a90b5e1d84218863b0a260f6c12b8825274e008c902807f029120960398a0884af009c438838f0b5220cc43b84310b0e209c0608a050586095a218c38f0b5e16a441288cf0861209601388710e8e21dc1c785a90c761d8430b85af100a14542008635031a000441781b725121fbc00b84a90e02254a3f7c073017e020c08045d383ee09821c7c761004e21dc48a85d3071e21c416a84b68f5320943708a0e8f2300e403844b7972a2eb43c88ba0845f0a3c14983c1096e08ba1c7c027071e245443b876107b618ec4dc8a210f52287c3ed83ff132a0a6c9648537140609343f74a1f8c76009c43b87a900da0f6c1c78a210dda27cc13081f503f24e0407893a70c6a100490289d713ce15fa3d4c38f14421bb472e826704d207e44f987db07fe0a6c29b8a030f5126e648a86ed004e0e3c43b876107b618ec50589b900da287c90f824d22b227cc41b86770cda19d48f98227219a107c3d44a1f804e245431d8761137201b450586ed071e098400781f503f24e040e783db0c6a10040db817713ae481499e88369373282c376838f04ce451c4dc4a0ba4de073a4dcc6ed0932144420f89b8922b18ec289891500f2282c3b0863b1436287c5108505124528860d581ce943f24541618b949247248c10c893325f5248e7ec892310321a648f585809437105c0134a0b922a009c3b0863b00f2282c48a8079004e1d84438863b0a2a20140e7926f043228648bc892294331d1c50bcb9524522e8248ad3091229254e4a98a158e9e1d5c8624a11a00203e47f94a0f85260a3c38d83b90ee127d60e784132505245648a80270ec218ec507881f90e227d440c86e90dc6207c29181cf035649124fac9f5039d283e48a80270ec218ec505c5131413040406080af13f7073c20980be937326e40e7482b90560a4a48ac9151c2627ea502c1f51eb6445a501c1cf03564efa4fdc63b004e1d841c789150dc627ec40c81cf035645a42c049ff8586164a4fdc1cf24de45644fcd17904bd2456013863b0ec224524f9d147243e160248ac1cf071e10044f9851d26ca27e40d58915277e451c8b889fb04cd27e631a81b713f2099c4fec26113f707dc03949f98c6a19848ad857a93e727cc98489f587b60e3c20081ab0c6a) (q (ReplayFast.packedGroup 6 0xd0c03f828f0cd221f412687d90fd20d621a7c1f700660a3c14983b91f420d4c43e82170e3e110a067c03f035618d431d8e1f01ee009c2098a1b07b64c2403693a701de48144dc807f051e445c4f381f3278615fc067858481ef18ec0138149143600fc07b834f0e1303c4084ce1f07b618d40d5841f02110c4e38d89b882130104189810926b90d3e078819b9c3e147420983db0c6a06ec0d5819b0b4e15f450193a7119e26e4902920d051e445c00781f3278611dc1a7419b835618d470f841307b60004020834f0626066c384431380021f9c189887c869f06ac0dd841307b6261c13381f703f2085c90684430cd20a541a787d90e130a9443e404183f601049ae40f7807e009c50d81490c760a1c07b46dda2ea1d0c90380eb0cee445c9e2428781e20a1c1ed93a7119e11261a1887d0e4626e21a1c17b0c6a215c3f38fa106b20ee491d876a851b21f4391939306850a1e078828d0966232470f841307b606ec9d381530dba033c224863508260f6c87c828704be1b9437581f50cc6209236ec6dd089321f446982ad240a112236ec63521f2099c12f86e50dd607d44ef86630afd0a362df828c803305ec31a841307b600640fb898704be1b9437584430ed619a43ec8ded10ae21f234ed3c30b0903de013803f07b603da341ccad222d05be0dd80f0804b088413c802503ee03b44c3825f000a068436186ef0d06473c0b788ec851b07ec46485810083487c13386bf061100fe01f8041083e0a32268c7e710f90a36984828c87d318cc1db901c83db112c1f4404183da49bc146803f004e104c1ed863b09a201b470f81cf0b3e183c768819f0d4e0514020827113521a74334828f0e4a1a04126804d10da112c3f4926c89a307b4937828d007e18ec0e78de700e51126268933c83db0a3401f81ed0b4e4c220f6c027089221b431d8a1b007e0a343a388f10a2208f42ed8635039e1ae40cc81ec8d7300c435386b184e2022a0f6c1ed0a77213470989528597411c98d8850847b00e4039823d08f242da11ece1f0c1a147441e85eb0072104c1ed823d010602fc4f584a8847b00e40398e1f107a104c1ed832908f2179c11e82ca88930a3401f80270826286c0a483db0c7621f4319865106ce169c039436790fa18cc1ed84130ca2147403983670a7615fc4fa8199089114ee1ed841310fa18cc32880731c3e20fc23c86b10ebe020c29d46b18a3a15ec70f841307b611240e789fb047a020c0fa8895064111260c08889256211221b3ce1f0c660f6c20986510a3a0d9c4fa860f033e051459d804086cf01cc1ed83670bce183c0dd819f028a05f21b3c3db089615e420183670d43122c3a24651806607dc4cc8293228620aa173c54710fa234c39193930c960b9c3f487ff0d410a36146863b004e00fc05793a302010a3631d828d0a22167c08043138c1a1f843f487d9061221441a782730d410a3601f80271436052431d828d0625159e27c8b84851b12cc20983db0a2204049058567107a21b430687470ad21d7c0da801d04e207d414683c5267621422b4c60d0b4e14742a5884d1412126437286a1270609cc97b87088acf169c43e883f0c66209c133825f03ea0a0c1e285670e7a42da2b3c51d02621cf42bd448796f6349c5ef448196be1ebc5ee4313807e009c2098a1b029218ec1b28e1f0a2a0404000851d062621f430683cd039e06640f6879b08650f3631a87ef0bd50d960fb8743130e1b0c12f43138c66266413382a7a2320c2201fca1b0292009c1ed863b007e0d94243926f062602bc0e7815707460f3401a847f0c960a9c43e4313890e0d9401384131436052431d84810a8e21f43a387232726135c32582e70fc21fa434086eb0625055e391939311a649bc20980af039e0e8c194898f05264d5c0ab81f90835151e31988570fce151c2b1c64b05cd151e0fb939328ba4aea243c365007e0524013863b090e151c24a847f00da02bc2f3822703760e8c292814322aa27fa2a3c487007e18ec1e644b383ee06d2243c03f0902121c31d802706ca02bc01f84810826286c0a483db1f5623dc259886d0e4623e49c9829504e202fc49593d8896702bc70f841307b621f431984b313ea151c0fa8a051cba0d8c11785230f41151e319841307b606d44cc81f703f2099c466866322d615ea259c48f039e05dc06380170d15123e0dd91550745120601f84478c76144a221c3b904e60d5c20dc7e10d010cde2918336847b18d411e43658c76144401f432d8eda07cc25f423d82ee481411e41b58f8e261a063c32d017d00fe01381490c7600fc0da80c685cf0b9c1ab434390fa440c469431383f2261a173c2e5044d0ab60fa841a850f18cc209899904cd07ee8a38546836b16fc05781fa819f1204067419b86b20d5c361895d07720b9c3ec82908213456c2a340cf89065012063c63b050e167c143808d007e052431d8e1f0b0e286c01380c713ea06ec478864712f222f4067805b0212044e1618b7b01aa2f4a067c1bb019e21b44ec40cf8332066c0dd81130c7616fc2c3841307b621f40da84290dca1bac06781f524b9033e6e4898112ee22744ba90fb12821b4c4788633011a277c2c285eb0f5a126c067880d101e0ab499b877f06ca369a156c91509662fc2067c0cf188106d631985630ad20dd420140c7850e023401f8149004e044c31d85bf08ae) (ReplayFast.packedGroup 6 0x169c24c414b818e286c13386e50da6097c0fa81f703f24ddc00c81a9004e104c007803d12a218ec28881331c3e073c0a5874710fa0ab401285810b0e169c3238949131e25dc340889d05d21dcc568827f102220341989001053e413a012c03d12a205740128adb15960bae1cc8adc829718ec70f802707b6104c25b803d12a218cc4368b450c8a25dc44e814b08061eb43ee8131070e1e545728b291019052e1ba8446826304c40a542ada7060cb43f641a99436031c9bb8a08818f06a4063422f8826209a0d4c027259a066e8bc8986818f286c4fc407da016403a020c025202e0a7c845402596362bbc33f8b148033009c1ed863b031a10042bc80c700820e0c0dd8019241a01f4039869b068648144dc887d0e8e0c1c147884b222e1c64340824d009a07b200cc04102f6009c1c18327018e15e4200818d007a0f6c2a6863b069e00640cd93eb0a2a20142df802520a501060638579004e100431a818d07b618ec50d81bb035601049068ef7052a0a3c425911713ce003c0f981a90e32213c9d541a98e4a19ec2e6407d8c76009c2bc80c71436034401e819b0f2a25443238973228a2b6c5688add0e7601f2020c04100da4c22020c4b30081031e2bc8027080218d40c6803d07b618ec0db926f082e06ec0bb9435018e08bc28889510ae620f443682db0e8e06a403982eb02a60c0c15683ad278e4cec81a9041207e40f43fe85d885d7169c11e41a9831a0b6c0d481f511523bfc72e825f0d861f620d4c18d05b620f431a81b702ee49bc2a687a5278e4cec175867722b20c242b481a9206a40bc7da904106e640fa2b9c635037649bc20b822f13f610040db818d07b621f441f90f9078a174c0fa91171152097c13080830f0a01cc2b9849706cd174e200818d107e0f1431a81b702ee49bc9e382eb0556100a117c3db019e174a063c027080218d40db81770376105c9378579031a00f41ed863b078209cc1389205018e14444a884a9045e174e2598364845f07dc01e806d00664c2c9f582930652213c11792890a3a06a481d40c78c6a06dc0bb920504e249bc43e8651018d15e6013803d10e221dc5a2895115d2266c568456b83ee097c2e980330dd220aa2b2c4af0ddd14f630d908e89b70e2472e449397f630e44ad8c3c877709cc7b8430787fe19a2151c92b183508be42787191155086e39b8bd283b320fc15141498a22234c391883d0826105c34d814924de05ec467898303b24be49fe82470436494a0ecc35923923f620a4c4130d36144470f8417029203b44c182191fb2124c8b591c90b0105260dd841713ea02bc3458335052608641008fd903fa4d5c378403d85aa00f201fd1190a7900f626d822f01e206348b781d909c600f401f81490c76144443e88d30c220c1c2d386ca860f0c1c1dd44db845e03c431a818d22de076431d883f0a22159428e860b09b617aa2b2c1d9004e08bc271803f02920c1c323897521f62ea407881bb10da2d6c5d58f9517450d4e1ed844b240a111c42584d704fa100a122c7d9052908be0138413082e076401e803f029218ec28880af045e073c1d182f910fa138c122422f8c76387c0a4802707b618d40dd869b036e1a2c117833525ea499c391841f051e32b45cb8b5b17564e645d1422f883e138c18386471f5625d42b288d7045e07f45cb8b5b26d62e8a183d3d71751076601f81d9004e03c44c18401082e45bc18380a5078600da052c41725f24ff405243078a0a076401f803d029203c401381bb22de105c200818d119e4e9c1ed83530df60c1a1a9c5870b4e191c4b9897521e243ec5d48b5b17460d4c7ca886d17550c1e18383930a7b1bc4257c69326d90e4e22586bf0b010c1e9028295051e07cc8718307072511367ec893309310e961d29090888f4aec35040f9a01203e47fb424590da1cf20ecc1d9007e1e420ecc027082e00fc31d810103b202bc4788721006e091497c869c879b18cc42b41d9804e00fc2828101007a052431d8e1f015e076439e886d1431076650c84130c6a06dc0dd8505020218ec41f886d079a076450b91b1088e169c30b9288888f126434b89b683b3105c390856b0af2505484d8403100620240ec90d0879b346c68f8c6d095e346219ad2f1250e01c2076c1ab01d9029620b8989048d00f62238505014a18ec0a4803f007a03c431a802722de0cd420b8079006e2e741ddc64712e643c41a940a58c76052401f803d01e218d4013916f066a105c46780790dee14147ec8b9d079a0eec10c80a4879b1bdc31d85bf054a1f743f1885f079a1c6c4a943cda08e254a076c0ed07b62324075889123ae481c8a64353972a26bc5d643359266483c9ae40a58776414c0948b98807b00fc03c863b0a2600f202ad26f043100f608080270826105c000803f02920f6c31d86f70a0a1c8434e8245066a21f402a818d0c6a06dc0578b9d282a16fc2b2860d0c6a0f342f58017007a029488984a8866b009c4368505082e1c8401f81490dee1a741228101000218ec70f80af0e7a2e7432c94150ada16fc20191b10a7a4a2202ac44d06a60cd402a435393de0d4c33c8801288233d239ec2d113651c8680480fb1fa91a767f180fb20210d4e67886791945033e0fb917e807f00fc06780f081ef23244f3869c819f00fc0d580270c76387c07b8413143605241ed80cf069e4e9c07792051372))) (q (ReplayFast.packedGroup 6 0xd41ed83ff070606ac020834f00e501060848286806b0f6c1ff838301e21f6c0d5913506b214dc1dc82e5042e4e7c1894025a61200040198019004e0f6c31d8417082600d40fd8365004a487c3a182030d861b7426d8635035616e42c240258826105c012825f061221f40fa88d30e124d5a01ac027082600cc1ed8035228e487c96683f7130e136c0fb85b9008218d407840419192206a01ac027082e00cc00c863b04ce20bc0b7881e80670064013863b006600d41ff838324de010403681cf0ac6089c1d187db0fce05140264041803200cc01a802707060ffc31d854700820b9c026c15710f901061c183ff0dda1f6c4c381f70ac500d60198019004e18ec01a806d00820934924921f0806089c00e8413015e27ec34d829307460edc8aa85af13e5010601980350032009c31d806d044e14940c7801d07b6105c20980af13f61a6c1d1814322aa04b40a28f39008201341db887d097e4dec23c85850b0212541f4404d8b5e150c0fc81f309aa16042bf847f2039010631984210cc601a42c24035803200cc013863b006a105c117874709ae010443e841f009a07d40da404d91a64d5c8ac4041882e12cc8a392cd0b5e261c0fc80af09aa179c2478580806b006401980270c760f6c20b841309664ddc12f8267001e07e437280350e8e0edc43e84d711a61a049c18769008211dc1fb83c504e227ea020c6110186123c23b85810a1e176c7a1403587b60102019c019004e18ec019804d24de014403981cf006a0e8a028c3db07060ffc10b805100c21f6c173828c80c3158c06081f704d24b8c507405187060ffc2a3404da61200cc966804d00660064013803d0c76261c0fc81f700a20edc03084410a26254a030c3db0d9202bc4f64051804e104c31d82270d3610d42d489f322aa0de2026c0270826209c019c019004e0f6c31d803307fe0e0c937804d019e02bc0e787db0fd21f9c4f68613076e21f426b86f500ea0784063404d84be099c0fc81f700c2192c1ac403394360064013863b00660134028812904b61b8c1db80af052504a650d89fd0065014602683db13fa096c97188d310fa20640578a0e809b104c31989e510e2013413086ef015e12ba026c3db03f201063318403015e111a019c0271436104c012825f03ee099c31d801907b602bc01986e3076e21f414a88d304e239544fd4033804e286c133825f03f201840fa803d061221dc41785cf15962b4456e813d15cd0096319826710e20a9a00cc01901e2009c1ed802507060ffc00c863b006601440368e1f039e167c0d48041042e0934147829307720f044ea844306ae1c7c3ed84d080830f6c1c183ff0b3e04a40cd81f903ea0134020874703da1a020d4cf3905ca26a2020c3db10da1f9c02082150cea1c9414a419b84c20a4c3fc86e50fb10146019802707b600941c183ff0c76066c10b824d04720f34028887d03521c7c976823c83534a6c1494051807a00644028051004d066e402863b0a2a00cc013802507060ffc1ed8129019e1f6c3f487e710fa1d1c3ec8953004a1fa43ed81a90ddd033e10a80cf00e504a63f0939a8067009c1ed802507060ffc00c863b0066085c094819b04d21bac3768239079a21f42cf823d851e0a4c1dc8443109a1f641a8877084730eec3a2419b842e0f6c1c183ff001e07e40fb938113aa110c18383c50d020b944d481ce825300940198217004e0f6c31d819b12ba06a43778877025106a6012863b0b3e12ba094c59f0ff100ce01383db004a0e0c1ff80190c76097c13381f903ee00cc9bb86e5008221f42cf80c7818e1f8434087d90915031e9cd82150489010631988570b3e111a019c02707b60ffc01e863b100a01841aa821505ca167c0e7829513521c9443b886d27d6191c4b990f1006617c459f8b47255e2bc2019c1290301009600c80f114360064013803d0c76031c0129249049a095490f9295080619b433a80330a2225440208877116a426c2d3807d968206044cd807c83032bbc58e8e0f164904a603e8239159501f65a78af707322d1a020c72512a500ce01383db0c7601cc0198035039e00c4415402594360064013803d07b618ec094813312a2104c70f81cf00821d1c0d4829f04fe006450d80c7025201043a3802707b618ec288803d12a2104c70f81cf03520a7c43e802500fa1e5411e85db0d72066429d8180853f16bc376854303f207d4997860f05221b5c2c0881313ae00742ea42918fae1b420d4c0410e8e006431d80c7025200f40138a1b0a2225440e78e1f08261214241844b04c206a443e82ad213622d20d4c027007a014e4a8805190ee2d14099864512e643dc5658ae904a22c42020c03d12a218ec28880c70252115c50d8019004e08842a6887110da06a402885a7092e09840fa8ae50e5e2ca402090992162014c84540518352009c4368871007a286c31d851112a2031c0948457044215341b38795201e42b484386bb23fe4a3c02841a9804e21b4438803d143618ec2888951018e04a4242848304c20d9c0fa879515ca1cbc85f90b8829745e46fa82908253031c00c863b039e04a40a5887d129a01ca0a5ca1b004e0f6c43b856b00e504a606380271436104c1ed863310da1944039407d80fa414c0948b14818f031c0a580270c7614448a392cd035109fe2d38b4106062b6c5728ad115ba20d457441a98852) (q (ReplayFast.packedGroup 6 0x17c43198bd3093a049442b87e7080e04a41698b94824b2f6c322897f114625cc5e58125289a062c30a80b705a60e6c5ca8905222e145c0bf81d880b7016c0d48b7a836b517c30d8cae83530b0408e417f84e209cc254411d979a016c08e412986fe07d48ca8217047104766058c0d16fe17c4057c3f9121901f63bc896d0e2a1724431405b8252047403e805b175e2f4c0578bdc80b7047402d807d02fe0acc15f81b9159d047602d807d023a05fa0cdc3dd009905fe09685f10c361d344ba90fb058205265af893517b901f603e805b02fe04740dc814917a230c461282b309f22c4a0c0cae9056a2f1a0bfc07d00b605245e88b67184a30c42fa82f6813b2ebc04e8b5e82df0acc5e341498be201f40a48bd302af266c61e414980fa016c2f8861b0e9a25cc87882c102674cac5ef413185662eea03ec07d00b604b61608bd280fb01f4094c05b01ef0b045e8407d8be2186c3a68973228a03dc4bf88a300fa21a402d812585822d7c5e58b2717b503de31a885724de1cc407b407d837201f208ec1b9004d016e02d8c0d179a302c2f890eb12e645140dc87cb15ad016e606861b18162d9402d8c1707ae517a063c839030e127430d85f1068a1d344b98975120a235c87d87af249624b4497809b024a05043ba88990a35016e60585f1181a2f3402d8c1907f608c202dcbcd181a2d940638c0b093a186c2f8863b10d21d344b9897512f2451446b8997013a2ed41f2873b08c6136406884390cb205dc053811d24de016a08ecbcd181a1cec1f28869182a10240c6851d0c1a04742b6834b04761e6c098411d8a3a06340ec86351daa15ec9b185a70952302413886d9052a1c2c3ae405ba1f22fd45e68c0d018e30542f8861b0e9a25e44ba88d7013a2ed439d8973228a118c068865902ee029c49e84090c6a38cc60782d90252016c5f18ed5023a111c88c8f030265016e87c8bf501a219640bb80a7179a303439d8c15081218d408f805b02523b542239119025a3024037813397360e5436d836a825b1b6423841298fba484c2b6900a818f00640638ad6821312247e440f781a214f2076c63f0e761fca072c0e911b1033e58e8739169d031e15a8bb481832f6c1b48bca815f186c3bc40a5894e505a03ec0190e56006403ac2d7059e0b0c69240318dbe00c2039c81d076101a640e88330afd01862d3927680ab05ec3f382a480a72c9457b80e3169d013687d8060807f1b042bd403da40a224201bce2521a500d61398304804b24cc3dc83410b0100660128019007a009c31d8417006a00fc01b887d009a014c3c885a700aa107c2884055889a109432f40538c7621f402684170dee01e49f58247213a45e429f88d2807f00d40128019007a18ec01f887d009a1e440138417007a3f6402986f6809b01548f2832f286a013201fc035004e104c20b8025003200f4319886d00d200fc31986f722321094378406987b62bec5838b0516120b44875813d12ea2bb487d81bb266e2bac57e8061a1ba1d4202acafb16062c2c028c5f1120100fe01f8fd8806b18ec70f80270826009400c803d00a200d401b887d107a01cc02a80ed1306029201bc633118a2cac42b403580a200d401e80250f2a009c20b80190c7600dc030887d00e6052419a92670e4626144a884970749018600c803700a200940138413082e18cc01fd26725e200fc4c2403780a200d431d8e1f004e104c20b8025003200f40728fd900c221f40398149006e254446980690d2a03b4378848d072501a631d802500320144030803d004e105c01a887d00e63f64246806880e718ec0e7832f12a201f2034c035003200940288027082e00f43ca82250c76018443e84130d36052401b8951008a089a030c0270826105c01e863310da3f6488c86f10d320d8c34a8ae5165205fa028c03d00322b3201ac03d004a1e5431d8027082e006437b80790b7e4274566403388961b841484025804a16a428e8019004e0f6c31d8e1f006624cc10c87db25f64d942bd81cf0bba00d2019c033004e105c01e801910e221dc028802507b6014c9789267083e1fe44c240538c76107c2888951006d014657d8b0b05a247944cd40338c76387c0138417004a16a443b8871003200f41ed80790882144c0008033006e248c10c916f141600d66f389d480670b4401a4025803218ec01281cf006616bc028893327820862028c0330c7600940e78635004e105c01e801910ee2b341ed805125e2499c4c287f910321ea2028c5af007a00640138871159a1d1c31d8fd900a200dc288847d09ae4ee43734051807a006456684f3057a2c72019c027082e00f400c8acd0c7601e484484410a2600dc019882f04ad00ce97c909c804b009c20b803d003221c443b8acd07b606ec078803300a6184c1d180c3004a16bc02880611266086497d81790a6a192a030d2cb1fb1014640c86e70f52490c3c3402591e6060409990890882191c012897321ee43c44d58e43169d013657d899b1615010639c852c806b2c0457d8b0b0a02266a019c7ff00a50096577899b15ed0066013863b003200cc012804d01e20f6c1c18035008201b49d38448809b00940198019004e18ec02680f10082387c036841307b618d477b93a701de26e403f83b7051e445c1a980f703e5010607884170081013601385af02de287a012c0330032009c31d802501e2) (ReplayFast.packedGroup 6 0x26d44df809b140243dc87888a1263a2c4495780072495046e4398c59185e072c57381c3171e046c61d420d841a314460b8335068230bc5ee8399187508361b1820d065b0b045ec420d86c6083407b412382460052106c32d06c60d2c1ac820d04690dae1b78bc882531df41b78128846b0b041b5420d8696083416682c1175d083643781c707de17f41e58e6b137e270416082d31142228c5af8bdb172a0654207820d026e0d7c11a8bc886b30d8c1a585fd079639ac160835906d707045bd43599382228c16089bf11420f2c16682d311f60d7c5e58baf06b22e543578b5f09022f240ca808d03ea04dc341436785ae2b3a1b2c2d715a10d8e609836316ca302c2fe8935137a250c3878c0d09d2489a1b1c1c7069f2b5c1618bcc865b0cb41a78c5318320b5c0e38ae8869f0cb41a78c51038e0d8c0de8b8e86c72b9c4958c3a869f0cb40c98363069e304c4b48ad7125630321a7c34f06c70cb41b181c718250d8e19682c106b3071c5ec432d865a0d4e60c833385822f7a196c33306590d060e08b8e86670d041a7833318150d3e1a783cb05ae39ac4da90f126562b721a0c3411826302c5b28935136a0d4c1aac1c116fd0d4e878933317990d0607b83cb0e1e39ac4da89bf058243c4450932b06822d7c2fe9073032a026c87b80f516f6280498e800716210d460ae85e8869f0b5c56d434b85ae0d0e1608ad0868307045ec433585ae2b9a199cad726a62d92198cc5923463012197c2c116f50cb660b831b85822f7218ac0f718150c4e2f993ba861310f421f866685970b7c0ff83dd05950c163ea8ed5098e1b2416f818d080e512a181c3f50f6a189217bc38109610ba636f819e85cf071402442a587ba0634202838105be4a64990831d1e721e5c0d686b5054905ce47489cd02e5091e41f87d5048e131c5958ed480eb01d439542dba79e3b4216cc3e505b105fe28b85eb02fe0a54385922685b30b7c79c82c4817b0f747424031802e02f401842d1804e19aa11fc2df029a3b4495b837f047d02be27380ae858b0b7c203837f05890b2e87d88d71e4907fe0fa883f07ba3a14138840705be063479c81ff03fa1b1436a89591da90b1671d86ab0fca085c8ca42ad880e20fc1ee82df03160f14138837d233e4fc2153c0b706fe07d488b8cad04e21b7a14ec2df080a063416d827107ba3ce414e42a5883a398214fc79313210a761c087930f2e4c8435a86d521e90a3e41d849d0e6e44948c784d90aae0e7c45f428d8c32186c6ec428786fa066a142c2cd177109ee4958c24802744744da90f7263a004c5884233859a2de2117c1c516b106d614b802280fb18742448854804f01f45e88027003201f456d82b51771009e03e8bd1036a01f4013822f037e17042e28c2509e61cec1058cc510da0b12117c07d004e055c0df8b8282af0fe41de8156836b01f40138bd1036a17d41178b37170606ec5b3422f838a321a0dac3fb184a1cfc1de89a482af26740718c24818f1cfc27689a48133112c218407d877a055c0da8233018e02645ee85f100f9031e11981b5018e055c013822f164508ce0da80c700322eba0dac02702ae031c0da82b5036a00645e285f10cf208cc0dd8b7884af2f0c2ca8bbc84674d4c5ae41b5836a2b9c117c2330ef2187c56581bb159106d600c8ace818f009c0e280c7045e055c01381bf196631741eb81b4818f009c0e28027018e21c41178157037e17c412b89e90c89095e2f8897521f6266c13d40c7804e07141178157004e06fc2a6825716b22e3c0638b8484af3344631870f11ba1f3a117c02702ae0a140d0802704ae21c411742578be2187c322897321ee26ac0ab8027038a095c1ec85f10c3e19144ba90fb187625b41438bba84af055c2f88256850f105c0268b6884af187c12b8644850b2f740e285f10c3e19144ba90fb126a2d7a12bc97321ee26ac0d0897521f630ec12b892d17d109ee633893519a5097e2ce857a84ab07d405390a10b5a2812100cbcf0b322f6a0c0c0a70fb20a541498273240a0804340406780ce15ea0abc3bd04be0954117802704aa00642f881bb030218740ab86448303060413d415792ea235c4b990f10be202740ab8fc9030109fe61e8bdf13562e4213dcd7518fe1c4c696425f84aa097c117c5f104f609fc0ab89730c3608ba13fd0f121ee09ec0ab89ab1f922e4213dcb7b04d32f4c7078bde84bf06fc013425798722e344d58bda84ab21b401340538ec2014a126c0430595091e1f187d0831f063c8ed42459196225a11fc3e1102908f61c6878884731a7c3474231801e166a117c5f10e9900960128218844b1d6450a41ad862a06b210ac589050905c630d817083f7102c3fa41f987720c6a0fbc3ff112107b600c84aa835311e4984419d87ae08fa094c3c90339049e1f78332823b0fac13d405b8be60f2c1084027877a04740d4802700b6187c5e885f10c8a04964b980dfa1e204cc5e94027823a016c01380df0c3e2784322897521f62f444168bdc81bf009c02d811d0a9a049446880df185d0496013811d00b617c49ea80e30a9a30ec06fc3ef0c3e19144b990f7034a25fc451897521f64f5406f818910720f2c42488fb053a24843b182ef024d009e01381a917a1009e0d4811d00b60fbc30f8189059a2ebc01388690be219144bf88a317b650b40928bc8800f048c003412587ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2661a582c1013204740748193031a009c0a78bd717a232a44b9897512ee25fc87888d7113a228c140809d21ce2c9c5ef83dd026e2f2c20482df059607fc79c8bdd243a0c8c162835f0ee64c8c5ca40e983722d7c2fa83c901d20494221814f03ae25d44bf88d71146065c8738b27011a04dc0bd810d0e462f2c0ff8292821b18441f08637107e06345e582fd238a043478b81750a5105ee1f08409031a1e7c98a88d30e2e2f2c16f91c525320c8c13b837f002e08e20a7c58f17ad0496074844117ad03a620581fd02f6110c05f844717aa16545e98bcb0c360fac1b4409985820d2c04c8bdb01d204760dc8b5e81d3009c1e48bd117ae18640748bdf28be21a45ee40e997ae18641e485f507e213ec025945f11de2ebc5ee829d070503965d28bca81330d2c0dc82c116be0b041a58099024a2f6c07280df10d2075c4bf88a317a603a41828bdd02e22eba074d0f90239039631b879901ca12f426387d507020f8c1ae86c9078202d43a2814f0e0e03a436a40e5a1f221a407281d712fe228c5e9811d97962f7408e8171172a11c45d741d78bea190c654861b1add04962fa8125026743ac5e940e597ae107c2c68bce81bf2f542c48bd681330b041a580df17b605ec41f8635079217d40c688690fa61a1422f809901ca43ec5e9861b0c8625fc4518bcb17ba4d9c0b8831306be2ebc385941881cb17d44ba815117a5026634287d310d2161c2c981d70a12026421292bb0f0a02ec225889b0b024bdc07240df81be17d44aa8d7f04da35ca06fc0df024a099206fc0df21ce04dc3a3840b0c76161c5e9847d0b2604cc30883f70e3a1c5c5ed92430f26135434086e7106e00cc1c6821888fb10c420f82008267186c0998bdd114a2f5206fc0df11a909962fa82650c86186c6ba40ed89e617c407644478c6e20fc0c6847c88871fdc205895686d317d41e4840b04220da434641fd8fee110a05fc8d301761c8c85081fd0f3a21a431b840902f6198c1ca80bf1da907f605d82f8817f02ec39183e11cca07f40f1844704e21b1c05f447da62a14742eb4471871a4a7408b838d020511b61668bc281d303a483b40998d0a1f4c28485af03ae118c32c80b508461ab4252907704ea133c04c874488c7108c074445fa30a107c2d4859d25ed113630c852e86bb05d48c0417b88120f3447a87e702f60d741bf8b2a889318dc41f818d001b00348c240bf817e1ab42c2852501d1110e20589388883163c654897321e20a045ef443f887611b221cc795041e464a0a1c7b113b500c601883e101860e8c7368143240a1ada150d0a105f102ae018818d0f3e4c541508ed126860c040558740886b0b345d74433859a2f1a218c799259d10a61fc9152884b4aec336913086731c2c19c40db81b6013c04b40a3938e43c40514405a33210ac48e432d9daa206444343299fc64f9422f8fda862b010c219406b80d6008a170c12b23f106de09a80e9036d02ce0598ed885b3063420282d9110909ce1c4827305c20c52139c389065207d471d90d90f1a1e741398681022e491c94e4315814e0ca2001c3e50f3e4c5418e870b000607ca08ac11510ee0c5208ac32d022a30dc5ec8fc9139a23a40df89ab17150cb69688115865a0454629441d852e02d20ecc51d03b110060378509023d04564368c12821b3c5c30886591dca043408a8717099d0fdea08888485bb13bc16e42fd85560bf2171c78d05c500ae1dc802a87d30d7c40743e3880e4e921e0c407232a2cac433433f8c460cfa0eec8e11cf1076e0ed81dd12350eee3be83d10bf50ede5ac816916c50ec61eb83d516b90eb61e883d716c10c3628c830c874b1ce445d439f8ef61464983439b85820e4e15b8bb4870f188424e84e50ff50e0e5e587bb17ad0dae5ed87b117ad03060608c1886cf08d460c421387ae084a1accb5f06672cdc5b4410383ea445c502810319590cae87b89ab181905ce7ca8014813739e439c8172800f001c5ec800701360b0c571409b865606fc04d432b800e0c561968c128137001c04d8c2a806b1b144334007800e21e401a41318e72086a01ac03502620a165da82b7179904c614282cd175e0afc5678131073207045bc424d859a0d9a01ac363000e21d418a800706b200d460c8bcd046a2dfc0e08ad70bda303211acbcd01832cdc6064035806a071c175403585d600d4199806f046a09341af82c106d6030419582df253a09cc71d82170d550cae1af836b01820b7c86c424d8c560b045af8bd30792274a0a5c657212500e648f8ad6806b0bac01a866d007202cc21940398cda070432b83e5029610cc13880390d1100d632a83e50c0e09340a5832b006a22da126c3e522f20934149884d0fb2147c9f0437985822f3a1bacb6506e7303c09f8be286e32f541608c0e83f731dc0fd87ab06e230521b5cbcd06d62f6a1b1c20d172a0b4c5e640c181822f321acc86b000d0bae175834186ca2f32175c2c104f70b0c56b420d8582046e15e8b9a800f001c08d886115c5046e08d81c50419046e0038b6f000e08346288c2b26a62b8c0df809b97162f641cc8c36800f08340e580070136070c5c1409b95b621cc13d8c30800f046c0e5809b0236072c0e482eb000e2d7c19acefb1591001e9a9800685d70bac4398b7485d74d4c1758ad08137102c0e1896926a62b2a003c62b0e1e0f5c49a9073224e) (ReplayFast.packedGroup 6 0x8462a405f804a00ac0188109058a21c443b8b8f038a0e2c5c889af138e43ec02f83d916f201345ac42c585862b2a084c025005600c4162810905a208bc0e28149170a2de45c790eb12ea27740fa82f5857a2dda16cc38902050b4608482cb970a05c45c74109856e042214ec5f500810426013886d038a042420f898b053a316c4e18caa821307149ec81090bea01046558273057a3292084c9e918be319c63084f30bde0422162c019056e2de2156c5f1015e30d2153c3d70c3e4d1c9a28643227e016a152cc3b166e3162134c5f30bde09a459b8dde8543038c0698b4c849f17cc2fa8b72848f17d42f78c97166e323a0f7cb371b7505262f985f518c9009601282470055037e2f984f0804b00ac160802480672d645bc8967171d009601380310056037c5bf824f0e8e009431d82a502920742012c025054217d46408b37190500961f087930b761c7492187170d02135494f81ef0b0e509c3738033106e0e34012424f90d20a9431987d305e6107c28e85a9086215ec8aa9169049d0a9690a82a183ca303214fc71107aa0e9206cc5050cf1025e2fa83f90c3e4d149a38643009e03644ba90fb12ce025a072c9ab09e64d4206fc0310056039406f91dc853b13cc2808cbc81bf048c1cd80df048f0b0460840df81be0b0412342698be617bc6e84247816e3b441fc92151c664d1c0718c0c81bf0f7c013864d016e037a0f7c20f0c3e0cac4b981ef0c8e13cc6d8412385822dfa06fc7230541016e0278123032900ae5e4805b005600c443b8bdd0be62dec4388268818b2ebc0b88bd280b700c431d81d100622dec015805b018a2f7c123802717ae037c8d18d291795091e018802b018a2f7c5e6863b02922f540e9c5ef02e709b45e940c596f6187c5e683ef10d22f7421a85f307961504a2f81a717a203447ce89f10745016e5bd861f179a016c4348bdf018a009c5e88bd70be237fc8d18b570a1a25d45e58559129e0a7c69481370a662f52062cb7b00b62f343c5843480b7187c5e683ef17ba10d42f983cb018a016c16b945f12ea0d7c5688bd106c643ec05c81f5095a445a0a4c68703a50266244942e805700c404c8b7b005605245ef81c502cb2d7c2fa815f9c1e2f4a0a4c03101322dec30f802b038a05245e88dff12ea43ec12341498292080420f89a282932d7c2fa803116f6187c5ed809907b2190c4ba814917960b7c1be8d2110da2f720a4c5f500622dec30f864312ea43ec46b8a0107ea4d149a3815f02ca21b40b98bdc805700ac1688b7b17b62b445e8861911e237fc2f882f512e625d45ef90f721f639e45e5886d17ba0a940a4870f0bfe0ab2015d1c300562f6c153801903da39b41d1814f0c320a7409b864312ea253c5ee830d17a90a9e5bd861f054b2b445d7867317b90a762f985ef1af100ae5ed863b039e00ac11ed315099a3b42015c18b16f6187c41e89a317aa07bc4b990f110da121c5ef87b317960df401581f6813300c40728099047a009c5e68bd717ba20845e8423d8c7602640878bcd047a2dec5ed8bdd17aa187c1e5831e847b39b40e840998c7608f40138bcd17ae2dec5e880990be22d5c0b4843505a62f2c5ca82a703a108f608780bb0e4642841b1410f886a2f32072c0310d6502662a6814f17b500c604c803101ca06fc5e640e580622f2411e8031053a043c1ec887717ba2b445ef85f30c3a14140dd8b5f1cce19145d7897312ea07b487882f701c90a7611e803110e2043e0878ad117be2f6c30e850503762d7c2fa93550c8a2ebc4b981ed21e204c44b5410f95a22f6c282810f004e2f445eb814f0be2186431f897521f606ec123c86d0291043e5ed8ad10a0a18ec43681bb17ba2d7c1a28e6717aa2ebc00c81ed029e186482187cf287625d4385877311ae1204087924a847b00c404c8bcc841b19dc7dc4031841a06fc018809917c5083601882c315a5043e09b808d0b7902fe4ba82148063043c04c80bf0061046e15b8b5c817f06fc1068c1503722d942fa863b181a186c11e83dd017e3044130811b1816139c320897312ee451444e873b0f92221c1c382bd01a230245cd865900de0b640fa85f717ea461c36987b507d1046e0df820d047a18ec05d88870e46428408d40bf8c7602fc013423d837e0e6a106c1bf0c760adc5da823d041902fe05f8886847b0c1411e40ab8c32423464a864312ea253c0558d2118aa445462140ab96e244545b54031821e00c40558019037621c41ec81ed0c3221b420b82c3286a464c321897515ce013456440d789ea035c26e40ab85860adc56740318132091c31d81d500ea221c055803115ae303460a8c0b100e303a130c58f1829091e087829d0c76075403a8247047b43e40fa838d10d20984196878504790a7604c811a84f72cc46da86731a69050e2c78142821f0264087827b037e06e45b2427b821e026413d81bb05862b2211cc05f159d05ee2c48b6a821f05ec04c8239021e06fc60c8fc9139a25144e5889f138e1cfc30d85f50c7613cc31f82a5004e302c608849d05390a964638392853b4d7c2a784d8821f05ec0df810e8503300c7ca8bfc84cb0a945d28bf4847305ec04c81ff837e30320fec1bf183105ee0bd85f505862ba41fd81d78e7e0f0c4d2417b8bea30f4092c3c3133504762c48c44821b1634074c41f184502661608099179102763a286c70af5)) (q (ReplayFast.packedGroup 6 0x2ac4b98215045e032406f823f028d037e19a8b7481932b7c77d8c44815743dc18c8f9b15d1020608982508067049401e80250c3200ac018886d01020324019824f01be02ac084d42b1bfe30b2055c0ab07f20df416f83d90c3225cc4ba90f7034a26ac0ae9181187634845b3945f07620af412a8b5a81bf00c4012803d024a21b401580c9049e020401980ab01be454412340df8056009401e8125006221b404080c9006602ac29583f9135630e45b48c3b1446095a055c3f906fa0b7c1ec854d211a32549a2815d0a72265495581370156483c3b98e3b041d03260e2808186fa0b7c1ec8619028e25cc4ba90f7010203241fc81491f360694749827913a22b9c564816702b503265c78d2116b102060a3837d05be0f640c58109238a3b440a681f92662020490e81f50192037c0a4c97312ea43dc87d8f9b04722b9a084c37d05be0f6430c854d211a04244b9897521ee253c0a483f91f3606945728ae711e62b7c0ae830d132a04dc9554149971a2b2c5c780df170e2e0c4789436824b00c40158025007a0524092404d809a2e1a092c125038a08f402f85f504b2163c60191a318ad09661fc86190c864d144b9816921e2452c603423d971a2e445ac858f0539049630c81e101ca43dc4b98215009a08bc02f8dff00a608f409282450be650ac10f8ae4845f18642a685f519521914282919283c32e345658b910a0a163ca19914a8293078401e8025005600c4436828111a208bc1fc81490a5607141398169268a09642c790e4829307140a4422f8c322e3c5c1945f07ae08ba140c03d004a00ac01881c500660fe40a4852b04e639e40b490f712e6049412385c30be618f41818c5484e728346018c0516c6095e2c785f3054d05262a6908d021232549a28975076e05a487d8281180900ce0e28b8d02922e3c5ac942b12ea235c87d87af0066023416c82f4848b205c57341e18062009401e886d00560784122897321ee0394162424591a20494a15824483c300f4012802b006218ec43681e1039d091e30c854d0a62190a0f0c0df01ca43dc4b981478786049630c90430c8a17cc62a4109842a18642a6908d0c8617cc62140e59cf2097456a40df8c322e345658b8f0a0a163c2f986730c8e2de44ba8e6d0746253c1cf8b86819f1c0c393409d86fa0b7c30583d9107a4c543cf81e11eae1c5c2a29321063a051c1d4809d245e14e204ec21700464e0425286390de500f601e8025005600c431d809d03a102ce5bf8e7917e9027631d82db02460b042a6863b17fe0394606409b859a2ef202fcb7501362d8a029cbf9234630c2026cbfd2346311201ec39b005500960158031004a00f402981ed1712187c059804d189613ec38787cf00bd01360598b8907b230a417380df03ca033c648809d071637644d7804d138d027617380df013a010462640cf85ce037c0f281ed01ea21c4067809d1bae2acc04b404d809a375a067c2e7192102ce5c480b3073230d2059c1ed038a30a4436898b0166091c07280411bb1017e0e28b6c80a700c40158025007a2e2402985f5056e017a04ec63b0a62223a02fc1e51a75014e33581c5056e31ca01ec02500be014c0158027038a027401e85f3019e161c09e812502121474305825716d1042630f810907b223dc1c58272821304245b44273991e374c02689c72665049609e85870be6009c092851d0c16046c12bc2690426271a092c61f023630cc084c8a504d1033e2f983f90c3e4d1c32180e305a100f601381c5024a00f415280b390ee262c084403d804e071409280cf01c60c4c01380bb115a07141fc861f107a21dc469898b0e46078c13982f9244a091c05983b30c864d144b9815d21e24cd401e8492824b095c0718305054a161c0138877024a04245b489c70a3a1e7c2fa88d720e204dc0ca83d317750c1612b80e306090c4e6ed829d19250c1618285f5056e31c2182c041056e34fa168c97321e209a64d78c3c84af009c1fc861f034e23a44e680cf054a049601388770212107c4d78fb0821323dc59b88f8819f187c1fc81a711d2273487b8973268e191c2fa8247135e107c2808c84813b009c0e280f510e218cc09280bb115a033c08480e304ae161c04e88f684af2da451180968213033c2f9863310e2009c1fc93470b0e042404ec51d0c161bf404e410987f217cc9a381e511ed033e013863310da0fe4067851d0c161bf404e85870212095a04ec51d0c6610ac13e809d0805095e30f81a721ee25cc9a386470bea13cc64940cf90da21c40674125804e21b443883f9041e1474305825704d204942f9861f034e4d1c471858704262d72134c257004e21c4436820f0c16147430f826901c6007e00f8299883e306a134c5f307f2187c0d3934711c6161c109811a84af21b412b85f5056e31d212bc86d056e079469e420f87f2325415b8257268e04960718bba819f32541fc80cf0213038c61d40cfa68e267427988f680a70094015803100a618ec0e7810912224a7c13480cf024a2ba2067c3c30cf1014e31d81cf041e21dc084861f00a617142f780cf0e7613cc10540cf96923bec6e9405380a610e447b829911f1014e1fc93d1268e038c02980cf114d0426013863b039e387c319883f0212461425d8ed0821321b443881090be60364150c13d15b9042600c83f90c3e0a840d390f712e6042415b8d408213) (q (ReplayFast.packedGroup 6 0xf3c654814312ea303c46b89070f8a4ba409b8bcd011a012c4368c15057a2e6c1cd87230526234c05181e70ee64c445fa40a3881218dc391939303c648141dc81750a4206da04cc2570bea32a44ba88d7120e1f1404683c700960b045ed836f03120b341ce8baf0e460a4c17d88d2808306e40df89390082305c62c824f04da30ea020c04b008230645ba80990b1a03a408e4099809632a44ba88d726d631149b984328083012c2a680410b1a02649fc841f1811026612b85f5058205ca020c09916ca17d40208bcc81330fc412b85f51952471c4b9821b21e226ba02fc1871072028a027c36716fd012e0278bd1009e017c09f81570095013e001805f009e012c30f809917e2517c0e283ac8133017c025861f04b202bc27f8c3a812330e40f58c3a80a3012c028805f0c3e009c00180e117d50146001809117ce2fcc028802a8123017c025861f0122013c025805f0c3e09bc04c81c5048d0266025805f027e03d40288a1d185e1ce4999829f20ea271c0b3815b041d017e027886d009e026443b805e8133009c076405f8132013c02580f7038a017a04cc04b0be2026406480af05a102662f88bdf01322f6a07bcc31021230b2027c04f179a013c605804b015e3032027c04f058200aa027c04f0096187c139404f8096009c0278bd7055a0852027c04b0006013c0158be7015e2fa2027c0f7078e012c1f7804f0be2081c43492a8809f012c0a6804b03b6013a0a6cc3117be02bc61e404f84aa03dc02885f104a2012c30f80f5005628041e38e0f09f637fc166899d134a23bc4b9897512f21d3c39987350ea643dc0a68649009e0782025c0270006012c0bf8b8317122df430c84ff171e06044368b90830305fc5c18027171218646ff897512e6451487884fb0be20a3c5c2417f837e012a048c0911861038601380e10429012e0258b7b0246012e0dc804a81db0944626404b8c76012c0e840e189fe312a048c4ff18b1012e1058091050a0244013804b09d62f5a025c257012218641cd8bd100962eba048c05f048a05fc605823916ca13ec30c8187079e19144ba88d7032e065401680910272000c30c84ff182e21a460a84fb0c8a25cc4859145179a284c07a8c0d01da1cec24e80d101c20e1c26c82bd0cb20cfc32e8c091736057447e806f03020fcc3d1910883032e6c606843d10d209841f286190c6e2fd47df82fd02ea06043f282171fa637dc91c417f878e017c013844d042219144ba88d704ae061c0cb936b011a05fc139427f85822f5a139c2c104df2f4412cc4ff17b905fe013844d042219144bf88a312ea25044b9886905822f441f28027089a18dc41f818d17b62f4c5ea942d093a18341d0817f1209095e1608b5e848b0d4c1228255981601445e64251804e2f5c0288214848f2d9c5af805116e9091602f821105822f7c0989406847f2f5c5ee81eb17b501f65ef8bd317b60dac03e40ed981a0984076423d85823062105c00300622df20f7c1ef1b6507a61e789751d2a25fa0c4c3cf0bea081a02dc05b124d037606e80e1067d0586a16910b266d039e0f2873b0b8a082a027c83b009e06242ac81610f6e22fc24f80e7117209bc3328623112607a4177869081fb180407e40d78c36035a11cc027182108be31082dc841718a41054215804e30a2108c3bd000d076e1f781da827f2344003409989f60262009cb550025026630f858f0131016609f8058841f0ff49a385551c7d078630e81e0840f18642c7858283f3134c10a41e187e208420edc3fd07f2359a06fcdb701be34da0a4c4fd029105ee0ce8974818f0fec06340af8be202ba0a6d0f721e224dc98e40e5961e039459a4149858e191203ec58f00f9051e82a90c10aa642ca0a1d36b11ae25d42ca85c7040d049691689b480fb13cc39b807c80b3162402c4113936a26fc87b88a10225016e46b805a8227069402dd0f7107206240d381db00b504261fe814281fb0f5c46b90fb22ce0652072c1711661037e0b88db08193186408440ab81562e4c1698bb481570b341648b9a812f08cc5bf405f8bea17c45b340538c3a0a32026c45d216900f62e89254804b13342004015a0a6156c856400385da000a008c2b71789000e018802b004a00f400188710716186405580f510ee01341ff82df038a093c029852b01920fe400a82a50c32190c1ec81e51bfe017c00882f716d1017e0868c3080a7093c2a6805300be0f6404b801100820bdc0bd4097947a2dd408e809680bf31649fb804080a718645c78b9116b22e1c452914a809b18640e2824f009a0324198825900be16341eb80df083e517c02940df9846468c5fb40c9849e2e44028899b1706140420f8b80809b013410a858912e60964878914b172102ae438838b0c3221dc06f80e507fe0b7c05588d512e6085406485b51a5204dc1278645048a492c06c8ac881cb037c30c80e5066243dc2f989730786191206fcacb171e0aa45c8403385962de2001c03d004a00ac01881250066000a00ac97312ea43dc18c88d7034a3a4c51e8b7518b2059c0b08014800718ec001887c813b163c04b400386fa0b7c1ec854d0c76037c3cf93150a8a0c7434f83a90006027439480fd0cf61faa001c37d05be0ffc00140df8a9a0ffc1be80df038a044c846814712e608546548b6a828f0df416f83ff21ee0c6413f4113838a08f206fc2df03c2) (ReplayFast.packedGroup 6 0x2ba2013c009001a2dd462c8003006231140a18c5710ee08f2008c00d00060044018402180424daa008c011001201440138b7518622ba40298148802300242fa85f1191900360018009001a0afc0dc8ae8801b064c0d08009226d000e0018b7b001a000c00883fb00562d642fa8b850e7e13cc4d2402b838a048a006c0330007000c006802b0be6057a015c00d000600445ee81650056187c02581c5179a0f1c02c8bd504360b3483c8baf06de4dcc5ed4059838a074c5e6400d801a000e008805900ba000c59b85f5009603744cd400380062cdc4d78be9186647b49b5405d80b217d400481e51879016602e80590665017602c800916e9016600882c1038a0024060401980562f443f88b5e8023006400880590ace2dea02cc011006700245c84019959600460088033125600645e94033801a0066008801904ba23a44e684f9001209a200cc01104ba239c44f80d30c3e036428285c526fa002461e401195a2004430f83f91c8627344748081034d00460048ae8801b2f7c004c00900560b04004801100062f8a004c05900320034019804b005a017400493990192182c2f982c117a62f5c0bd90ea80130164004825680bb024402c4033801200ca02cc009002218ec0ea800900222d9400c8637001a012c0168c110fa61a144348c172732303c2d4841f0a3a097a00fc7bd02d6199a00cc01f001301740dc805d0096006400680590132002413f4099813200642f980c91c6226fc4a282c10265016604c884500b2006404d82c10189026e00c832f00ba012c309821d028a379c30c85f30032150474780d1044d016602c80998032024600688690635017600c82d70686006202cc1f90192006600c81b900b100263e98633031620fc28e91850b5215ec25184a500121a9c36383a70c990166008805d16fe303409e8bcc8033062c006883f012218dc02c87d30d0a009c00c918505e616a425292f7084e167200cc00d10d2016400c801101ca485406f805d1c6226fc3e08c0c80bb0034434809a80b3004400688690bf2186402c827b01ca13d404d945317690166008800d012221a42fc861900ba016431d80c30132141404d85f307a2191467089730e1645149d8849b094610ac3548ed50e62303406b8bcc8137004460b40998c3218ec59a8b17166217cc1e8873b09e643ac67089730e1645149d8849b09b210ec04e4059802217e4006886900220164008809903f20b0c6b0409980220b0c6b2405d981613fc60b4059966a07e4599400d801a004402ad2a91829008646b80be801b0164010805d0136003402581b9013201544948945089203845b6844d138901560dc80990d5e50b41f68bd700aa2f2a006c05d0136012c0108059037218dc0c68011107e02640068c10813b107c597409b813a09340f683c301350276008834e80bb008402c82ed0022017402581b9013a028c1668b5d02862ef2051c0bb0e46234c33793570e8a3b543b287a70d460a4a04ecc0f02862d9204dd04312fe228ca1683ed06c9017600882ea8043004431d81d1013a024407382330096008402e84f301b9017602c804b00420174494894506de187c1e3812702ba02e432382c10b0e012c0a782010c6649dc28487e30fba028c20240218c3e017449489450042026a073c09d065e0164048804b11a61dcc39183e70172193409b809d06de0f1c02e8927120e0bfc0f3829281c313cc02580dd8a020a6204ec01116fe30345e684f301cd024600886b280b318ec008888680af11b460a40338022330a00fd1dd002321b400f81bf0022006400f803310e200c4161823e8067007c018801110e2006406e8418803f004400f81c5003200cc0158871047d00ce008801f038a006420c8619000600cc2f98057043e14145be897d10e22e3202bc1c505422b2a019c011003e071400c8419171e2b9c7cd850521ee25cc821887118a9007e127801f006621c40158bdb266e26fc33e8bd2806718ec8fd801f00060044438824f006607b402580bb00ae2df409e8be880af015c5c6813d1871015e99b89b5137e43dc4a290eb170a43ac025861f07f206943228643034e057427185010b0e034408f88f700ae18cc85b84791835015e20f8c1c806700cc5b08b7d140e02745f74033849e024200fc24f17ba2e3c0f28c3a802300440dd8011003e00cc5af8baf1cce06fc5684033802206fc01982c3159d00ce00f817100b2399c56e401f80222f1416781bf15cd00464388033018a0fe400885f300ae007c02c81c5078602044ce4057800603b200fc033018a004407485f30c3e03849cc802700ae007c61940ed83ca2fa2074c13d1775015e02b89aa818b03145ee40e1847e13ac048c09103ca2e340f58b8e81bb2b9c0f58ae4815f133483b40a38e3a1c5c13e405982362d7a020c5cb09b100b601881b9015e0104051802d00b206fc607402d814602bc0ff80410be6012c07a84f321d625d44bc88d7127a1ebc925802d0272107c0df8a13179a302439d858d08760af407080dd08dd03862c6822f128e0542051c0a3015f010430c80af00b216244608b68815f010405780c985822f52057c3d10be61864025812d09e60b048758ce112f224f43ab841f179e163421f40a3837e2d9203ec54d00f901060dc804101320c6c0df8c16813321a4025854d013214c4846409990da02645b28c150bea)))) (q (q (ReplayFast.packedGroup 6 0x1844029845512961f9c3f083490fb61a0402b8707029a220202bc0a5027a03ca028d1470d9e01440bc845480a3011470e8029228e015c04383470cc24cbc005800f22b611cc23a893304961b3c986802300fe02142db80c113ee07dc18b88370032014419284550ae215dc2eb40518c0a016c02882b30145030603f83a303e60f6c192860500a6118c0e84087808a1a94007812b0e9202142db81ad02b20822005c00b000d018e14585b680af0d348a3400b801e011470e86cf1046456c239800b020203d423a893304964c34043861300c639740a783df001a00740cf81bd039215248a393c90536006402b4063810e01148ad841f0d4a002c104806324ca0e8a043c00f0d4a011470e86cf1046456c239800b020203d400692190076021c2f584a501dd021e00780450d4a1b3c006921900761784043829708a9021e04389f70d9e208c8ad847300160404499824b018206c40d58455228e15bc87a40c1801e011470e86cf1046456c239800b0202008c042803d010e27dc0068475083e03d4499824b261a07341ec93f503ee21ec43c88731dfe3b2c3f68019180630e45e18b7118aa040c62b4087801e011470e915b0d9e208c23989330016040407a8063003a021404380c1007a1c6c145876f078a4fd451a81cc818311cc08080f5018206cc01d81ce8183175c2f5876b0c0a0f6c0ea40638d9e208c23981630201002e07a80451c3a1b3c352800f001601fc011800700c63c3c060920323661152060c5250a4e45dc4234063808a002c00384bb099a01fc01180f50d9e1a9406189b113ee269c960800d266a04d40de91770a4e03ac49f403b8d9e077a005c9330d9e208c125930d059e0b0c0058e5d175d002e00580450d4a1b3c014932f0976132c10482270186048401d818f08a900ee07a84550c5a08aa014d15b0023107c003400b9266092c367882322b611cc0088475057603d422b8221261a032c07d81072022202c01d8fff001614ac7789012801700a4060895f12ca230c45780630016404c2d98140819724cc12580450d4a1b3c411915b08e6004423a82bb08ae088498680cb0d3a202c07f84370a5603044b2891905ae1d5c1bd85b31fc903fe23984cd0eae3f92065c6cf10464c3407f875b1f6500ee0cc92a50076107c72e80ca81ef000c07b81390006052c43580070e4650fc3a380dd0922057a09cc13902c2078c00341618006047c0e0827101e5052e43a8002828b05840a2814a82c31d6c3a9909682bf096c37b415d800603a20adc5e10a4a1ac4011415791c23a4a0a8c43b00b904160e2805281f303e407f81051fd9013624c804d00b9053e1ef82e8829b104c20a83c48267182c30083d711ae43ec109819714f2178419c405d86f2302402e81c300ba2e040a6813305462b620a6c8731845052699f88e28267072c02e4027859a249449390f70c520fbc0138e8e824b10b435640df838204f2009c0df0025048e14f8132823b000c029404d823a048c02681251fb905163aa90a282870ed411683ae827f1c743df413d837e02fa09cc0bb000d04ce39c933320ea3ff40b689c6824f32ec0f78d62824b048c22d8fe6800b001412082291f95048e08e804d08ca11647ef404d88d2119c026411d86524f942358461215d046e19182df0729045660b8be30f02303a01ac4070069043613f8c1082132e541608b9a817f02fc16080c6820704944b340f78a16001a076d1190ac903a6006805281cf19b496f40e5859e0322071c0c701c6034a070c0bb0205037e30083ba81bb08944a987550eb6436a06dd05f045a3f0a06cd2ef287d000e001811481af000c7af40d380062e2a064c0031781031e0018bd8818b000c2d040c18006168a05fc0031825028e0018db8813b000c5f6409b800628c204cc003188d02460018c008117000c629407d80062dba03dc00318a101ae0018c4e80bb000c60f405b8006350a02cc003174d014e0018ae280a3000c6be404b800630da020c3fd0c5601ec4e388e31a4e06943d68350806f188442e89c9139644e444f80410ab900ce2be88ff0afd00c6045806a805b21044218680800f000c003402781b60692010c3ef0c020f244d6812700b6249200cc019006e3894852880321bd00663b989711c4a435440490a680231c8407f81071f59003600188608013107c56f4003801a00640018021037600245ef861d037e00440f680268043000c0068bcd17a600245ef826d0bea2d7c0dc82ea8033012c0198003005a18640068031001218ec3a38bdf16be0084568821b078617d400c88db00fa19145e58877070a25d45ee934d2746425a025c003037600ce001802d001a0d02013cbaf0f062d7a010c00d000600c45af802117a90046568800d801a004401384f916d217d44cf4027804e00440068003037e0feca1a81d715b9009e0068027000600c4006801105820bb46068ad716ca3f2402585f5138e031c46b8c0925d2107c1ba4011800606ec0068011004f13e415f8c0c8023000c0dd8003002206e40f68e468023000c01682c115ad0036004800d005600240fe8002801b004400480030062009c0068b752732311430583ed02c207a462b8033189a04346544033800600c41e882ed001214740ce85a9124e4d941b0840e804f00240088c59004e00cc60c816f001218ec1b64033800606fc004802b8586) (q (ReplayFast.packedGroup 6 0x2f2c1e58026809f002401581cb038201f4160804e80fb00240e081cb16f62f341668baf002603dc5ee407b800e02ec060406b88a6002202cc1c70011014e1c6838910fd014632a80088097194c004401b801219540288008801b0724004c00d023a028c054800d023a01ec03e809b00d6006c029809d223a26d487b800901a6012c4d580c680a701f4006811d00f6001c02980590712038406482b7018d016602c82bd018d009e013944c813701f4004800d023a01ec04d80d300fe180409180c68187088c1218236817326149b78fd88153003408240a39106020c443401f8c420c242af801f0ab9022634b86f8808b01140448f530146380a044c0a90112382a022c0451c0d02c634b84e0804318a401040a182a242d204cc2d301610256265841c8123416c7ca408b8cda114202fc11b072d01167a680a11ecd00de980835b10cd006e0e88009827a03a2001c003038600245c288730056006c0e58adc80373bec5e940098006072c00181c30392001c00d8879083221ec0228acb15922b945738913001200da022c0030386072443d800710f2106439b892b16b22e345c7896b138e272c87d889f1f2a2e1c040841f0089006e061800380be0244001807b0036032404c87110116034c0728053038a01f40ee8a7881171c440dd80df00fa0254029405f800601ec025805f07b20df416f80e9038a06fc03e80c701a63484459405f8096006c001807b0132027402f807f00d61df406380c5038a06fc03e80d301c624bc1fc815680bf027400d80c9000601ec04580c707f60ad402981c500be01f2045c04b1f92031a001c01b0192000c05c401b8036057403d401b87b6012c04c80071072033404580e9038a02ec03e818707ae006c04880c71f920fec4e390f121f629e4385829504d6224c14382f10139006e04580c7003606fc06940cd81d2214c03f806b07b6012c04c81c5027a01f406980cd0122035c06c809d223a243c19e40d9827a034c1fa80070176031c071873b0852238c47390fb120629e43858295214209ac1578058819b04f406981c500fa031c066809d06fa066c45940cd818e04f406981c50e5a01f2065cd55028503160728052818721cc01540c18736043a03fc02b10de01fc01540b9859e014a015c3530116072c0158bde802b051c00a85550aa24142059c62d2309004e1fe80b305da02e40e58013139e04c499640b9838e0d62059c1c706b202e405983d707fa18ac098907910b60d7c0cd89c68173072c11a40b397d22cdc5e440138026305405c83548027195400380bb01ee305c0e38b650efa3e5c09b9399181e107c000911d137622744da90f70fee284c45681c116fe10ac0098c190c5e02cc60890fd230a198c106845125ed02ce00380bb083e021c317850b03821fdc05980a7080e02dc40880ed06be426c05fc05d181902e60d0886f009d02de05d862f0a16217c3ef87e509ae00d438d8421080a036205ac087217100de053815100ba0ff43d88737006d011e3018046816302c457f82bd162d02c616a82c319d10176277805c815f165c02e40ad8a060172054c46700b9029e2c8805c814711ac02e40a188d20172044c46500b9021e36c805c810b1804089408390de01fe43880be80c714741c7405b8f9a222a02bc6bf09bd014632b804c808b0c3c02e40299e160e42005c0450d4a003c3678e1d1266456c411824b08e600a48a3800b023e016c21b8051050608c405b8289014e16dc172835727ea28d40e885e908a9014602d8057001e011470e915b08e600a436788230016047c8a389f700a207140fb8275019901464fb86a5008a016c014800f22b6002c21b84731c3a1b3c411811f228e452428e926f00c6008c058808300a2074490c85ea80c705e48c0405b801e011470e915b08e600a436788230016047c8a3930d017202ec05a84cd13ee03748f481f700b6149422a405b8d9e016c9014057801e011470e915b08e600a435286cf1046002c08f91470d02015c00380b9017602a405a84cb13ee09dc29385eb03ee016e01d824908a9015e367915b08e600a4411800b023e12ec050400b8d9e1a94022930d1c3a003c8ad84730016016c06e802900a6486401d8475228e01fc21b80570e021a0422a84a9066e1f84044878f2692018c104405780ae17aa03fd21908aa019434084a3052e008c13a80af0149019619b87e10ece4d24252898c80b71b3c3a2805b0016014c01d86a5008a48640078e1d22b611cc8a380290d9e128c37f870726c6133c22a852524de089c05689f703ee073202dc00b00a600ec35280452432387436784370e8a4d8c02bc51d08a9014601d81d0805300a4997800b1266092c00780451c3a456c36786a5228e014402b805b097245242ba80650c6a39842f582530411019600780451c3a456c8a48029265e016c25c86a50016014402b91470d9e03c4079808500ca078c145871b0cd20c1c29184070bd600ec44140659266003c0228e1d22b64cbc25c8575228e002c239847508ae092c11086cf10464c344fb82ed03ee43d4203807f0d9e4aec032407f85c604fa032c54d228e0c9c441887f028a1fdc1bb891724c6258c03280c51fc21d547f4405b801e1a940228e1d22b6002c014932f00a2015c23984750d9e11548a386cf067600f480e84cf0afe128c20d4057a28e11d436786050992) (ReplayFast.packedGroup 6 0x106009804115ad017601a883f012e021c058803702a2017479984b5215d010602a801300522b94001801300a600ac031800d15922b9c5658add255e271c87d804100262b2456f8f9515cd01a600980f10102406a033c0130685016628e805880c30254981405f80a220da016c03500a2178c0d7802c80b7107c3538451041a41c202cc06f0112049202bc01301010116009809d002e01cc00380690a4a014440e80610052016c2258083084610843408045018201d2022c02304ea3bc43a39268802f004c418801700a20054984804c805f0144045401b802603c200bc44f002606a400a883100360e3400b881d1052000401792ef1e0d005e0288016807b004c0d4403180260baa017c021013a014428e80a90112175411d401b802a00a400d80b70211006e0098051106201e400b401980260732005c06d004500260178008800b0b54009800b000600c400c8051000a108c00d8697044201140298029082e015c32f80c31c2e011c325809e8063006c11080290ded006e00c800500350066018801900a60262018c0df0033006400980030131006611080bb00a2088405e800525fe226c00c807d00e1006605f8005044202f4210889b013a031408880c71c2e006401d803100d6019c40e898480631784292803d019e00c200cc005044202f444d8421017e031404e8111018e385c02c841f01921784292802f007a00c41d983ab0e061a0405c858100be196c5958cad10ce4ebc0fd8019010a049c15c897a80bf08844c286d10f86017a05cc6cd081a336405c40c9813a0884004806b00ce4b9c4c240c7813a03dc060815b0cea06bc035827d10fd03160028221017a226c03840bf8442045c97081cd07460ac205cc221072e02e205ec013009e01e205dc49125fd011602b858080170b4c56b4005816e013c022800b08f208844998004808b11dc05b400f813a4c0c01681b48017088470b80bf050602ec26680b708ee002c4c488650846108400780c5017a031c1d18221008a020c3a340c780aa1d1a062c04f0d8e0372022c045072902fe1108e17016e108402780c1089602fa060c0210d021c6ca2340bf816e11dc005842308aa45dc101804f01ba088470b89890602004c20880988017004c110926700163f6205ec68109ae081205bc22102160884446915b019602dc38584c109720c2c05e92ef0156113a05ed15b0442223400240b78b3a005406e409984420262002c00512121d6c06d40b3805a1084000404980b2012204fc095013a11dc2bd85810a4a014c0be408ba7720a443404017802e0132018c117022200c2042d0350eb640da019c09d0065011e03e80f0808b02f40e6402f8a3a04ba00bd169005e113c000851d013a022c18a8016805f46a4217802f0cda11440264017810a011c0228017013d02260108191224100fe04e9241011200fa004c4450011011e0238008815702cc004404180820022054c5e90011028e4b48008813b18b4004409b8b4a002204bc5b1001102562d58008810b180c004407b90d60022037c631001101960de800880c721e4004405590e60022029c1c30011013e2838008807721d4004402990f60022012c609001100863028008802b195c00440138012004c0278853039601fc0108015010e018a00ac0090042013c429807f0396018c0048021004a001c02781cb002600542858029181a01740048f5304f2001c302886b0caa305c85c8711015e029c8618119181e30440738671026e076428e85df0a9500a616680218012072c009802100ba009e0968c0c8043004c01080870012013c429807f03960152010c009009e214c03f81cb00aa002400a80070a160704012804f0396004c0138b7917762ed44358655178a42e40578020804f002400a80070a16070401281cb002603dc32a90b9015e009c5bf8c0d182e303c09988e30051009e00980af004a0b045e980f716f62f74010c3ef0c520f243008129004202148de40258012072c02c825716c9004e00481c7039607040138013004a0b4c0844013801203dc0038b6516fe303460b8013083e01fc6078c151f2a26d487b802993562f32013c009039602ac012c00900de005401d826304ce001c02884230842072c007864f004a030400486050a1621bc02680bb115a00a420380b710ce45dc363806500f50096004806f002a00ec133835f000e142c13181c10396071c015802500a627dc05d8094804b00240158007002a01bc21084230076099c13181c1039603dc4b080970412009c18880d1004a16ea04ac11f01a2009c5c28b7f16b21cdc1e486268077002432a803b00de08640048095007601bc027920f0c5e4f8a04ac03b00de2caa031c2cd182900ee0048015000e142c026842100761b3c8a4818500c60aac03dc0090a1618140f886810e0a02542674063a292013c1e69146806b193c00440279ffa00240e580090e6e2e1460682cd177603dc0098c3a802b002400a86bd00fa001c28586050f0a1d14382807b099d0056004800700a2070401a807d0a1603d4027862f10de21ac0e39241011202c43608407004e0054927818300c64fea00ac581021a005416080be80fb072c00440358012001c027862f10de07040e581c701ea21ac060842109ae00d401382c1181a2d945bf8c17182a107c4d5814906e1009e5e98a0117b62f345bd8b5f17ba))) (q (ReplayFast.packedGroup 5 0x19c5fa87b5002a415200bc16900ce2fd2008c0010f5a20fc00480710c52068c4729139002e01bc28b85610022029a00bc49b002e00240388039077d005e004801102a1003e00c8017001a0054007806700f6001c0068013884200040028371182e1dec004803900e2068400d8bcd202e01e415587a0801f000400a8051001e02bc1b8400f800a002401c8071201e003c0098094802f0064003841f000a01ec28e809b031600fc00b4019801202140154017802a016a004c00916d2003401340098012002a007c001012602d2005c19303420062004c055005602045e940058fee0006014805300ce3054033802900a63034033802900ca014c00f8035000e000420f800b0012005c1b992430086001400786ed1735003e01d804f00a2008c022804c80131084211804f004201440aa800902a6490c2258477003a1a04251800e802f00ec20f802900a6005c7cb924b11aa43c403f804d022a4d3c1c08bf4802f00ec00b400b8052019c00f80070002108401a8083092200f43a3802100520634016852500a2022c0028065083e002401d80531736005c005802f06e60e34026402f80a204647cb870b0ee6029426a802f0b02196c02f40178052014c60b4001800e063400080170156128c02c84c4802f005c003803500a20194029803b006601366078c17273201f45f18bb512aa490c026800503ea2e6a026c07f181e305c5fa9399269e2f8c4e38f83064100ce17091f90a4a00ca021c1770a4a447a004c05105c2010c00440358342028a00fc06700520684051803b003e00a40298067182e014c003807f006a271c030403580a200d200fc02900ce0684051802900a6019c00f803b182d007e0148053021a019c02687af249601cc03a83730c0201f441c81870c42284c5da8c0f07ba146409d806b138e272487d82f7117e03f489c8a79125e2fd4250870d0eee007a035c07f00c33f245e6404d80fa21140148053021a019c46a88df21e22704497877300fe2ed41328114806b0054099402980ce00a2016c05100d600b426a84a300dd008e027804d00c2108c2b880b30112008a017c035005d025e01a896e811300d4044404181f2010204ac0350161024e0568040811f22c4020408b806a4ee2042c92b0081020677d804080fb399c0204013802611ea03cd229008101d6047804080e7024c020407181aa0102037c0350bd500e627b8040805300a4006806f002600e403f406f8052003460a4029803201bc0148b8c80df00a461c806d80820154495802a80b7004c01a8083107e1474984808924060134768805a80cf004c1a5404180ce010201bc035010e02c405380370141) (q (ReplayFast.packedGroup 3 0x15401587370e8e01a2007c0530035002e0048053000e2e1401c800b001e2e1c20f8001000a17940038003010e00fc2618f5280170024029800b170e003e0468009000200345ac806301222e3a005c007083e000c28e8007004212ec04b40098012002c007400980da0022007c0670032003c02a8b64801f0064007801100020124006800900e218a40d080130306005c0d188e506e2005489c87ad0b15004e002800100920024203801300a200da009c07b000e0034033804f002500460028001001e012400c80090022101c003805d083e00da008c00f00920064006818b004a06840c180170022005600080090072) (ReplayFast.packedGroup 2 0x3100a6011c02a80010096014c0048b850e8e01e45bd400180120004003800d0016003c0298b590006013c02a8063082e2e140158b8f008200e420f808f170e03f4401874a800700240008005001e014c0018b85002200fc03b851d00aa2e1c01580af0e6e015c80c4011800200240298b85010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37850 : (runProg 6 (evenMask 217) (s37850,get4 s37850 0) p37850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h67 h76 h80 h87 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3061,Z7060,(R u1 Z3 1)⟩,⟨Z928,(R (R (R Z4065 u12 12) u76 76) u87 87),Z928,Z928⟩,⟨(R u93 Z1582 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2339 45),Z5996,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z226 65),(R u128 Z3313 128),Z7582,(R u65 Z226 65)⟩,⟨Z1114,(R Z4369 u87 87),Z1114,Z1114⟩,⟨Z1852,(R Z5140 u103 103),Z1852,Z1852⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6190,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3519,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1335,Z4789,Z1335,Z1335⟩,⟨(R u56 Z2047 56),Z5350,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2713 113),Z6436,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z3765,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨Z1443,(R (R Z4927 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2239,Z5588,Z2239,Z2239⟩,⟨Z2965,Z6656,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3087,Z7175,(R u65 Z31 65)⟩,⟨Z989,(R (R Z4087 u12 12) u76 76),Z989,Z989⟩,⟨(R u98 Z1750 98),(R (R Z5018 u12 12) u76 76),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u45 Z2393 45),Z6036,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z269,Z3337,Z7716,Z269⟩,⟨(R u24 Z1155 24),Z4547,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z1885 45),Z5198,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6244,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z406,Z3596,Z406,Z406⟩,⟨Z1357,(R Z4823 u87 87),Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z5416,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2779,Z6526,Z2779,Z2779⟩⟩,⟨⟨Z724,Z3849,Z724,Z724⟩,⟨(R u29 Z1476 29),(R (R (R Z4944 u12 12) u76 76) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2267 u12 12),Z5671,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2993,Z6694,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 (R u93 Z3150 93) 109),Z7270,(R u65 Z69 65)⟩,⟨Z1005,(R (R Z4119 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1786,(R (R Z5039 u12 12) u76 76),Z1786,Z1786⟩,⟨(R Z2457 u16 16),Z6084,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z292,Z3412,Z7801,Z292⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4667,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u98 Z1962 98),Z5279,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2604 113),Z6358,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3672,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1394,Z4869,Z1394,Z1394⟩,⟨(R u98 Z2177 98),Z5492,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6588,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z812 80),Z3879,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1497 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),Z5777,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3021,Z6799,Z3021,Z3021⟩⟩⟩,⟨⟨⟨Z164,(R u128 Z3243 128),Z7498,Z164⟩,⟨(R Z1037 u88 88),Z4251,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1827,Z5066,Z1827,Z1827⟩,⟨(R u49 Z2496 49),Z6138,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z319,Z3460,Z7844,Z319⟩,⟨(R u93 Z1286 93),(R (R Z4745 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2003,Z5325,Z2003,Z2003⟩,⟨Z2662,Z6390,Z2662,Z2662⟩⟩,⟨⟨Z525,Z3729,Z525,Z525⟩,⟨Z1414,(R (R Z4908 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2212,(R Z5535 u87 87),Z2212,Z2212⟩,⟨(R u49 Z2895 49),Z6620,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4011,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z5856,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3041,Z6856,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3068,Z7120,(R u1 Z8 1)⟩,⟨Z934,(R (R Z4070 u12 12) u76 76),Z934,Z934⟩,⟨(R u93 Z1595 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2359 109),Z6004,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3317,Z7606,(R u65 Z239 65)⟩,⟨Z1138,Z4427,Z1138,Z1138⟩,⟨(R u98 Z1856 98),Z5158,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2526 49),Z6202,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3566,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1343,Z4797,Z1343,Z1343⟩,⟨Z2069,Z5360,Z2069,Z2069⟩,⟨Z2731,Z6444,Z2731,Z2731⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3780,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,(R (R Z4931 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2243,Z5599,Z2243,Z2243⟩,⟨Z2976,Z6664,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3091 128),Z7202,(R u1 Z37 1)⟩,⟨Z993,(R (R Z4094 u12 12) u76 76),Z993,Z993⟩,⟨(R u98 Z1754 98),(R (R Z5023 u12 12) u76 76),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u45 Z2397 45),Z6050,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z277,Z3352,Z7725,Z277⟩,⟨Z1161,(R Z4591 u103 103),Z1161,Z1161⟩,⟨(R (R Z1920 u97 97) u103 103),Z5213,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),Z6260,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z429,Z3618,Z429,Z429⟩,⟨Z1363,Z4831,Z1363,Z1363⟩,⟨(R Z2133 u97 97),(R Z5422 u87 87),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2783 u120 120),Z6572,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z750,Z3856,Z750,Z750⟩,⟨(R u93 Z1485 93),(R (R Z4949 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2271,Z5695,Z2271,Z2271⟩,⟨Z2997,Z6723,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3181 u64 64),Z7317,(R u1 Z90 1)⟩,⟨Z1009,Z4155,Z1009,Z1009⟩,⟨Z1791,(R (R Z5044 u12 12) u76 76),Z1791,Z1791⟩,⟨(R (R Z2461 u16 16) u64 64),Z6092,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z296,Z3420,Z7806,Z296⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4733 u12 12) u76 76),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u98 Z1967 98),(R Z5289 u103 103),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2614 113),Z6369,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,Z3682,Z502,Z502⟩,⟨Z1401,(R Z4876 u103 103),Z1401,Z1401⟩,⟨(R u98 Z2182 98),(R Z5512 u87 87),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z6595,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z819 80),Z3883,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z4966 u12 12) u76 76) u87 87),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),Z5800,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3025,Z6809,Z3025,Z3025⟩⟩⟩,⟨⟨⟨Z179,(R u128 Z3291 128),Z7516,Z179⟩,⟨(R Z1041 u88 88),Z4266,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,Z5077,Z1837,Z1837⟩,⟨(R u49 Z2504 49),Z6148,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z328,Z3465,Z328,Z328⟩,⟨(R u93 Z1299 93),(R (R Z4750 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2033 56),(R Z5329 u87 87),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2669,Z6406,Z2669,Z2669⟩⟩,⟨⟨Z531,Z3735,Z531,Z531⟩,⟨Z1420,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1420,Z1420⟩,⟨Z2223,(R Z5545 u87 87),Z2223,Z2223⟩,⟨(R u113 Z2928 113),Z6631,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z903,Z4027,Z903,Z903⟩,⟨Z1553,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z5962,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3045,Z6865,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3078 u64 64),Z7146,(R u1 Z14 1)⟩,⟨Z958,(R (R Z4075 u12 12) u76 76),Z958,Z958⟩,⟨(R u80 Z1638 80),(R (R Z5006 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2363 109),Z6012,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z256,Z3321,Z7705,Z256⟩,⟨(R Z1143 u88 88),(R Z4483 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1860 98),(R Z5166 u103 103),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2548 u34 34),Z6212,(R Z2548 u34 34),(R Z2548 u34 34)⟩⟩,⟨⟨(R u80 Z384 80),Z3581,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1348,Z4803,Z1348,Z1348⟩,⟨(R (R Z2080 u103 103) u120 120),Z5377,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2749 56),Z6504,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3799,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u76 76),(R (R Z4936 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2250,Z5616,Z2250,Z2250⟩,⟨Z2984,Z6678,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3096 128),Z7224,(R u1 Z43 1)⟩,⟨Z997,(R (R Z4101 u12 12) u76 76),Z997,Z997⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5028 u12 12) u76 76),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u109 Z2412 109),Z6066,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z284,Z3372,Z7773,Z284⟩,⟨(R u24 Z1202 24),(R Z4623 u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z1946 u34 34),(R Z5229 u87 87),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2586 49),Z6272,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3644,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R Z4851 u103 103),Z1370,Z1370⟩,⟨(R Z2157 u34 34),(R Z5435 u103 103),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2787,Z6576,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z758 80),Z3866,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1489 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2279,(R Z5725 u103 103),Z2279,Z2279⟩,⟨Z3005,Z6741,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3209,Z7362,(R u1 Z100 1)⟩,⟨Z1023,(R Z4199 u87 87),Z1023,Z1023⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z5049 u12 12) u76 76),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u128 Z2478 128),Z6106,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z300,Z3428,Z7815,Z300⟩,⟨(R u24 Z1218 24),(R (R (R Z4737 u12 12) u76 76) u87 87),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1983,Z5310,Z1983,Z1983⟩,⟨Z2626,Z6374,Z2626,Z2626⟩⟩,⟨⟨(R Z506 u76 76),Z3710,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1406,Z4887,Z1406,Z1406⟩,⟨Z2197,(R (R Z5524 u87 87) u103 103),Z2197,Z2197⟩,⟨(R u56 Z2846 56),Z6604,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z3973 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z4970 u12 12) u76 76) u87 87),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),(R Z5821 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3030,Z6815,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R u128 Z3297 128),Z7540,(R (R Z188 u67 67) u76 76)⟩,⟨(R u93 Z1076 93),(R Z4314 u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1844 u34 34),(R Z5094 u103 103),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2508 113),Z6162,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z351 u67 67) u87 87) u103 103),Z3491,(R (R (R Z351 u67 67) u87 87) u103 103),(R (R (R Z351 u67 67) u87 87) u103 103)⟩,⟨Z1317,Z4775,Z1317,Z1317⟩,⟨Z2037,(R Z5337 u87 87),Z2037,Z2037⟩,⟨(R Z2676 u120 120),Z6418,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z536 u12 12),Z3756,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1428,(R (R Z4918 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2230,(R (R Z5561 u87 87) u103 103),Z2230,Z2230⟩,⟨Z2942,Z6638,Z2942,Z2942⟩⟩,⟨⟨Z907,(R (R Z4051 u12 12) u76 76),Z907,Z907⟩,⟨(R u29 Z1557 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2331 45),Z5974,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3049,Z6894,Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3083 128),Z7154,(R u65 Z21 65)⟩,⟨(R (R Z983 u67 67) u87 87),(R (R Z4081 u12 12) u76 76),(R (R Z983 u67 67) u87 87),(R (R Z983 u67 67) u87 87)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5011 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),Z6020,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z263,Z3328,Z7709,Z263⟩,⟨(R Z1147 u88 88),Z4527,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1869,Z5181,Z1869,Z1869⟩,⟨(R u113 Z2552 113),Z6224,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3587,Z392,Z392⟩,⟨Z1353,(R Z4816 u87 87),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z5387,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2769,Z6516,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z708 80),Z3830,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1471 29),(R (R Z4940 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2259,Z5651,Z2259,Z2259⟩,⟨Z2988,Z6683,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u45 (R u29 Z3115 29) 45),Z7246,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u24 Z1001 24),(R (R Z4114 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1765,(R (R (R Z5033 u12 12) u76 76) u103 103),Z1765,Z1765⟩,⟨(R Z2433 u103 103),Z6076,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z288,Z3384,Z7797,Z288⟩,⟨(R u24 Z1206 24),(R Z4647 u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u98 Z1956 98),Z5244,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2590 49),Z6284,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z465,Z3651,Z465,Z465⟩,⟨Z1382,(R Z4860 u103 103),Z1382,Z1382⟩,⟨(R u98 Z2170 98),Z5467,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u56 Z2796 56),Z6582,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u80 Z805 80),Z3875,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1493 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2291 u76 76),Z5744,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3015,Z6770,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3234 u64 64),Z7490,(R u1 Z104 1)⟩,⟨Z1030,(R Z4223 u103 103),Z1030,Z1030⟩,⟨Z1823,(R (R Z5056 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u49 Z2490 49),Z6128,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z314,Z3454,Z7830,Z314⟩,⟨(R u29 Z1255 29),(R (R Z4741 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1998,Z5316,Z1998,Z1998⟩,⟨(R u56 Z2645 56),Z6382,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z510,Z3719,Z510,Z510⟩,⟨Z1410,(R (R Z4904 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2205,(R Z5529 u87 87),Z2205,Z2205⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6612,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3986,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),(R (R (R Z4974 u12 12) u76 76) u87 87),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),(R Z5827 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3034,Z6833,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),(R u128 Z3306 128),Z7544,(R (R Z192 u67 67) u76 76)⟩,⟨Z1095,Z4342,Z1095,Z1095⟩,⟨(R u98 Z1848 98),(R Z5108 u87 87),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2514 113),Z6178,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3501,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1327,Z4784,Z1327,Z1327⟩,⟨(R u56 Z2042 56),Z5341,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2680 u120 120),Z6428,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z554,Z3761,Z554,Z554⟩,⟨(R Z1438 u12 12),(R (R Z4922 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2235,(R Z5570 u87 87),Z2235,Z2235⟩,⟨Z2953,Z6644,Z2953,Z2953⟩⟩,⟨⟨Z922,(R (R Z4058 u12 12) u76 76),Z922,Z922⟩,⟨(R u29 Z1567 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2335 45),Z5980,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3054,Z6985,Z3054,Z3054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3062,Z7087,(R u1 Z4 1)⟩,⟨Z931,(R (R (R Z4066 u12 12) u76 76) u87 87),Z931,Z931⟩,⟨(R u93 Z1583 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2356 109),Z5998,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u128 (R Z3314 u120 120) 128),Z7585,(R u65 Z227 65)⟩,⟨Z1127,(R (R Z4390 u87 87) u103 103),Z1127,Z1127⟩,⟨Z1853,Z5147,Z1853,Z1853⟩,⟨Z2522,Z6192,Z2522,Z2522⟩⟩,⟨⟨Z366,Z3540,Z366,Z366⟩,⟨Z1336,Z4790,Z1336,Z1336⟩,⟨(R u56 Z2049 56),Z5351,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2714 113),Z6438,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z3767,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨Z1444,(R (R Z4928 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2240,Z5589,Z2240,Z2240⟩,⟨Z2970,Z6658,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3088,Z7177,(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u24 Z990 24),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u98 Z1751 98),(R (R Z5020 u12 12) u76 76),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u45 Z2394 45),Z6040,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z270,Z3339,Z7719,Z270⟩,⟨(R u24 Z1156 24),Z4555,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 Z1905 109),Z5205,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2557 113),Z6250,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3613,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R Z4824 u87 87),Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R Z5418 u87 87),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,Z6528,Z2780,Z2780⟩⟩,⟨⟨(R Z746 u16 16),Z3850,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z4945 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2268 u12 12),(R Z5680 u103 103),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2994,Z6696,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u109 (R u93 Z3151 93) 109),Z7285,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z1006 24),Z4123,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1787,(R (R Z5040 u12 12) u76 76),Z1787,Z1787⟩,⟨(R (R Z2458 u16 16) u64 64),Z6086,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z293,Z3413,Z7803,Z293⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4687,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u98 Z1963 98),Z5283,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2605 113),Z6360,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z491,Z3675,Z491,Z491⟩,⟨Z1395,Z4873,Z1395,Z1395⟩,⟨Z2178,Z5500,Z2178,Z2178⟩,⟨(R (R Z2835 u87 87) u120 120),Z6590,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u80 Z813 80),Z3880,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1498 93),(R (R Z4963 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2298 45),Z5778,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3022,Z6800,Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R u128 Z3245 128),Z7499,(R Z165 u12 12)⟩,⟨(R Z1038 u88 88),Z4254,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,Z5070,Z1828,Z1828⟩,⟨(R u49 Z2497 49),Z6140,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z320,Z3462,Z7846,Z320⟩,⟨(R u93 Z1287 93),(R (R Z4746 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z5326,Z2030,Z2030⟩,⟨Z2663,Z6392,Z2663,Z2663⟩⟩,⟨⟨Z528,Z3730,Z528,Z528⟩,⟨Z1415,(R (R Z4909 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2217,(R Z5539 u87 87),Z2217,Z2217⟩,⟨(R u49 Z2902 49),Z6622,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4015,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z5954,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3042,Z6857,Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3072,Z7121,(R u1 Z9 1)⟩,⟨Z936,(R (R Z4071 u12 12) u76 76),Z936,Z936⟩,⟨Z1606,(R (R Z5003 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6006,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z244,Z3318,Z7609,Z244⟩,⟨Z1139,Z4442,Z1139,Z1139⟩,⟨(R u98 Z1857 98),Z5163,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2527 49),Z6204,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z380,Z3572,Z380,Z380⟩,⟨Z1344,Z4798,Z1344,Z1344⟩,⟨Z2071,Z5361,Z2071,Z2071⟩,⟨Z2734,Z6498,Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3793,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1452,(R (R Z4932 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2245,(R Z5600 u103 103),Z2245,Z2245⟩,⟨Z2978,Z6668,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3092,Z7207,(R u1 Z38 1)⟩,⟨(R u24 Z994 24),(R (R Z4095 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u98 Z1755 98),(R (R Z5024 u12 12) u76 76),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u45 Z2398 45),Z6052,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z281,Z3355,Z7730,Z281⟩,⟨Z1165,Z4595,Z1165,Z1165⟩,⟨Z1924,Z5221,Z1924,Z1924⟩,⟨(R u49 Z2577 49),Z6262,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3619,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1367,Z4836,Z1367,Z1367⟩,⟨Z2136,(R Z5425 u87 87),Z2136,Z2136⟩,⟨(R Z2784 u120 120),Z6573,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z755 80),Z3857,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1486 93),(R (R Z4950 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,Z5696,Z2273,Z2273⟩,⟨Z2998,Z6724,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3182 u64 64),Z7318,(R u1 Z91 1)⟩,⟨Z1017,(R Z4159 u103 103),Z1017,Z1017⟩,⟨Z1799,(R (R Z5045 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u80 Z2468 80),Z6094,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z297,Z3422,Z7808,Z297⟩,⟨(R u24 Z1215 24),(R (R Z4734 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u98 Z1968 98),(R Z5291 u103 103),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2615 113),Z6370,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z503,Z3684,Z503,Z503⟩,⟨Z1402,(R Z4880 u103 103),Z1402,Z1402⟩,⟨Z2185,(R Z5518 u87 87),Z2185,Z2185⟩,⟨(R (R Z2839 u87 87) u103 103),Z6596,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R u80 Z823 80),Z3884,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z4967 u12 12) u76 76) u87 87),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),Z5802,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3026,Z6810,Z3026,Z3026⟩⟩⟩,⟨⟨⟨Z180,(R u128 Z3293 128),Z7520,Z180⟩,⟨Z1042,Z4294,Z1042,Z1042⟩,⟨Z1838,(R Z5080 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2505 49),Z6150,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z347 u67 67) u87 87),Z3467,(R (R Z347 u67 67) u87 87),(R (R Z347 u67 67) u87 87)⟩,⟨Z1304,Z4752,Z1304,Z1304⟩,⟨Z2034,(R Z5330 u87 87),Z2034,Z2034⟩,⟨Z2670,Z6408,Z2670,Z2670⟩⟩,⟨⟨Z532,Z3737,Z532,Z532⟩,⟨Z1422,(R (R Z4914 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2224,(R Z5556 u87 87),Z2224,Z2224⟩,⟨(R u113 Z2933 113),Z6632,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z904,Z4043,Z904,Z904⟩,⟨(R u29 Z1554 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2328 109),Z5964,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3046,Z6876,Z3046,Z3046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3079 128),Z7147,(R u1 Z16 1)⟩,⟨Z959,(R (R Z4077 u12 12) u76 76),Z959,Z959⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5007 u12 12) u76 76),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2364 109),Z6014,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z258,Z3323,Z7706,Z258⟩,⟨(R Z1144 u88 88),Z4515,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1861,(R Z5170 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2549 113),Z6214,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z386,Z3582,Z386,Z386⟩,⟨Z1349,Z4804,Z1349,Z1349⟩,⟨(R (R Z2081 u103 103) u120 120),Z5379,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 Z2750 56),Z6508,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z671,Z3800,Z671,Z671⟩,⟨(R Z1463 u76 76),(R (R Z4937 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2253,Z5623,Z2253,Z2253⟩,⟨Z2985,Z6680,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3097 128),Z7225,(R u65 Z62 65)⟩,⟨Z998,(R (R Z4103 u12 12) u76 76),Z998,Z998⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u109 Z2420 109),Z6070,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z285,Z3373,Z7774,Z285⟩,⟨(R u24 Z1203 24),(R Z4625 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1948,(R Z5233 u87 87),Z1948,Z1948⟩,⟨(R u49 Z2587 49),Z6274,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3645,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1378,Z4852,Z1378,Z1378⟩,⟨(R Z2158 u34 34),Z5436,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u56 Z2789 56),Z6578,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u80 Z759 80),Z3868,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1490 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2280,(R Z5729 u103 103),Z2280,Z2280⟩,⟨Z3006,Z6742,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3211,Z7370,(R u1 Z101 1)⟩,⟨Z1024,Z4211,Z1024,Z1024⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z5050 u12 12) u76 76),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u80 Z2479 80),Z6114,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z308,Z3430,Z7820,Z308⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4738 u12 12) u76 76),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1984,Z5312,Z1984,Z1984⟩,⟨Z2628,Z6376,Z2628,Z2628⟩⟩,⟨⟨(R Z507 u76 76),Z3715,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1407,Z4888,Z1407,Z1407⟩,⟨Z2198,(R Z5525 u87 87),Z2198,Z2198⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6606,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z3974 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1508 29),(R (R (R (R Z4971 u12 12) u76 76) u87 87) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),(R Z5822 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3031,Z6816,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R u128 Z3300 128),Z7541,(R (R Z189 u67 67) u76 76)⟩,⟨(R u93 Z1077 93),Z4318,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1845 98),Z5096,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2510 113),Z6164,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u87 87) u103 103),Z3495,(R (R (R Z352 u67 67) u87 87) u103 103),(R (R (R Z352 u67 67) u87 87) u103 103)⟩,⟨Z1321,(R Z4776 u103 103),Z1321,Z1321⟩,⟨(R u56 Z2038 56),(R Z5338 u87 87),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2677 u120 120),Z6420,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z537 u12 12),Z3758,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1431,(R (R Z4919 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2231,(R (R Z5563 u87 87) u103 103),Z2231,Z2231⟩,⟨Z2946,Z6639,Z2946,Z2946⟩⟩,⟨⟨Z908,(R (R Z4054 u12 12) u76 76),Z908,Z908⟩,⟨(R u29 Z1564 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2332 45),Z5976,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3050,Z6924,Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3084 128),Z7159,(R u65 Z22 65)⟩,⟨(R (R Z985 u67 67) u87 87),(R (R Z4083 u12 12) u76 76),(R (R Z985 u67 67) u87 87),(R (R Z985 u67 67) u87 87)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2384 45),Z6024,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z265,Z3331,Z7710,Z265⟩,⟨(R u24 Z1149 24),Z4531,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1871,Z5182,Z1871,Z1871⟩,⟨(R u113 Z2553 113),Z6228,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3589,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1354,(R Z4817 u87 87),Z1354,Z1354⟩,⟨Z2107,(R Z5394 u103 103),Z2107,Z2107⟩,⟨Z2770,Z6520,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z712 80),Z3842,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1472 29),(R (R Z4941 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2263,(R Z5655 u103 103),Z2263,Z2263⟩,⟨Z2989,Z6684,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 (R u29 Z3121 29) 45),Z7265,(R u65 Z66 65)⟩,⟨(R u24 Z1002 24),(R (R Z4115 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1770,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1770,Z1770⟩,⟨Z2435,Z6078,Z2435,Z2435⟩⟩,⟨⟨Z289,Z3385,Z7798,Z289⟩,⟨(R u24 Z1207 24),Z4655,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u98 Z1957 98),Z5265,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2591 49),Z6288,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z466,Z3654,Z466,Z466⟩,⟨Z1383,Z4862,Z1383,Z1383⟩,⟨(R u98 Z2171 98),(R Z5482 u103 103),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u56 Z2797 56),Z6584,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u80 Z806 80),Z3876,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2292 u76 76),Z5751,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3018,Z6793,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z141,(R Z3235 u64 64),Z7493,Z141⟩,⟨Z1031,Z4231,Z1031,Z1031⟩,⟨Z1824,Z5058,Z1824,Z1824⟩,⟨(R u49 Z2492 49),Z6133,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z315,Z3455,Z7833,Z315⟩,⟨(R u29 Z1266 29),(R (R Z4742 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1999,Z5317,Z1999,Z1999⟩,⟨(R u56 Z2646 56),Z6384,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z511 u76 76),Z3722,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1411,(R (R Z4905 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2209,(R Z5530 u87 87),Z2209,Z2209⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6614,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3990,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),(R (R (R Z4976 u12 12) u76 76) u87 87),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),(R Z5837 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3035,Z6848,Z3035,Z3035⟩⟩⟩,⟨⟨⟨Z194,(R u128 Z3309 128),Z7559,Z194⟩,⟨(R u24 Z1107 24),Z4343,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1849,(R Z5109 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2515 113),Z6180,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3503,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1329,(R Z4785 u87 87),Z1329,Z1329⟩,⟨(R u56 Z2044 56),Z5342,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2681,Z6430,Z2681,Z2681⟩⟩,⟨⟨Z557,Z3762,Z557,Z557⟩,⟨(R Z1439 u12 12),(R (R (R Z4923 u12 12) u76 76) u87 87),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2236,(R Z5576 u87 87),Z2236,Z2236⟩,⟨Z2958,Z6647,Z2958,Z2958⟩⟩,⟨⟨Z923,(R (R Z4059 u12 12) u76 76),Z923,Z923⟩,⟨(R u29 Z1568 29),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2336 45),Z5986,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3055,Z7009,Z3055,Z3055⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3066,Z7091,(R u1 Z5 1)⟩,⟨Z932,(R (R (R Z4067 u12 12) u76 76) u87 87),Z932,Z932⟩,⟨(R u93 Z1591 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),Z6000,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u128 (R Z3315 u120 120) 128),Z7586,(R u65 Z232 65)⟩,⟨Z1128,(R Z4411 u87 87),Z1128,Z1128⟩,⟨Z1854,Z5156,Z1854,Z1854⟩,⟨(R u49 Z2523 49),Z6198,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3555,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1341,(R Z4791 u103 103),Z1341,Z1341⟩,⟨(R u56 Z2050 56),Z5353,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2719 113),Z6440,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z564 u67 67),Z3771,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1446,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1446,Z1446⟩,⟨Z2241,(R Z5590 u103 103),Z2241,Z2241⟩,⟨Z2973,Z6660,Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3089 128),Z7185,Z35⟩,⟨Z991,(R (R (R Z4090 u12 12) u76 76) u103 103),Z991,Z991⟩,⟨(R u98 Z1752 98),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u45 Z2395 45),Z6046,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z275,Z3341,Z7720,Z275⟩,⟨(R u24 Z1158 24),(R Z4559 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),Z5207,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6252,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3614,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1359,(R Z4825 u87 87),Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R Z5420 u87 87),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2781 u120 120),Z6570,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z747 u16 16),Z3854,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z4946 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2269,(R Z5684 u103 103),Z2269,Z2269⟩,⟨Z2995,Z6704,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3158,Z7307,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 Z1007 24),Z4130,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1788,(R (R Z5041 u12 12) u76 76),Z1788,Z1788⟩,⟨(R (R Z2459 u16 16) u64 64),Z6088,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z294,Z3415,Z7804,Z294⟩,⟨(R u24 Z1212 24),Z4703,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1964,Z5284,Z1964,Z1964⟩,⟨(R u113 Z2612 113),Z6366,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z492,Z3677,Z492,Z492⟩,⟨Z1396,Z4874,Z1396,Z1396⟩,⟨(R u98 Z2179 98),(R Z5509 u87 87),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z6591,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z817 80),Z3881,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1499 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2299 45),Z5787,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3023,Z6803,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R u128 Z3246 128),Z7514,(R Z166 u12 12)⟩,⟨Z1039,(R Z4258 u87 87),Z1039,Z1039⟩,⟨Z1835,Z5071,Z1835,Z1835⟩,⟨(R u49 Z2500 49),Z6142,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z321,Z3463,Z321,Z321⟩,⟨(R u93 Z1292 93),(R (R Z4748 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2031,(R Z5327 u87 87),Z2031,Z2031⟩,⟨Z2664,Z6394,Z2664,Z2664⟩⟩,⟨⟨Z529,Z3732,Z529,Z529⟩,⟨Z1417,(R (R Z4910 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2219,(R Z5540 u87 87),Z2219,Z2219⟩,⟨(R u113 Z2921 113),Z6624,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4019 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2324 109),Z5956,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3043,Z6858,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3073 u64 64),Z7137,(R u1 Z11 1)⟩,⟨Z941,(R (R Z4073 u12 12) u76 76),Z941,Z941⟩,⟨(R u24 Z1611 24),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u109 Z2361 109),Z6008,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z247,Z3319,Z7614,Z247⟩,⟨Z1140,Z4458,Z1140,Z1140⟩,⟨(R u98 Z1858 98),Z5164,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2529 49),Z6208,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3575,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1345,(R Z4799 u87 87),Z1345,Z1345⟩,⟨(R (R Z2077 u103 103) u120 120),Z5362,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2745 56),Z6500,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3794,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1454,(R (R Z4934 u12 12) u76 76),Z1454,Z1454⟩,⟨Z2247,Z5611,Z2247,Z2247⟩,⟨Z2979,Z6674,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3093,Z7216,(R u1 Z40 1)⟩,⟨(R u24 Z995 24),(R (R Z4098 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u98 Z1756 98),(R (R Z5026 u12 12) u76 76),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u109 Z2409 109),Z6058,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z282,Z3357,Z7769,Z282⟩,⟨Z1167,Z4603,Z1167,Z1167⟩,⟨Z1940,(R Z5223 u87 87),Z1940,Z1940⟩,⟨(R u49 Z2578 49),Z6264,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3620,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z4839,Z1368,Z1368⟩,⟨Z2149,(R Z5430 u87 87),Z2149,Z2149⟩,⟨Z2785,Z6574,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z756 80),Z3860,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1487 93),(R (R Z4951 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2274,Z5697,Z2274,Z2274⟩,⟨Z2999,Z6737,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3195 128),Z7323,(R u1 Z92 1)⟩,⟨Z1018,Z4183,Z1018,Z1018⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5046 u12 12) u76 76),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u128 Z2469 128),Z6096,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z298,Z3424,Z7810,Z298⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4735 u12 12) u76 76),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u98 Z1969 98),Z5298,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2616 113),Z6371,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z504,Z3706,Z504,Z504⟩,⟨Z1403,(R Z4881 u103 103),Z1403,Z1403⟩,⟨Z2189,(R Z5519 u87 87),Z2189,Z2189⟩,⟨(R u56 Z2841 56),Z6602,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z3885,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z4968 u12 12) u76 76) u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),Z5806,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3028,Z6811,Z3028,Z3028⟩⟩⟩,⟨⟨⟨Z183,(R u128 Z3294 128),Z7531,Z183⟩,⟨(R u29 Z1044 29),Z4306,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1839 u34 34),Z5085,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2506 113),Z6154,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z3488,(R (R Z348 u67 67) u103 103),(R (R Z348 u67 67) u103 103)⟩,⟨Z1307,Z4768,Z1307,Z1307⟩,⟨Z2035,(R (R Z5332 u87 87) u103 103),Z2035,Z2035⟩,⟨Z2674,Z6414,Z2674,Z2674⟩⟩,⟨⟨(R Z533 u12 12),Z3739,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1424,(R (R Z4915 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2225,(R Z5557 u87 87),Z2225,Z2225⟩,⟨(R u113 Z2934 113),Z6634,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z905,Z4047,Z905,Z905⟩,⟨(R u29 Z1555 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z5966,Z2329,Z2329⟩,⟨Z3047,Z6890,Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3080,Z7148,(R u1 Z18 1)⟩,⟨Z960,(R (R Z4078 u12 12) u76 76),Z960,Z960⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5009 u12 12) u76 76),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2365 109),Z6016,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z261,Z3324,Z7707,Z261⟩,⟨(R Z1145 u88 88),Z4519,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1862,Z5176,Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6218,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3585,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1350,(R Z4814 u87 87),Z1350,Z1350⟩,⟨(R Z2082 u120 120),Z5380,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2754,Z6512,Z2754,Z2754⟩⟩,⟨⟨(R Z694 u16 16),Z3823,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1464 u76 76),(R (R (R Z4938 u12 12) u76 76) u87 87),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2254,(R Z5629 u103 103),Z2254,Z2254⟩,⟨Z2986,Z6681,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3098,Z7240,(R u65 Z63 65)⟩,⟨Z999,(R (R Z4109 u12 12) u76 76),Z999,Z999⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u109 Z2421 109),Z6072,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z286,Z3375,Z7776,Z286⟩,⟨(R u24 Z1204 24),(R Z4627 u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u98 Z1951 98),(R Z5234 u87 87),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u49 Z2588 49),Z6276,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3647,Z455,Z455⟩,⟨Z1380,Z4857,Z1380,Z1380⟩,⟨Z2159,(R Z5456 u103 103),Z2159,Z2159⟩,⟨(R u56 Z2792 56),Z6579,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z767,Z3873,Z767,Z767⟩,⟨(R u93 Z1491 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2282,(R Z5730 u103 103),Z2282,Z2282⟩,⟨Z3009,Z6756,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3232 u64 64),Z7375,(R u1 Z102 1)⟩,⟨Z1025,Z4215,Z1025,Z1025⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z5054 u12 12) u76 76),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6118,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z309,Z3451,Z7821,Z309⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z4739 u12 12) u76 76),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1987,(R Z5313 u87 87),Z1987,Z1987⟩,⟨Z2642,Z6378,Z2642,Z2642⟩⟩,⟨⟨(R Z508 u76 76),Z3716,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1408,Z4891,Z1408,Z1408⟩,⟨Z2199,(R Z5526 u87 87),Z2199,Z2199⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6608,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z3975 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z4972 u12 12) u76 76) u87 87),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),(R Z5823 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3032,Z6831,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u128 Z3302 128),Z7542,(R Z190 u67 67)⟩,⟨(R u93 Z1088 93),Z4322,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u98 Z1846 98),Z5100,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2511 113),Z6170,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z3498,Z353,Z353⟩,⟨Z1322,Z4781,Z1322,Z1322⟩,⟨Z2039,(R Z5339 u87 87),Z2039,Z2039⟩,⟨Z2678,Z6424,Z2678,Z2678⟩⟩,⟨⟨Z550,Z3759,Z550,Z550⟩,⟨(R Z1434 u12 12),(R (R Z4920 u12 12) u76 76),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2232,(R (R Z5565 u87 87) u103 103),Z2232,Z2232⟩,⟨Z2947,Z6640,Z2947,Z2947⟩⟩,⟨⟨Z920,(R (R Z4055 u12 12) u76 76),Z920,Z920⟩,⟨(R u29 Z1565 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),Z5978,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3051,Z6951,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3085 128),Z7165,(R u65 Z28 65)⟩,⟨(R Z986 u67 67),(R (R Z4085 u12 12) u76 76),(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5015 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2385 45),Z6030,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z267,Z3333,Z7712,Z267⟩,⟨(R u24 Z1151 24),Z4535,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z1873 45),Z5191,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6238,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3591,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1355,(R (R Z4818 u87 87) u103 103),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z5409,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2777,Z6522,Z2777,Z2777⟩⟩,⟨⟨Z715,Z3843,Z715,Z715⟩,⟨(R u29 Z1473 29),(R (R Z4942 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2265 u12 12),(R Z5664 u103 103),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2990,Z6690,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 (R u93 Z3141 93) 109),Z7268,(R u65 Z67 65)⟩,⟨Z1003,(R (R Z4117 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1782,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1782,Z1782⟩,⟨Z2446,Z6080,Z2446,Z2446⟩⟩,⟨⟨Z290,Z3395,Z7799,Z290⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4662,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1960,(R Z5269 u103 103),Z1960,Z1960⟩,⟨(R u113 Z2602 113),Z6350,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z476,Z3656,Z476,Z476⟩,⟨Z1386,Z4865,Z1386,Z1386⟩,⟨(R u98 Z2173 98),(R Z5486 u103 103),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2803,Z6586,Z2803,Z2803⟩⟩,⟨⟨(R u80 Z807 80),Z3877,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1495 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2293 u76 76),(R Z5767 u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3019,Z6795,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3237,Z7494,(R Z162 u12 12)⟩,⟨Z1035,Z4243,Z1035,Z1035⟩,⟨Z1825,(R Z5059 u87 87),Z1825,Z1825⟩,⟨(R u49 Z2493 49),Z6134,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z316,Z3456,Z7835,Z316⟩,⟨Z1278,(R (R (R Z4743 u12 12) u76 76) u103 103),Z1278,Z1278⟩,⟨Z2001,Z5318,Z2001,Z2001⟩,⟨(R u56 Z2647 56),Z6386,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z512,Z3725,Z512,Z512⟩,⟨Z1412,(R (R Z4906 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2210,(R Z5531 u87 87),Z2210,Z2210⟩,⟨(R (R u56 Z2861 56) u64 64),Z6616,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z3994 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),(R (R (R Z4977 u12 12) u76 76) u87 87),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),Z5851,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3037,Z6849,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u128 (R Z3311 u120 120) 128),Z7580,(R u1 Z195 1)⟩,⟨(R u24 Z1108 24),Z4358,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1850,(R Z5112 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z6182,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z360,Z3505,Z360,Z360⟩,⟨Z1330,Z4786,Z1330,Z1330⟩,⟨Z2045,Z5347,Z2045,Z2045⟩,⟨(R u49 Z2682 49),Z6432,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z3763,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨Z1440,(R (R Z4924 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2237,(R Z5578 u87 87),Z2237,Z2237⟩,⟨Z2959,Z6648,Z2959,Z2959⟩⟩,⟨⟨Z926,(R (R Z4062 u12 12) u76 76),Z926,Z926⟩,⟨(R u29 Z1569 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2337 45),Z5988,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3056,Z7029,Z3056,Z3056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3067,Z7099,(R u1 Z7 1)⟩,⟨Z933,(R (R Z4069 u12 12) u76 76),Z933,Z933⟩,⟨(R u93 Z1592 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2358 109),Z6002,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u128 (R Z3316 u120 120) 128),Z7605,(R u65 Z233 65)⟩,⟨Z1131,(R Z4415 u87 87),Z1131,Z1131⟩,⟨(R u98 Z1855 98),(R Z5157 u103 103),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u49 Z2524 49),Z6200,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3564,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1342,Z4796,Z1342,Z1342⟩,⟨Z2067,Z5358,Z2067,Z2067⟩,⟨(R u113 Z2720 113),Z6442,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3773,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1448,(R (R Z4930 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2242,Z5592,Z2242,Z2242⟩,⟨Z2975,Z6662,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3090 128),Z7186,(R u1 Z36 1)⟩,⟨Z992,(R (R (R Z4091 u12 12) u76 76) u103 103),Z992,Z992⟩,⟨(R u98 Z1753 98),(R (R Z5022 u12 12) u76 76),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u45 Z2396 45),Z6048,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z276,Z3351,Z7721,Z276⟩,⟨Z1160,Z4583,Z1160,Z1160⟩,⟨(R u109 Z1917 109),Z5209,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2575,Z6258,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z420 1),Z3615,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,Z4828,Z1360,Z1360⟩,⟨(R u109 Z2128 109),(R Z5421 u87 87),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2782 u120 120),Z6571,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z748 u16 16),Z3855,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z4947 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,Z5691,Z2270,Z2270⟩,⟨Z2996,Z6713,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3179 u64 64),Z7312,(R u1 Z89 1)⟩,⟨(R u24 Z1008 24),Z4151,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1789,(R (R Z5042 u12 12) u76 76),Z1789,Z1789⟩,⟨(R (R Z2460 u16 16) u64 64),Z6090,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z295,Z3417,Z7805,Z295⟩,⟨(R u24 Z1213 24),Z4722,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1966,(R Z5286 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2613 113),Z6368,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,Z3680,Z495,Z495⟩,⟨Z1400,Z4875,Z1400,Z1400⟩,⟨(R u98 Z2180 98),(R Z5510 u87 87),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z6592,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z818 80),Z3882,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1501 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),(R Z5793 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3024,Z6807,Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3263,Z7515,(R Z167 u12 12)⟩,⟨(R Z1040 u88 88),Z4262,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1836,Z5072,Z1836,Z1836⟩,⟨(R u49 Z2502 49),Z6146,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z323,Z3464,Z323,Z323⟩,⟨(R u93 Z1293 93),(R (R Z4749 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2032,(R Z5328 u87 87),Z2032,Z2032⟩,⟨Z2668,Z6396,Z2668,Z2668⟩⟩,⟨⟨Z530,Z3733,Z530,Z530⟩,⟨Z1418,(R (R Z4912 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2222,(R Z5541 u87 87),Z2222,Z2222⟩,⟨(R u113 Z2927 113),Z6630,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z883,Z4023,Z883,Z883⟩,⟨(R u93 Z1536 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2325 109),Z5958,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3044,Z6863,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3077 u64 64),Z7145,(R u1 Z12 1)⟩,⟨Z953,(R (R Z4074 u12 12) u76 76),Z953,Z953⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5005 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2362 109),Z6010,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z249,Z3320,Z7625,Z249⟩,⟨(R Z1142 u88 88),Z4462,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z1859 98),(R Z5165 u103 103),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2531 49),Z6210,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z383,Z3579,Z383,Z383⟩,⟨Z1347,Z4802,Z1347,Z1347⟩,⟨(R Z2078 u103 103),(R Z5374 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u56 Z2748 56),Z6502,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3797,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1457,(R (R Z4935 u12 12) u76 76),Z1457,Z1457⟩,⟨Z2248,Z5614,Z2248,Z2248⟩,⟨Z2982,Z6676,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3095 128),Z7219,(R u1 Z41 1)⟩,⟨(R u24 Z996 24),(R (R Z4099 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5027 u12 12) u76 76),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u109 Z2411 109),Z6060,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z283,Z3359,Z7770,Z283⟩,⟨Z1174,Z4615,Z1174,Z1174⟩,⟨(R Z1945 u34 34),(R (R Z5227 u87 87) u103 103),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u49 Z2579 49),Z6268,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3642,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z4849,Z1369,Z1369⟩,⟨Z2152,Z5433,Z2152,Z2152⟩,⟨(R Z2786 u120 120),Z6575,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 Z757 80),Z3861,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1488 93),(R (R (R Z4952 u12 12) u76 76) u87 87),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2276,(R Z5717 u103 103),Z2276,Z2276⟩,⟨Z3002,Z6740,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3198 128),Z7324,(R u1 Z99 1)⟩,⟨Z1019,Z4187,Z1019,Z1019⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z5048 u12 12) u76 76),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6104,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z299,Z3427,Z7812,Z299⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z4736 u12 12) u76 76),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1974,Z5302,Z1974,Z1974⟩,⟨(R u113 Z2617 113),Z6372,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z505,Z3708,Z505,Z505⟩,⟨Z1404,(R Z4882 u103 103),Z1404,Z1404⟩,⟨Z2191,(R Z5522 u87 87),Z2191,Z2191⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6603,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z3886,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z4969 u12 12) u76 76) u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),(R Z5820 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3029,Z6812,Z3029,Z3029⟩⟩⟩,⟨⟨⟨Z186,(R u128 Z3296 128),Z7539,Z186⟩,⟨Z1065,Z4310,Z1065,Z1065⟩,⟨(R Z1840 u34 34),Z5087,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2507 113),Z6156,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u87 87) u103 103),Z3489,(R (R (R Z349 u67 67) u87 87) u103 103),(R (R (R Z349 u67 67) u87 87) u103 103)⟩,⟨Z1311,(R Z4770 u87 87),Z1311,Z1311⟩,⟨(R u56 Z2036 56),(R Z5335 u87 87),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z2675 u120 120),Z6416,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z535 u12 12),Z3741,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1426,(R (R Z4916 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2229,(R (R Z5560 u87 87) u103 103),Z2229,Z2229⟩,⟨(R u113 Z2939 113),Z6636,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z906,(R (R Z4050 u12 12) u76 76),Z906,Z906⟩,⟨(R u29 Z1556 29),(R (R Z4988 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2330 45),Z5968,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3048,Z6893,Z3048,Z3048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3082,Z7149,(R u65 Z20 65)⟩,⟨Z971,(R (R Z4079 u12 12) u76 76),Z971,Z971⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5010 u12 12) u76 76),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2381,Z6018,Z2381,Z2381⟩⟩,⟨⟨Z262,Z3325,Z7708,Z262⟩,⟨Z1146,(R Z4523 u103 103),Z1146,Z1146⟩,⟨Z1864,Z5177,Z1864,Z1864⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6220,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3586,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1351,(R Z4815 u87 87),Z1351,Z1351⟩,⟨Z2083,Z5381,Z2083,Z2083⟩,⟨Z2768,Z6514,Z2768,Z2768⟩⟩,⟨⟨(R Z695 u16 16),Z3829,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1465 u76 76),(R (R Z4939 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2256,(R Z5630 u103 103),Z2256,Z2256⟩,⟨Z2987,Z6682,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3102,Z7242,(R u65 Z64 65)⟩,⟨(R u24 Z1000 24),(R (R Z4111 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u109 Z2424 109),Z6074,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z287,Z3382,Z7789,Z287⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4643 u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1953,Z5238,Z1953,Z1953⟩,⟨(R u49 Z2589 49),Z6280,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3649,Z459,Z459⟩,⟨Z1381,Z4859,Z1381,Z1381⟩,⟨(R u98 Z2164 98),Z5457,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u56 Z2795 56),Z6580,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z776,Z3874,Z776,Z776⟩,⟨(R u93 Z1492 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2290 u76 76),Z5736,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3011,Z6766,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3233 u64 64),Z7390,(R u1 Z103 1)⟩,⟨Z1029,Z4219,Z1029,Z1029⟩,⟨Z1818,(R (R Z5055 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6120,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z310,Z3452,Z7825,Z310⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z4740 u12 12) u76 76),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1996,Z5314,Z1996,Z1996⟩,⟨Z2644,Z6380,Z2644,Z2644⟩⟩,⟨⟨(R Z509 u76 76),Z3718,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1409,Z4902,Z1409,Z1409⟩,⟨Z2203,(R Z5527 u87 87),Z2203,Z2203⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6610,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3983,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),(R (R (R Z4973 u12 12) u76 76) u87 87),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),(R Z5826 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3033,Z6832,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),(R u128 Z3303 128),Z7543,(R (R Z191 u67 67) u76 76)⟩,⟨(R Z1091 u87 87),(R Z4338 u103 103),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u98 Z1847 98),(R Z5103 u87 87),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2512 113),Z6172,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z354,Z3500,Z354,Z354⟩,⟨Z1323,Z4783,Z1323,Z1323⟩,⟨(R u56 Z2040 56),Z5340,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z2679 u120 120),Z6426,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z551,Z3760,Z551,Z551⟩,⟨(R Z1437 u12 12),(R (R Z4921 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2233,(R Z5569 u87 87),Z2233,Z2233⟩,⟨Z2952,Z6643,Z2952,Z2952⟩⟩,⟨⟨Z921,(R (R Z4057 u12 12) u76 76),Z921,Z921⟩,⟨(R u29 Z1566 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z5979,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3052,Z6984,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3086,Z7174,(R u65 Z29 65)⟩,⟨(R (R Z988 u67 67) u87 87),(R (R Z4086 u12 12) u76 76),(R (R Z988 u67 67) u87 87),(R (R Z988 u67 67) u87 87)⟩,⟨(R u98 Z1749 98),(R (R Z5016 u12 12) u76 76),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u45 Z2386 45),Z6034,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z268,Z3335,Z7715,Z268⟩,⟨(R u24 Z1154 24),Z4543,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z1880 45),(R Z5194 u87 87),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2555 113),Z6240,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3593,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1356,(R Z4819 u87 87),Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z5415,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2778,Z6524,Z2778,Z2778⟩⟩,⟨⟨Z722,Z3845,Z722,Z722⟩,⟨(R u29 Z1475 29),(R (R Z4943 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2266 u12 12),Z5669,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2991,Z6692,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u109 (R u93 Z3147 93) 109),Z7269,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1004,(R (R Z4118 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1783,(R (R Z5036 u12 12) u76 76),Z1783,Z1783⟩,⟨(R Z2456 u64 64),Z6082,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z291,Z3405,Z7800,Z291⟩,⟨(R u24 Z1209 24),Z4666,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u98 Z1961 98),(R Z5277 u103 103),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2603 113),Z6352,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z478,Z3671,Z478,Z478⟩,⟨Z1392,(R Z4868 u103 103),Z1392,Z1392⟩,⟨(R u98 Z2176 98),(R Z5487 u103 103),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2807,Z6587,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z811 80),Z3878,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1496 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2294 u76 76),Z5776,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3020,Z6798,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u128 Z3242 128),Z7495,(R Z163 u12 12)⟩,⟨(R Z1036 u88 88),Z4247,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1826,(R Z5065 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2494 49),Z6136,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z317,Z3458,Z7840,Z317⟩,⟨(R u93 Z1281 93),(R (R Z4744 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2002,Z5321,Z2002,Z2002⟩,⟨Z2652,Z6388,Z2652,Z2652⟩⟩,⟨⟨Z524,Z3726,Z524,Z524⟩,⟨Z1413,(R (R (R Z4907 u12 12) u76 76) u87 87),Z1413,Z1413⟩,⟨Z2211,(R Z5533 u87 87),Z2211,Z2211⟩,⟨Z2893,Z6618,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4007,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R (R (R Z4978 u12 12) u76 76) u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),Z5852,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3038,Z6850,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u128 (R Z3312 u120 120) 128),Z7581,(R u65 Z221 65)⟩,⟨(R u24 Z1111 24),Z4362,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1851,(R Z5114 u87 87),Z1851,Z1851⟩,⟨(R u113 Z2519 113),Z6184,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3506,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1333,Z4788,Z1333,Z1333⟩,⟨(R u56 Z2046 56),Z5349,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2708 113),Z6434,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z3764,(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨Z1441,(R (R Z4926 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2238,(R Z5585 u87 87),Z2238,Z2238⟩,⟨Z2962,Z6654,Z2962,Z2962⟩⟩,⟨⟨Z927,(R (R Z4063 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1580 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2338 45),Z5994,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3060,Z7045,Z3060,Z3060⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37850 ok37850)
