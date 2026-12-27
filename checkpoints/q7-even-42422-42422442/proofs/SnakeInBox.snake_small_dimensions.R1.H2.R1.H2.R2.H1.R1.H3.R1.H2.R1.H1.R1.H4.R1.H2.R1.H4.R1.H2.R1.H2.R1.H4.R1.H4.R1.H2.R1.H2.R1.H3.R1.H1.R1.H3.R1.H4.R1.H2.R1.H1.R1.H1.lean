import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s27458 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391829) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 1008923975214694486) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874296258696) (lf 7527091336166825705524) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 14496235547) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 10940039198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 11677581358) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573217428) (lf 9372081008709192351820) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986896979) (lf 118757188632596) (lf 7986896979) (lf 7986896979))) (node (node (lf 100615985488019) (lf 131954482839580) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 138553498501216) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 1130485979371716622) (lf 2056395) (lf 2056395)) (lf 1908953)) (node (node (lf 352291) (lf 1135006070465912884) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 9297942734051098345516) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 11007123492) (lf 1892547) (lf 1892547)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 138554572824700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 131953475567668) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 1130522267014070342) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7527046286980775231620) (lf 13087801408) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025196665124454420) (lf 139650057355316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 1130481580922486792) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662549) (lf 7969822193439333613606) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825393673) (lf 918821190502998046) (lf 3825393673) (lf 3825393673)) (node (lf 94905178124558540946620442) (lf 9371729701549977747484) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 1130531059349127182) (lf 15101304989) (lf 15101304989)) (lf 114852565098911132447113276)) (node (node (lf 125906229436549) (lf 900825483422752832) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581247) (lf 7527172396562072010796) (lf 1581247) (lf 1581247)) (node (lf 15638241445) (lf 16845684774) (lf 15638241445) (lf 15638241445)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 138548935098396) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 918839882334961728) (lf 1712209) (lf 1712209)) (node (lf 69826438324271) (lf 1044953871208480856) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 16107700288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 1130531058946473992) (lf 5973401673) (lf 5973401673)) (node (lf 69826975162455) (lf 114361557975096) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269899) (lf 918828887084204067) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 1135039057962696732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6375989279) (lf 1130522263658627092) (lf 6375989279) (lf 6375989279)) (lf 17114603713)) (node (node (lf 127005875364007) (lf 109956397858883) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 7527082325669036064814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 11812429872) (lf 16040927463) (lf 16040927463)) (lf 3326259))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 98967589650476) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 1135017065582280776) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 7674521149379438624776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670533) (lf 810737553593761820) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 14227767374) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 10403020812) (lf 761883) (lf 761883)) (node (lf 140204310192311) (lf 7969930297422576746566) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12819095703) (lf 1144009973803499566) (lf 12819095703) (lf 12819095703)) (node (lf 12684992669) (lf 7896125284738862252062) (lf 12684992669) (lf 12684992669)) (node (lf 1843421) (lf 1130512368188047382) (lf 1843421) (lf 1843421)) (lf 3227907)) (node (node (lf 12416491657) (lf 117660831105102) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964745) (lf 918829986730311726) (lf 48933166964745) (lf 48933166964745)) (node (lf 197919140266056) (lf 16845832248) (lf 197919140266056) (lf 197919140266056)) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 1135024764781297750) (lf 11745452171) (lf 11745452171)) (node (lf 99740291179273090748661770) (lf 9371765743541136310324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478797) (lf 16846225512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9887797112474035109892) (lf 13087637548) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308936883) (lf 16107552814) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269854716052) (lf 138554572243022) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16577880275) (lf 7969741119849947774998) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 1144003926019784732) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526453) (lf 139654889193596) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 1130494775464869902) (lf 6510321749) (lf 6510321749)) (lf 1108019664322756792)) (node (node (lf 1400995) (lf 864791194952532022) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 1080962878158569516) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 1130522264732368932) (lf 1925283) (lf 1925283)) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1144052852273938499) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990906280989769868) (lf 7822320307239519846454) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507057627309) (lf 1130534361642156102) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593105863866925062) (lf 13691543628) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702322573477) (lf 116560447045686) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 1130500272620437512) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549845) (lf 118758396592166) (lf 16980549845) (lf 16980549845))) (node (node (lf 5972860937) (lf 131952335372318) (lf 5972860937) (lf 5972860937)) (node (lf 1548443) (lf 7527136358968959959068) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 1107970730014720014) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902529118)) (node (node (lf 56628540203047) (lf 1008911880586788928) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581233) (lf 9371846803936382615596) (lf 1581233) (lf 1581233)) (node (lf 1099008067021611172) (lf 1130517866820010022) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3228021) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 98966650126366) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 9371864829330008408128) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503516619794991923246) (lf 1130537661385048152) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 1966115) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 116561655005256) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288969) (lf 1107970729612066824) (lf 6510288969) (lf 6510288969)) (node (lf 13798732086116386390070) (lf 114362497499206) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10478164998020038606860) (lf 131954482970668) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 6641611579735509680158) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 1130537656821645332) (lf 14967038111) (lf 14967038111)) (lf 16980517089)) (node (node (lf 12416508069) (lf 131954818703432) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520135) (lf 7379517380278345973806) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577847527) (lf 936845489918836784) (lf 16577847527) (lf 16577847527)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 11879702701) (lf 11543363628) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 9372081006510169096264) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 114358336749576) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954848892909928580) (lf 864780749122306076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 16912449614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 936833944040112140) (lf 1827037) (lf 1827037)) (node (lf 16577896681) (lf 8707836094666878156880) (lf 16577896681) (lf 16577896681))) (node (node (lf 12953313437) (lf 900818886352986164) (lf 12953313437) (lf 12953313437)) (node (lf 4362592311) (lf 1134993975838097438) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1130522263792844822) (lf 843877) (lf 843877)) (lf 3514795)) (node (node (lf 15637815433) (lf 138546787237955) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874249) (lf 9298077843139431333934) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 1130517868027969592) (lf 1908967) (lf 1908967)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1144031966183538774) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 1080973873811882036) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 16846274670) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 12080021539) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 105565196386356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 1144046260975550548) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 7969930271034297679894) (lf 2007157) (lf 2007157))) (node (node (lf 963857191810515078) (lf 878296495940796446) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516157) (lf 9371657643955939688476) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 1130504671069667342) (lf 6241820749) (lf 6241820749)) (lf 2072827)) (node (node (lf 10773348927598900822020) (lf 1008906383028650038) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581121) (lf 7379517379178834346028) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1071946881670430756) (lf 1876069) (lf 1876069)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 100066027552796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472298815628) (lf 7896125297933001785398) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127393965) (lf 972891874627551259) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86871016292486) (lf 1335374) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025301) (lf 138550679928886) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 10402988040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443416757) (lf 9076626843361478115376) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261056275651919880) (lf 1135014319085289502) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564827) (lf 9371810766343270563868) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 747682760227078164) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054)) (node (node (lf 10847144912192639614982) (lf 131954483134528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 1080976072298299436) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1130533259983028262) (lf 7047274567) (lf 7047274567)) (lf 3326247))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 10603839518) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178579145) (lf 9298113881832055013440) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485231) (lf 1108013062084804712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3557007381) (lf 16912769148) (lf 3557007381) (lf 3557007381)) (node (lf 65424633258007) (lf 139651399532616) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101272279) (lf 698139315498287116) (lf 15101272279) (lf 15101272279)) (node (lf 16577880247) (lf 135253218738246) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684861581) (lf 900815587817930787) (lf 12684861581) (lf 12684861581)) (node (lf 4094009373) (lf 9297942726354516951070) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 1130494776001740822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1974465)) (node (node (lf 11879637129) (lf 112155421147203) (lf 11879637129) (lf 11879637129)) (node (lf 1035937878814244998) (lf 7896026214343152943150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 1044931880975925296) (lf 16577781927) (lf 16577781927)) (lf 3391803))) (node (node (node (lf 13490004103) (lf 3441023) (lf 13490004103) (lf 13490004103)) (node (lf 16174686383) (lf 16107536428) (lf 16174686383) (lf 16174686383)) (node (lf 8929188018558074372242) (lf 7896161338824648720460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177937) (lf 7969930265536739541004) (lf 16175177937) (lf 16175177937))) (node (node (lf 1237015) (lf 918823944650850332) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 16107864148) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 1071941932861472780) (lf 1810587) (lf 1810587)) (lf 2023641)) (node (node (lf 12886196380) (lf 954862082686738484) (lf 12886196380) (lf 12886196380)) (node (lf 4228309039) (lf 1135039058096914462) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1130534358420930582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 1044931881714614408) (lf 1008922877850550356) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912455614601) (lf 1144009971320078382) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145161) (lf 1130534360702631992) (lf 16175145161) (lf 16175145161)) (lf 3391821)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1135030259721961539) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 7896125296833490157620) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507057873069) (lf 16846340214) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552966797) (lf 12215148598) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 117659824472116) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 138004682096667) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 118758262374436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551422750854) (lf 864780749256523806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 7527055294175667142684) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 1130512367651176462) (lf 6241755165) (lf 6241755165)) (lf 2072701)) (node (node (lf 12148056197) (lf 1144014371850010678) (lf 12148056197) (lf 12148056197)) (node (lf 1441187619047702576) (lf 864785691690139692) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 792724804284579878) (lf 7852630117) (lf 7852630117)) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060967) (lf 116558702215196) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197523471) (lf 1135039059707527222) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 1044949473161969744) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206178758790) (lf 14227767363) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 12885540928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 1130517864806744072) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298262528114529304756) (lf 8707800048277673082928) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 253979) (lf 878297596391964716) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 9371864809538799108124) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 9932333076) (lf 6510338079) (lf 6510338079)) (lf 2089201)) (node (node (lf 12282290311) (lf 1144019869408149568) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 1135001672419491884) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1107976778201088038) (lf 7449927719) (lf 7449927719)) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 16107421726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131955422757064) (lf 9372081002112122585152) (lf 131955422757064) (lf 131955422757064)) (node (lf 1080995317913796782) (lf 1130537662861443182) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 123158993305676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905638600) (lf 1130494775330652172) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16577781975) (lf 135253889826896) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960965571011592206) (lf 918829992434565166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 1080963976730689566) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323098192) (lf 10066550806) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162371)) (node (node (lf 15637733513) (lf 131955086876748) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852103) (lf 7527136368864564609070) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 1130537658700693552) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375425))) (node (node (node (lf 9597722763) (lf 1597475) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607917) (lf 100067235512366) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544200349672429731860) (lf 9298122895628379537484) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16174948529) (lf 7969669061156398088212) (lf 16174948529) (lf 16174948529))) (node (node (lf 30238650327059) (lf 963856087936163868) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543157) (lf 16107880534) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 1107970729880502284) (lf 1826971) (lf 1826971)) (lf 2007273)) (node (node (lf 15033958558) (lf 131953476263988) (lf 15033958558) (lf 15033958558)) (node (lf 8523341871) (lf 6715398563727063498796) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 1130494776941264932) (lf 1876163) (lf 1876163)) (lf 3195149)) (node (node (lf 1400875) (lf 1135023662652096579) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 1135039059170656302) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 13288824902) (lf 7449976939) (lf 7449976939)) (lf 3457359))))) (node (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 1008923977362178134) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874766045320) (lf 7896026217641687826484) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040943787) (lf 14496784472) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 10603749406) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 116559910174766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 131955623100494) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 7969930269934786052116) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532435) (lf 1134996726765027356) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 139653010145376) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 738675560569667598) (lf 1663131) (lf 1663131)) (lf 1908921)) (node (node (lf 417827) (lf 1135014320561684532) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 9371729710346070769708) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 16845668388) (lf 1892515) (lf 1892515)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 139654084190334) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 1135039059573309492) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 1044943975603830854) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 1130493675550572552) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662517) (lf 8560118003799113007142) (lf 16443662517) (lf 16443662517))) (node (node (lf 5972877321) (lf 954849988058832926) (lf 5972877321) (lf 5972877321)) (node (lf 1564861) (lf 7527082315773431414812) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1071941932995690510) (lf 14832804045) (lf 14832804045)) (lf 16980549869)) (node (node (lf 8412526040113556504708) (lf 954868685058244672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581245) (lf 900814488709169196) (lf 1581245) (lf 1581245)) (node (lf 16443613413) (lf 891803996086911014) (lf 16443613413) (lf 16443613413)) (lf 3260709))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 139648446742556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 7822338327135587500096) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 1130531064315183192) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 138551351017536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 1130533257969762312) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975162423) (lf 118759604551736) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1286173) (lf 94568939372588) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 1144046257217454108) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 1130531059751780372) (lf 8523603999) (lf 8523603999)) (lf 2072817)) (node (node (lf 127005338427527) (lf 954873085252239432) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821735768159698950) (lf 1080962878292787246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 16845766704) (lf 16577798375) (lf 16577798375)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 1369129474381430828) (lf 100067101294636) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 1144024264971239496) (lf 5839167571) (lf 5839167571)) (node (lf 16175194349) (lf 7674638242969750470664) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136348821) (lf 810733699330375708) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 14362001486) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 16845471756) (lf 778323) (lf 778323)) (node (lf 135805189939383) (lf 9002983994349209714758) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14966579351) (lf 819754099167117364) (lf 14966579351) (lf 14966579351)) (node (lf 16980091053) (lf 9298077834343338311710) (lf 16980091053) (lf 16980091053)) (node (lf 15101272273) (lf 936833944711200790) (lf 15101272273) (lf 15101272273)) (lf 3293443)) (node (node (lf 15637880997) (lf 16106766403) (lf 15637880997) (lf 15637880997)) (node (lf 57729259986953) (lf 7822338317239982850094) (lf 57729259986953) (lf 57729259986953)) (node (lf 197919140249672) (lf 891813891691561016) (lf 197919140249672) (lf 197919140249672)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 1135024762163740739) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 7379562419573154644020) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 15838961772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887797121270128132100) (lf 11677319203) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 138550143057966) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 139654083887182) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 7674674279463350894614) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782210711) (lf 1144000075715338268) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 7526983236581629083676) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 792718756098211854) (lf 6510321741) (lf 6510321741)) (lf 2056315)) (node (node (lf 1466531) (lf 864791188510081078) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 9297969755648862617644) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 1130531060825522212) (lf 1990851) (lf 1990851)) (lf 3440925))) (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1144052856904466556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697804) (lf 1080973873946099766) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104127590605) (lf 1098987171132375110) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911371) (lf 13690830915) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 117659958689846) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 828747552714588168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 7969885243834116915238) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155861) (lf 131951999082526) (lf 5973155861) (lf 5973155861)) (node (lf 2056381) (lf 864776895597117468) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 1130538755930636302) (lf 14832738461) (lf 14832738461)) (lf 14093884496544902398014)) (node (node (lf 10846928735012479320070) (lf 1008911876090257472) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1597507) (lf 918828887218683948) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1130522264866586662) (lf 1892455) (lf 1892455)) (lf 3227943))) (node (node (node (lf 1543626759) (lf 3277173) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 105563719991326) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632502292552) (lf 131954280874048) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507192090799) (lf 1130538760896692312) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 1966243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 117661166649416) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509781) (lf 1130538755527983112) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798700558169410289718) (lf 118760544075846) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 85837127663780156267462668) (lf 1135001675037114412) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 783713201815928862) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 738675561106538518) (lf 17114587295) (lf 17114587295)) (lf 16980517057)) (node (node (lf 11208532105) (lf 1135017065582231619) (lf 11208532105) (lf 11208532105)) (node (lf 127008023044231) (lf 7527091332868290822190) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 1130517867491098672) (lf 16040911047) (lf 16040911047)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 131955086180428) (lf 14295916691) (lf 14295916691)) (node (lf 16175194321) (lf 118756383326216) (lf 16175194321) (lf 16175194321))) (node (node (lf 954862087519248530) (lf 864776894858919964) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 17046683726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 972862741059141644) (lf 1810643) (lf 1810643)) (node (lf 16577896665) (lf 8781623070961850581072) (lf 16577896665) (lf 16577896665))) (node (node (lf 15100797085) (lf 918833285130780707) (lf 15100797085) (lf 15100797085)) (node (lf 4362592303) (lf 1080980469405351966) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 1044920335768289302) (lf 827459) (lf 827459)) (lf 3547567)) (node (node (lf 15637880969) (lf 139651063988302) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745161) (lf 9371864819434403758126) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 1130522266074546232) (lf 15638257865) (lf 15638257865)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 131956429054048) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 9298059832039456702516) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 16375832692) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 95118293049477) (lf 12080930868) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 9372081013107238862932) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 9002983967960930648086) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 963870386419851410) (lf 810734798842003486) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499763) (lf 7084324429206577840156) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 10403037198) (lf 8389369941) (lf 8389369941)) (lf 2089211)) (node (node (lf 12148121765) (lf 131954483052598) (lf 12148121765) (lf 12148121765)) (node (lf 11806208975238779568176) (lf 7527091331768779194412) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 1130534359360454692) (lf 7315726437) (lf 7315726437)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 105563585773596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028331806791) (lf 9298077847537477845046) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368016167116) (lf 972891879123910736) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95667109314694) (lf 639043) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915996881045) (lf 139650191573046) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 16845438984) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 7674737344151785357360) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1261056277933637652) (lf 1144003926154002462) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2056383) (lf 9298059818845317169180) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130494775867523092) (lf 6510338135) (lf 6510338135)) (lf 2089213)) (node (node (lf 12282355879) (lf 1135012670153392192) (lf 12282355879) (lf 12282355879)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535)) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3277175) (lf 4764917767) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 116558836432926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 9371900858127027437632) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 1130538761970434152) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704491029) (lf 16912449603) (lf 5704491029) (lf 5704491029)) (node (lf 65425170161703) (lf 13690847308) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384969) (lf 698140415009931276) (lf 14564384969) (lf 14564384969)) (node (lf 17114783975) (lf 118761215164496) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832345229) (lf 900815593925050414) (lf 14832345229) (lf 14832345229)) (node (lf 8389107757) (lf 7527082316872943042590) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 792718756635082774) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1843393)) (node (node (lf 15637815463) (lf 112163272900684) (lf 15637815463) (lf 15637815463)) (node (lf 8486466154191170060422) (lf 1080963977804431406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 1130531061630828592) (lf 15503777959) (lf 15503777959)) (lf 3473723))) (node (node (node (lf 13490004101) (lf 3473791) (lf 13490004101) (lf 13490004101)) (node (lf 132504104607919) (lf 138550008840236) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 1080980472492359756) (lf 1744981) (lf 1744981)) (node (lf 16175177905) (lf 7674638246268285353998) (lf 16175177905) (lf 16175177905))) (node (node (lf 3691241495) (lf 85767142006812) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558581) (lf 138552693194836) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1130534357749841932) (lf 1827027) (lf 1827027)) (lf 2023609)) (node (node (lf 15033680028) (lf 963869287243235380) (lf 15033680028) (lf 15033680028)) (node (lf 4228309023) (lf 1144046257351671838) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 1107970730551590934) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 1044936279761125512) (lf 131955623100483) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119310502125705) (lf 1080980470479093806) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974505) (lf 1130537659237564472) (lf 1974505) (lf 1974505)) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 1144037461594194016) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 1080976072835170356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 936857584546742342) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774704907278172292) (lf 12214362166) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 123157382692916) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 138005084799003) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798452) (lf 6789194543922755797030) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1543675913) (lf 864777994370547742) (lf 1543675913) (lf 1543675913)) (node (lf 516139) (lf 7822203199355556839452) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 936833944174329870) (lf 8389369885) (lf 8389369885)) (lf 14020088513050675347548)) (node (node (lf 15369412773) (lf 1144014369366499382) (lf 15369412773) (lf 15369412773)) (node (lf 1441187619047669808) (lf 7822284272944942678060) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693605) (lf 1130500274633703462) (lf 7315693605) (lf 7315693605)) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 61026184060943) (lf 117658213859356) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465414) (lf 900825483825446976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007367613317292) (lf 1130531063778312272) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 116561118134336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 972862740790706184) (lf 5973401685) (lf 5973401685)) (node (lf 2023543) (lf 8781587024572645507120) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 864785690750451747) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 131951864954908) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 10403086356) (lf 8523604055) (lf 8523604055)) (lf 2089185)) (node (node (lf 15503646887) (lf 1144019866924638272) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 9298113870836938735660) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 1130538757541249062) (lf 7986798663) (lf 7986798663)) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 138549069316126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131956429430988) (lf 918844280381472840) (lf 131956429430988) (lf 131956429430988)) (node (lf 1144046262788374702) (lf 1108016360619688046) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525670547) (lf 17047249022) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 16107798604) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 792718755963994124) (lf 778333) (lf 778333)) (node (lf 16577781943) (lf 127557845188696) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399830) (lf 107214061289518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 9297978755151535980574) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 10403102742) (lf 15101321425) (lf 15101321425)) (lf 3187075)) (node (node (lf 12416589989) (lf 131955086164035) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 1080969475362652206) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266084) (lf 1107982275759226928) (lf 197919140266084) (lf 197919140266084)) (lf 3408193))) (node (node (node (lf 13624254603) (lf 10940022812) (lf 13624254603) (lf 13624254603)) (node (lf 16174817457) (lf 105564793733166) (lf 16174817457) (lf 16174817457)) (node (lf 102762974726248130400632852) (lf 9371909871923351961676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 9002686729286012026900) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 30238650327047) (lf 1008892084880957468) (lf 30238650327047) (lf 30238650327047)) (node (lf 1405158271937331252) (lf 138552827412566) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1728715) (lf 698139315632504846) (lf 1728715) (lf 1728715)) (lf 2007257)) (node (node (lf 15033958556) (lf 131953475477556) (lf 15033958556) (lf 15033958556)) (node (lf 8523341855) (lf 7379481350381815316524) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 1130500274499485732) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 3154485291) (lf 1135023667417153620) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 1144046258425413678) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 16845946950) (lf 16040960235) (lf 16040960235)) (lf 3244369))))) (node (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 11611234443) (lf 131955757334595) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1080963978207084596) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 16846094424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888523) (lf 13087522846) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282405043) (lf 117659421818926) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070630109332) (lf 1135023662652096590) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662547) (lf 9002983966861419020308) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145171) (lf 1134992876326379548) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 16913399932) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956932425629850) (lf 1130493675953225742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1777849)) (node (node (lf 1351843) (lf 1144013272338382900) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 891802896575283236) (lf 1990891) (lf 1990891)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 139654083887171) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 7527136373262611120182) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 1130531063107223622) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863667727) (lf 13422362691) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740181) (lf 112162400469046) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 747682759421771784) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 108862791794726) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5973155863) (lf 1008893184392585246) (lf 5973155863) (lf 5973155863)) (node (lf 1548467) (lf 7379517370382741323804) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 1130534357884059662) (lf 16980353237) (lf 16980353237)) (lf 9335178535360133824700)) (node (node (lf 1368103) (lf 954868679756505152) (lf 1368103) (lf 1368103)) (node (lf 12953526449) (lf 1080973873275011116) (lf 12953526449) (lf 12953526449)) (node (lf 15906676901) (lf 1130512369261789222) (lf 15906676901) (lf 15906676901)) (lf 3309861))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221931) (lf 94568603549726) (lf 131403519221931) (lf 131403519221931)) (node (lf 53331750412365) (lf 1080976073640476736) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291503) (lf 1071975468972752984) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 139650862661696) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 1130534357481406472) (lf 6510288981) (lf 6510288981)) (node (lf 69826975031351) (lf 7969930289725995352120) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164980977407000588) (lf 107213927071788) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 7527046288075924013086) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1071941933398343700) (lf 15101321431) (lf 15101321431)) (lf 2072801)) (node (node (lf 8486322024707295297670) (lf 963880284506996808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 9297969756748374245422) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 891809493645049904) (lf 15638257863) (lf 15638257863)) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 167129056133164) (lf 105564659515436) (lf 167129056133164) (lf 167129056133164)) (node (lf 5839151123) (lf 9371900862525073948744) (lf 5839151123) (lf 5839151123)) (node (lf 132507192107217) (lf 7674674271766769500168) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136283269) (lf 819744752848519196) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 15033172046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 891797947766325260) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 9076770970644182138950) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12819095695) (lf 864790095440904244) (lf 12819095695) (lf 12819095695)) (node (lf 16980091037) (lf 9371864810638310735902) (lf 16980091037) (lf 16980091037)) (node (lf 1843417) (lf 1130517865746268182) (lf 1843417) (lf 1843417)) (lf 3416479)) (node (node (lf 15637717129) (lf 16107724878) (lf 15637717129) (lf 15637717129)) (node (lf 57730333810761) (lf 7896125293534955274286) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404873) (lf 1130512370469748792) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (node (lf 15771984011) (lf 1135024766928781398) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 7527136372163099492404) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 16846258284) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95118293049483) (lf 11678277678) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 139649654702126) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 1144052852273938510) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 7969822184643240591382) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145159) (lf 1144021518205829148) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515701) (lf 1080950782456741916) (lf 1515701) (lf 1515701)) (node (lf 8389402717) (lf 1130500273023090702) (lf 8389402717) (lf 8389402717)) (lf 1024123)) (node (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 9371756731943835041836) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 1062939682415673380) (lf 1990819) (lf 1990819)) (lf 3473693))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 94568469331996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 9298059833138968330294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 1107994370387132486) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 13691805772) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 123157516910646) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 1130504670667014152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547861) (lf 7969930279830390702118) (lf 16443547861) (lf 16443547861))) (node (node (lf 5973155849) (lf 1134996726899245086) (lf 5973155849) (lf 5973155849)) (node (lf 1564851) (lf 7822284264148849655836) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 1130485979774369812) (lf 16980353181) (lf 16980353181)) (lf 14093884496544365527102)) (node (node (lf 10847144912193109418018) (lf 131954281570368) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 581699) (lf 7822338316140471222316) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1044926383417786406) (lf 7449944167) (lf 7449944167)) (lf 3260711))) (node (node (node (lf 2617368583) (lf 3162487) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 109961766567966) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513254010252525640) (lf 1135012667535769664) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 132507192058031) (lf 1071984265065775208) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 1966147) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 16107765832) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441764553) (lf 698136016963354636) (lf 119311441764553) (lf 119311441764553)) (node (lf 17114783987) (lf 127556637229126) (lf 17114783987) (lf 17114783987))) (node (node (lf 10537312397) (lf 819750800632234030) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 7822203200455068467230) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130493676490096662) (lf 1843297) (lf 1843297)) (lf 16980385985)) (node (node (lf 15637733541) (lf 1144024264971190339) (lf 15637733541) (lf 15637733541)) (node (lf 1035945575462789314) (lf 819750794927980590) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 972874286937866288) (lf 16040911015) (lf 16040911015)) (lf 3277113))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 132503030849709) (lf 117659287601196) (lf 132503030849709) (lf 132503030849709)) (node (lf 16309215443) (lf 1135019264605536332) (lf 16309215443) (lf 16309215443)) (node (lf 16175194289) (lf 127552476479496) (lf 16175194289) (lf 16175194289))) (node (node (lf 954862087049461892) (lf 878307490923020316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 117661971955796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1044920335097200652) (lf 1810635) (lf 1810635)) (lf 16577896633)) (node (node (lf 15101075615) (lf 918833285130903604) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 9298113863140357341214) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 1130531059885998102) (lf 843843) (lf 843843)) (lf 3383707)) (node (node (lf 828759099600830600) (lf 963886881576763476) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119311039013063) (lf 963865983540903982) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241481) (lf 1130531062167699512) (lf 15638241481) (lf 15638241481)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 131956429316192) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162573) (lf 9371846808334429126708) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 16846323828) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112710479093893) (lf 12080144436) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 12080234548) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1135039061855010902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415221) (lf 108862657576996) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 963870385950048390) (lf 819744752982736926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499739) (lf 7527046286976412385308) (lf 499739) (lf 499739)) (node (lf 6241820701) (lf 16845488142) (lf 6241820701) (lf 6241820701)) (lf 2056435)) (node (node (lf 11611185285) (lf 1135007172595253302) (lf 11611185285) (lf 11611185285)) (node (lf 11806208975238779568176) (lf 1080963977670213676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 1130537657895387172) (lf 7852597349) (lf 7852597349)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 109961632350236) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 9371864823832450269238) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167084) (lf 972891876976427088) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95668115988618) (lf 1597518) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702859460773) (lf 109964048269376) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 891797947497889800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 7969930285327948841008) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1261056277933637640) (lf 1144001175226966046) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1466539) (lf 7896125283639350624284) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 1130500273425743892) (lf 6510338127) (lf 6510338127)) (lf 17114833137)) (node (node (lf 11745419399) (lf 1135012667535679552) (lf 11745419399) (lf 11745419399)) (node (lf 1663171) (lf 9371864818334892130348) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 1130534359494672422) (lf 7986864231) (lf 7986864231)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 3342711) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 117658348077086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898653896) (lf 9371909865326282195008) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144046262788374758) (lf 1130537662727225452) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5704687637) (lf 16913031292) (lf 5704687637) (lf 5704687637)) (node (lf 65424633159703) (lf 116561923440716) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 738675560435449868) (lf 14564368585) (lf 14564368585)) (node (lf 17114783959) (lf 127557308317776) (lf 17114783959) (lf 17114783959))) (node (node (lf 8117414155484147122316) (lf 900815587818102830) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 9297969747952281223198) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 1130500273559961622) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16175079617)) (node (node (lf 12416508041) (lf 954875276826345539) (lf 12416508041) (lf 12416508041)) (node (lf 1035945575395639430) (lf 9297978763947629002798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 1071953478740197424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522875))) (node (node (node (lf 109960357789828) (lf 3506559) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953460909) (lf 139649520484396) (lf 12953460909) (lf 12953460909)) (node (lf 64327403610133) (lf 9298113888429124780108) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175145169) (lf 7969930266636251168782) (lf 16175145169) (lf 16175145169))) (node (node (lf 5838725143) (lf 954852741669879836) (lf 5838725143) (lf 5838725143)) (node (lf 3825655861) (lf 139652204838996) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 1098963530625744908) (lf 1827019) (lf 1827019)) (lf 16577798361)) (node (node (lf 123158188507292) (lf 1008905283517022260) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341879) (lf 9372080983420424912926) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 1130538756467507222) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 1044936280432230536) (lf 131955624009812) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128106595147913) (lf 9371900848231422787630) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 1130538758749208632) (lf 16175145161) (lf 16175145161)) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 1144037459110920259) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285802504204) (lf 9298077846437966217268) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127639725) (lf 1130517868967493702) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918820095354028164) (lf 12886237248) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93089501971846011145191444) (lf 16107601972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 138005219033115) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724904574675183108148) (lf 7674638259462424887334) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3825393685) (lf 900806791725080606) (lf 3825393685) (lf 3825393685)) (node (lf 516123) (lf 1080959578549895196) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 1130522263255973902) (lf 15101305045) (lf 15101305045)) (lf 14020088513050675216444)) (node (node (lf 99517413499013) (lf 1144021519950659638) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187618913452080) (lf 9298023798844391161900) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564517) (lf 1130504672680280102) (lf 7852564517) (lf 7852564517)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 123155772080156) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 1080973874617188416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1071971070926241872) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 14362001443) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759956) (lf 117660629778496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 1130522262853320712) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260759) (lf 8781623053369664536624) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302683) (lf 878307491996762156) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 1080980469271134236) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 16845537300) (lf 6376054815) (lf 6376054815)) (lf 2089153)) (node (node (lf 15503515783) (lf 918844280247222339) (lf 15503515783) (lf 15503515783)) (node (lf 56630687899719) (lf 1135039059036438572) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798631) (lf 828759092217905179) (lf 7986798631) (lf 7986798631)) (lf 3326257))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 139648580960286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131956429430984) (lf 7896125307828606435400) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788341934) (lf 1130538762373087342) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136283283) (lf 711654507528044572) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 138552156323916) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 1130500272888872972) (lf 761939) (lf 761939)) (node (lf 16577650871) (lf 134154915053656) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960982613777399822) (lf 131953073610798) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 7527136360068471586846) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 16845553686) (lf 1843423) (lf 1843423)) (lf 3195139)) (node (node (lf 11879620745) (lf 131955087138892) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 9371810776238875213870) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 1130538758212337712) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3440961))) (node (node (node (lf 11476787339) (lf 10469531676) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564880044) (lf 109962840309806) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134704738771093) (lf 1135039061183922252) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 7674674278363839266836) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 131952335355932) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 139652339056726) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 1130484879860072462) (lf 2056403) (lf 2056403)) (lf 2007225)) (node (node (lf 303139) (lf 131954483036212) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 783720898397323308) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 828752501791981604) (lf 1925351) (lf 1925351)) (lf 3162383)) (node (node (lf 7181017131) (lf 1144030864524427348) (lf 7181017131) (lf 7181017131)) (node (lf 1044953874766045382) (lf 9372080992216517935150) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15906726091) (lf 13959913552) (lf 15906726091) (lf 15906726091)) (lf 3277139))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 131955758227542) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 9297978767246163886132) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 15570526312) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 11544059948) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 123156980039726) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 131955757334606) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 7969732112650693017622) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488007) (lf 1135014318951071772) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515703) (lf 17047617662) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 747682759824424974) (lf 1810525) (lf 1810525)) (lf 15638143161)) (node (node (lf 1368227) (lf 1144013269854871604) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 810742496161595436) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 1130512369127571492) (lf 1925315) (lf 1925315)) (lf 3375389))) (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 1144052854756982908) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472298815690) (lf 7527172402059630149686) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104396091565) (lf 1071965573368102982) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961448981879698046982) (lf 13423370312) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 99517816152213) (lf 12214452278) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1130494775062216712) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 114360350015526) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825377289) (lf 131951998820382) (lf 3825377289) (lf 3825377289)) (node (lf 1548459) (lf 7527091322972686172188) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 1098963530759962638) (lf 14832803997) (lf 14832803997)) (lf 2089087)) (node (node (lf 30239724199943) (lf 963875884313002048) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581241) (lf 9298059827641410191404) (lf 1581241) (lf 1581241)) (node (lf 16443547813) (lf 936839992360697894) (lf 16443547813) (lf 16443547813)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 95668115193886) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412361) (lf 9298077853035035983936) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438094895) (lf 1130534362850115672) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508531) (lf 13422411848) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385289) (lf 1130537656016338952) (lf 5973385289) (lf 5973385289)) (node (lf 13798732086116386390102) (lf 9076770962947600744504) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10478164998020038606868) (lf 131952939393068) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 1080958479172468766) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 1098963531162615828) (lf 17114587351) (lf 17114587351)) (lf 2072769)) (node (node (lf 11879637157) (lf 131954817695811) (lf 11879637157) (lf 11879637157)) (node (lf 118210990497927) (lf 7084369475098456277038) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 1130512369932877872) (lf 15638257831) (lf 15638257831)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 167130062790702) (lf 112161729380396) (lf 167130062790702) (lf 167130062790702)) (node (lf 102158438002440724053245970) (lf 1144046260170244168) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107185) (lf 108860778528776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 810733704834072708) (lf 819740898585133084) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 1966158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 1130512367516958732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023669) (lf 8560262142076933308496) (lf 2023669) (lf 2023669))) (node (node (lf 8191210140077751713934) (lf 864790088998453300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 131951999172638) (lf 1564735) (lf 1564735)) (node (lf 1843409) (lf 972862741730230294) (lf 1843409) (lf 1843409)) (lf 3449251)) (node (node (lf 12416589961) (lf 138549404860494) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852041) (lf 1080976072432517166) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257865) (lf 936849887965347896) (lf 15638257865) (lf 15638257865)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 1144031964036055126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 8265042163909842763828) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429613) (lf 15973179502) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112710479093899) (lf 13087653934) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 100067638165556) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 1135039061720793172) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 118757322850326) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 819742003734659206) (lf 774708756708950046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581241) (lf 9297870667660967264284) (lf 1581241) (lf 1581241)) (node (lf 6510321693) (lf 828747553117241358) (lf 6510321693) (lf 6510321693)) (lf 1040507)) (node (node (lf 10773348923200854310916) (lf 954863182198366262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325151) (lf 7084369473998944649260) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 1130533259848810532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 95667980976156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464460) (lf 9371846809433940754486) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 1130538759688732742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206178758790) (lf 639011) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 16107618358) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 9127026696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 8781623047872106397734) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261038683465875464) (lf 1134993975838007326) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564843) (lf 9298023790048298139676) (lf 1564843) (lf 1564843)) (node (lf 9298167940976408625308) (lf 1130493676355878932) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17114783983)) (node (node (lf 10847144907794593103878) (lf 131954280783936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 7896125292435443646508) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1130531060959739942) (lf 7986815079) (lf 7986815079)) (lf 3309863))) (node (node (node (lf 4764852231) (lf 3211639) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 112160789856286) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556937) (lf 1144019866924728384) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735727) (lf 1130534363923857512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1946329107) (lf 1966275) (lf 1946329107) (lf 1946329107)) (node (lf 65424633258023) (lf 138551887888456) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384981) (lf 1130481581190922252) (lf 14564384981) (lf 14564384981)) (node (lf 16577880279) (lf 134153707094086) (lf 16577880279) (lf 16577880279))) (node (node (lf 12684861589) (lf 864786796906020910) (lf 12684861589) (lf 12684861589)) (node (lf 8389107765) (lf 1080959578684112926) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 747682760361295894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1974497)) (node (node (lf 12416589991) (lf 1144024269602144328) (lf 12416589991) (lf 12416589991)) (node (lf 963880284776317062) (lf 7822239238048180518958) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 1130522265537675312) (lf 16577781959) (lf 16577781959)) (lf 3359035))) (node (node (node (lf 1188989884648439812) (lf 3408255) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12953460911) (lf 123156845821996) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 1144026463994495052) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 7969930263337716285448) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 954862087519248516) (lf 900827138327379996) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 1062934733606715404) (lf 2056413) (lf 2056413)) (lf 2023657)) (node (node (lf 15101075613) (lf 98961281417251) (lf 15101075613) (lf 15101075613)) (node (lf 8523358271) (lf 1080981568916996126) (lf 8523358271) (lf 8523358271)) (node (lf 942147) (lf 1071941933532561430) (lf 942147) (lf 942147)) (lf 3178761)) (node (node (lf 1044936280432230564) (lf 1008922875703066708) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128107132035271) (lf 1135002771931119662) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908965) (lf 1071957876786708536) (lf 1908965) (lf 1908965)) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 1135030262339436640) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124504285802504266) (lf 918833285265195060) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873101) (lf 16510050422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552835717) (lf 13087703092) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 116560312827956) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 1144052859924365436) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300533) (lf 114360215797796) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963870386419851398) (lf 819741998096760862) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1007677) (lf 7379481341585722294300) (lf 1007677) (lf 1007677)) (node (lf 8389369933) (lf 891797947900542990) (lf 8389369933) (lf 8389369933)) (lf 2056427)) (node (node (lf 15369347237) (lf 1135007169977540662) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047702584) (lf 7527136367765052981292) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130538757407031332) (lf 7047258149) (lf 7047258149)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 10469621788) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806735) (lf 9371954895824997842998) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 1130522267685158992) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95668115988614) (lf 14228414548) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322458773) (lf 112163071557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1130512367248523272) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 8560226095687728234544) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 237595) (lf 783720904101576748) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 9298077833243826683932) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 1130504671472320532) (lf 8523620447) (lf 8523620447)) (lf 17114833089)) (node (node (lf 15503581351) (lf 1135014321366990912) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 131952938696748) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1130537658029604902) (lf 7449927751) (lf 7449927751)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 123155906297886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329734856) (lf 1144046259633373248) (lf 123159329734856) (lf 123159329734856)) (node (lf 9372026984762366017710) (lf 1099009161364930670) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801187861) (lf 17046986878) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 117661435084876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272265) (lf 747682759690207244) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 134154378182736) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 900827139535339566) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 7527091324072197799966) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315920) (lf 1130504671606538262) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1144052859925168320)) (node (node (lf 15637880999) (lf 963882476215304227) (lf 15637880999) (lf 15637880999)) (node (lf 1646665) (lf 9371765740242601426990) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1130534360165761072) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 98967723868206) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230546) (lf 9371900864724097204300) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16175145137) (lf 7674521155976508391444) (lf 16175145137) (lf 16175145137))) (node (node (lf 5838921751) (lf 954870333855924252) (lf 5838921751) (lf 5838921751)) (node (lf 4362543159) (lf 123159664394326) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 1130537656284774412) (lf 2056415) (lf 2056415)) (lf 16577798329)) (node (node (lf 123158188507292) (lf 1008905279020490804) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228243487) (lf 6641611587432091074604) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 747687708499165220) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 1044936280432214152) (lf 1135023665269669972) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107668971721) (lf 9371909855430677545006) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908937) (lf 13288128539) (lf 1908937) (lf 1908937)) (lf 3408207)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 138554572562556) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 9371864822732938641460) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 972886381565771846) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891447050372) (lf 12885450816) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 138550545711156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 1130480481410842632) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549875) (lf 7969786164642314584102) (lf 16980549875) (lf 16980549875))) (node (node (lf 5972877333) (lf 918823944785068062) (lf 5972877333) (lf 5972877333)) (node (lf 1007679) (lf 9297942725255005323292) (lf 1007679) (lf 1007679)) (node (lf 15101305037) (lf 1044920335231418382) (lf 15101305037) (lf 15101305037)) (lf 14020088513050138345532)) (node (node (lf 125906229502117) (lf 900825489529700416) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 9371810775139363586092) (lf 12953575601) (lf 12953575601)) (node (lf 15906709733) (lf 11141341222) (lf 15906709733) (lf 15906709733)) (lf 3195173))) (node (node (node (lf 738671712145571973) (lf 3244397) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 61026049810447) (lf 16107405340) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 9371846814931498893376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 1130534362313244752) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5570207763) (lf 14362632278) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 123158187999296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 1044920334828765192) (lf 6510288983) (lf 6510288983)) (node (lf 69826975260727) (lf 108863999754296) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1269907) (lf 900814494413422636) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 9298113862040845713436) (lf 2056347) (lf 2056347)) (node (lf 8523604047) (lf 891797948303196180) (lf 8523604047) (lf 8523604047)) (lf 17114734785)) (node (node (lf 100617059360903) (lf 918844288233209928) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 6715425586424339398702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1130504673351368752) (lf 6912794663) (lf 6912794663)) (lf 3277107))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 95669054717996) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653896) (lf 131954817744968) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144045712696983726) (lf 7674512142180183867400) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626117) (lf 783715955829489692) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 139651667968076) (lf 135801968418967) (lf 135801968418967)) (node (lf 761931) (lf 828747552983023628) (lf 761931) (lf 761931)) (node (lf 135805995245751) (lf 135254426697816) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671546511) (lf 1135002774548742190) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 1080973872335487006) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 891797948437413910) (lf 15101305041) (lf 15101305041)) (lf 3219847)) (node (node (lf 15637815461) (lf 1144026466477916236) (lf 15637815461) (lf 15637815461)) (node (lf 57730333745223) (lf 1080973873409228846) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 12349300792) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3473729))) (node (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 112161863598126) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716114) (lf 1144046260438679628) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7852679219) (lf 9002839851673342902292) (lf 7852679219) (lf 7852679219))) (node (node (lf 84023517546408279781031942) (lf 131951864864796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 16107962464) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 698140415144149006) (lf 1728667) (lf 1728667)) (lf 16443580633)) (node (node (lf 319523) (lf 1135006073083625524) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 1080959579623637036) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 1130504672546062372) (lf 1990887) (lf 1990887)) (lf 3244303)) (node (node (lf 7181033515) (lf 1144030866671910996) (lf 7181033515) (lf 7181033515)) (node (lf 1044949476249747592) (lf 7379517383576880857140) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726059) (lf 16846028880) (lf 15906726059) (lf 15906726059)) (lf 3293523))))))
set_option maxRecDepth 524288 in
private def p27458 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x408e02385bd20453e1e29b8f86a09b0e440b8483d90b620f23bec8590ef9412e3d38264a093057c08847cf90da1f3c19050478bde163a822c35b058140360bf900ca087026407447818fae1e02820c59f0bf6198431b503f8b6e10e41df503d806a01d281dc5f700e9408e7ea867d0d96408c3d844898dba0baa242c48509d61222802c055200940e636e84b08fd302a43bf87e89f7b13ec27a84aa8f4f3ef43d35037806601d2156c2c903610a9615682a50681401680390051fa940d60af8f449fab05fc7ea50338bf21852818c5810b06008a817c3ad05aa1dd48079005a00a1faa816c235016540ae0a68039013940a6366858ea04f012480350258cc24062811c7d710a9408642d88270ae1407e3658847109b2164426501d875205e280dc17f008e3f562de8fd4a03317ec32c5017858a045280ac6610cb1404e3c48794a023082c1a0500f82fe16fc0d8500d846e06ba805c7eb200a06ba804c14d00723e72803c3ad0b7612341e05005902e1eba801c5c90dca161432f44f38bbe3eb441844b3847206ba258c4b109e612ca800c0691e953ffe23484ae9fe70b547f947758b76124c1e042ed902e1dd2175c2eb065a0bb27fec0331fcd3e7e0be8f9e9fe705fc7f94ffb82fe0b2c0d88fbf0bc13fe632c87390cbd3fde0bf8237035e029c3d5877f90a21dfa7fac00d0012043a7f9c5b300a206c21e6c3b307990f4603183d08587066407282bf85860c9415f4ff18a9212ba24fc49f07992e2e2b886c7104e216c427411786920d0c1a28b8a8227045c00a81128c770db429c8f908c7318ec2ba86388f6b21143da4fef8b62177a7f6c38505c93fae061811090731f5c41c418f82fa00bc10f818e9fd3038c15e4fe780f2027a7f2c187038b17440e2441d86fe10727f1c0b3040a01e411847d586421f943ea4fe18a9212aa3e5c2d910e2215c3e54fdf8e263c5a7eec07901393f6e0a0813b01393f6603c80b09faf062410280229f7701247dd4fd5859606c27e9c0170b1d3f462df83bf875a0efa7e7c3ad00aa0f027e6c7a31097210c4254fcb850a0d027e4c329067608a27e3c1870b9a163a7e2c65b0edd3f0e11b8a808f3f01bc3cf885b0ee11eee42887ba9f8317740d78fbf8cb620c27dec8590f713eee1d683bf0fcf01bc3f388590edd3ee61f483db196d3ede10182529a9337cc14a8d489f6b11dc431880390ae200a344c58f0e2a1a242824fb386421f6443687ce90bf0dac1ca476590be1d947d8c81b0aa53ebe286871a9f5b21643f34fab89e2140c2144fa982fa063a7d3c05900e93e9612986588d0b1c543424fa38cb23e8610183408d0b1a142824f9f852a165c01881909f3b030c0744f919f22154a7cdc52308513e6609c837301e6056a7cbc13906ee02940ae4f7586d63dd2352c6b30d4a163a7cac3530c221c7a7c9c5551f230e647c7c81f10421f8220ec20304d6096220cc41909be10727c6c5090986153a7c5c4990ebf1d9c3cb40ef826e154c23a814681d703ac00680ee8ebb001c3af875c9f13180420843d580ce0f527c3c5550e5a3e1643588188f07215c3c143d5876612a42e783d49f070e343984f818b2e063a7aec3b31eb93dfe32c85fb04613df60af8111003602c2290c1790a4205c27bdc28d06813de635887089eef0a141734f7382be3dcc0574f7586920e627b9c01b02213d6609d8f589ee3030c08a47318e261cc23e6c8430f990f3e1d983ce9edf11a42824f6d9ed2177a7b5cd251a4614127b4cf6310653d9e0af810f1ecb006c0574f6390b61e7a1e7c4a107da0f3a7b0c3ef1ebf17147ab4f5d89420fb41e94f5b81860ade01e82b701d921ce0af887281030504040407f80fe02c27acc505065605527abc3b307a13d562e982549e970ecc7a54f538552169c34386b89e7f065401147939e7e1e4a7a8c63d04b11db63b687928e371c3438d48738162006c08747f990e61fe27a7c5fb0ca93d3638981c50b9a17443984f4b8ba60f427a4c18703893d1e063810e9e8b030c0874f43840609a412c4f41828605ea79fc86d10313cf607080db00453cee29184809e730ecc1ea4f379016155279ac1870ba6071228fc51f089e10a23bdc8510ef51fd643687f4907f214441f4f339032201643688049e631e2440d476d8eda20642aa480b9df6206a404c82110151d9e3b388089e5f0d6478a4f2d8bee100a795c7c510ae1e2a794c13d028202c2793c5fb0c693c963e2885710c53c8e10182549e4315fc2c286549e3f15cc2ba86549e3b0e744334f1b8106181c78a4f1981ca122278bc18903160d0278ac203045d3c4e38883630c621c9232ec70d0cb93c4641283969e1f1f6c3c4c8610f113c360c98f0b86b608a25d3c349068a2e9a3e1c8610f853c261da83b70a09108621085049e0f118c24c4f05819a1a442414f03850a3c06101835b06813bfe09b851b028d209677d87da8fc72b1c0528a4c8cbb146c38e465b90b21e9a05bc65b0afa197205ac0b5002602da3b5c76b0fc51d6e3ad88250ae121ce42288728f6f21143db4efd88d2120a77dc86110bd3be63ec8ef790da1e4a77ac8750f3320843cc486b90da21aa779c083045d1e3e1ad822a8ed30e64435886d0fb10e763b4878e87370e74188839a9de304dc2878347028d3bbe09c853906da056a2acc40b084d155e2ac84db0aad3bb617b83690735) (q (ReplayFast.packedGroup 6 0x1cb2878c0cd21e1052e1a8814b0d321e444349112a22b1a2c8244f5181463d42889c6110a2e1c82888c5171021443e34c87f8a21b200c23d510b837e3fb230cc6230c32163a884c36f0e55441e1a786990e3920264048498a20b0ee4255510383260ae2880c285057943fe27a842ca1fb06e417250fb904a1c7a3fcc34f0ff21c7287cc86b0e5943de1aa851b0c0e1c7a87ac193057543ce23484aca1e31a4415e50ef880e10f2876c061004543ae43387d70a9d43a62e783cca1cf14fc20387f2a1cb191c3964f2581a2051a3fccf25053d1fce39687f908791e3619a822a8833021c20c45118d8a1caa20cc14b0f1a10620a5c34b0a22021c06b814a8f1b1fcc3c64809901221d2839c5cf20e521962088504883721943f9841aa1c708a4870c2070c65437e2c28632a1bb03c435d82e8a1b706cc1294fc187ea3f0284ac5bf035d1e7e3cf90a8a09303141484f6580c2425208cc15f00be3d9408c47b780be4122190c02b0f3e3e22121c5b3008e218482c828106e2090c3db8320a1b3018c83750d780ee06ac3aec0a701f21d7286ac4a11e711a1e3438290a14301bc17690a09f13165c854407b80f63e22869c06f21a30bb441b85e0a19f16c41f1802b0c07165c24e420f8c06083a866c02b00dd20e641c90cb804e010c03750c9804e01ba863c0270b5a127641c806e8937127424d8504a18b090443050c3855e039a279c5ad086613ca259c5b9096542fe14b90bea183019c7af50af8b8a42ba85ac5b9004e42d285fc59d032142f62db802708663eea85dc40b0c0942e614282e8a16f16e402390b5848242ce03790b19f8a06ba857c3ef07a142b68328074a1570f6c2ee44f389e60efa854c02f04323ea2853c05105924162852c285070a0ba2851c4e9095d428641b8feea13f015c81b509d806e01d2526cacb01ea293284dc5971ed910c62cb85de885710ac2768430a02f196c816900f0036405a84cc5bf00aa08e421987b0a05b16fc02a865b205a06ba84bc6290cf5425612890938b9a3d22848c38705d1415e0299056a11f1314576508d8aa61f0440d47e9809e40fc11d87e8a1170bdc13350898ea205ea843c20b0b1d421611d8a80a1071ac423f50818a9a05e283fc389068141f62a68172a0e31e2477850558b963ce2156c05105590ac6158847e8fdb01343f6502f858a06c2811c0dd0195402e2ca85de800f001c05443c38fd603d41e14ffb80ba01d23bfc2870195001e3bf80069fef12042f1c4fb085117862f185690bc13f0602e83d29f2b22c422388c29f03152c0b34f73881a02027b3cd851b0e14127a6c7630f5d3c6621a8ac690e716c41df486d809a4152430c5b3035d1ec63d88fd090b717bc37a86ff0d1e163a3f6d07b0b7e08dc3d8c7ed0f6206ba42cce9907b23a52089c2c502250f4e2e283d281df143c07746859e121a1242bc04d1fed214e2d98ffa90a300e483848458b663f02421c5b7201520be02f8f66905b017c7b9482b80be21ca414c1871e990b8e03282e29043010c82a481f8596408a40bc0472019205602a902e8eeb0eb43ba481382fa3e02408c70d1f291f962918f18828f04dc0a3415d82720572390c70d0e4106460be8190829304dc0a4414b826e052a0a2c1370289056e09c815a82b304e40ac41ab82fe06aa1e0c3ad078106be0bf81ae835b05fc0d6472b8e1e1caa394c70f0e511c76386871c87870eb41e1471f8e1a1c7a396c70f0e591e6e3f2879a8f231f943c847d79042207a3c2c8210f090a0e3eb82828f7b1f5c3de47778fae1dda233c81708cd1d8e40b87628fd7205c3f547f3908a1fca3e2c8570f891f0643087c08f6721843d947f190c21fc23e8c86d0fa11f1e43687c68f7f210c3df476190861d82407c84310a5102642884088ff721443fd477990b61de23acc8590eb115c641785708fff20b42b847fd905615c23f7c8290ae1139e40a84e68fa7204c27347d1901e139a3e0c81109cd119e3ff84668f7f1ff423344098fde1022190c7d306411ece3e8832085071f0414147618f7e0a0a100c7b30401001e3b080068eb31d6400347638ec6001a83dc5bf00aa10d41df503f809e40fa807c055201d409e1f0902687a30ecc1e8418f8b36063a7e8c0551fa13e261da8f889f2f15047cb43cf80ce0f3a7aec0671eb9032e09f80ca8d1f1c54347420f8312083a208c3b50821055609d8154834706140d146058e2e18121e9c3b307a50a460c5829088e30edc2384167827a059a392c7110e4919761aa865c904f173c4134f3580d23cd2789c5291e2541e619a832f05cd41de23484aa84671aa43ab41b18b6605fc83181b0845b08b41938232a0eb173c7ab507380ba3d5a838c14d01ce006c04d506f8b963d5a836c5fb0c653c0e1c28f0285c7030c17147b18fae1ec2835c38b02f10b8e1718114a0d300d47d3506780ae01d2832c00b01653f060bf82391f813e0e2a38f82a0c73efc2ef4f7d80b23df2830c4031ead127e2e7849ea0bf206c400c8611001415e1d690568d0b1a1428280c908e141760a6905b875205ea82cc17f03610ab60bf85b30559402e0bf903f0482402a0e2c065030e0b8c0e25057891e0f02259c17f096541562d9900ca0a701ec28250518bf61cbc32a48418bfa141241cc77710721772413c3b300ce12a41e946498bf219242b8884110b6209a827c5230905) (ReplayFast.packedGroup 6 0x4ec27f870108fe03aa1fdc2510cde0fea37ad0af194a2b32131c301057902e612885fb0cca02e437a8262994b37e41f08e02928700ac0138cd48deb167c31a85c10e661952131c0451c0d02e6128804506760ca411486f5128633b433280b904c6009c8a18e41028204fc0c28e510fce388c1d98f3e8fcf01243f3902684c7098c71180270de239442dd8049027e04f4037876f1f5a1dd489d91491ad5250e37784ff0b820ca419d822904a216940c285fb066e1be4347858f04a2199446746cd8d9a195237ac04504a20ca419d8229017232fc7b086f5039a329237accb50dea32ec0f18cab200a451c66446f58b8206142fd8331066e13fc1fb86f50e0e07346648cab05ce216c4a18ca481730f5c8378cb11bf2378c7034045808a02e47aa8cb107d60f8c72d4f559afa011205cc045017235f665883e91bf902e602283d71b8202e465883e319c23d542eb8d7c9eab140c27c84f109fe3d9c71385971f1216b4338cf631066176a05cc0451962050409f818507ae370412883e31bf20ecc01180b90ce242a205cc33b0662050409e80b91eaa0f42854c03d1a76383c19d813b06620964689823b163a06640688bc29e9740fc6894e5b9c06098c6fc4d7d9e9607c2022ccb1229633840228d7c9c6737e48678d809afb009c6fc8dfd0b623eec6a5c4352151011672d8e031b8232c4670813b027a01148a685651c6605d46a583a7024235f28a7c0850eb1453665883b3027e05040c28023007a44e669d87a19c66046c6ad404584323e2419087a1008601143dd8265046a38cc89c8cfea297396c8508e02a19f0124867484580aa21123f4c07708721fa28a4c48b0221451e33191438b92414272dccb11b82338472d85e0856312dc09681291bbe34ec01e82b09cb7009c41988371ec60bb47c4806f1b0204b40238ddf0392367a2e8c5d10b9a17246dc45d19cb617446d9513b80920f02868c5fb1f8d40c60c2818703dd3db62b38172856304fc09d84f109fe03a415880e69c6704fc09e84a1022134fe2d785de975b15941d3817492870b2c4c6490f827e0504818479f8d9a1be43474669832a00fa1fdc7230c7109466e082511c15098e1f6906e84a3243c194833b045e140c278826304a2338410e8e3321a210bc3348d3f1c061e7c1fd83f11c0e3db46fc466989e2140c2178ce109fe13c401a8481043a34fc701866912862e842638bac8cd341bc6fc8f6d1c0e19a422c4f6d8b3616c41ef8f6c811701dc0454f6d9eda063a868c251196138ce194833b045e338428184f1085e38cc850c13b027a20e2719c21d0f3d20e62b1817284a33384131890f004a0944719883921423ca468f50a18092164c1f190a09073381c2c983e30b6220e2719cdf90b963d5c1eb8e3321533ca46894e339c0e434486547a587ae0fa486c8e2284a309443d24b8587ba37f23d2c50309e210b410e8329067608bc3cfc94314cd09465c2859b21521e941768263121e00940a0813d1ec2387c3cf90cb0092011c68b82511b45387e6fc8de387c21c047014d479a8e386c1f38e1e9a8f0f741f08e32970b098c10e890f06520cec1178de3209a00f40cc81e30df213c4281842f065204ec27f8725090e44ec5c28b1517662eb434c80d71a8d44ee4a18ddf1c2634ec334829917114136036870303d9378e0e68d809b1b050409e825184a202e222ac56708a934fe65880371b01098e19d833104c633be794825885b7356c6ef82db1fe924e669f81271bc51e9e29c912284c7243c3d38e0f19de24e466a859b004a04ec09e8fa90f421eec89c8ccd0476413413149398f4e383c6778141027a36040c787a10f7624e40578d12927308ec132491181723daa3d3ce0f121e00f401b8ce1043a32c469d89111b3e08e42dc804704ca1e9c0d749118392049c6ef490f9b82243c705821d19c1243e194833b045e243c0a0813f030a2224011490f921e0ca419d822f027e0cc40a08dc1122209540c3802319de2222488ccef1272050409e80b9027e050489e81871222008a677cd8d227633ba6c6c219043a363289ed13d047608dc6d9513d8a0613e427884ff1a0e08e47b55139828204f405c490f921e37024e9cd9f046e344a487ce0b06520cec117913d0a0604fc2788141121e086c10e8cd5030a008c21783b319ca450c4a18ce913a610d489c51439e52161c2c0833b0662094c8a151459f8a01ba487c329067608bc89e8f29121d25161b68396928737f420a8ce0921f0cec09f8331028204f412989391222008c4a19145121d244609e8945122245160528d12a28719ac32c51419e52094a89ec13f0282061c011913d1c1544fe37c8724a27b338410e8888927304fc0a08939126e008a89dc21b19a944e67948ccc8c43021c0a446178c2e18842c751378b4611fa89ac50d1e221c7a899c5490dba042c25746018e2e180428251318a1e3c92312c1030212008a2acc4510c4a14a423484cd0bca11fc2ac86a4a25f14dc38781370a1e1f02896c469099a1202895c20904b13156299853718a944a679885548bcb17941e283fca24f02540aa512589f613d4257512382ba43ae3c9855288f71174215425b88c612ec23d407b80f6141212bc25b065e095a408c50b21d62042890c625084d447e0d982eaa23b1aec173511b8366446683c8254a22f11bc065510da21a218a889c37b0a86))) (q (q (ReplayFast.packedGroup 6 0x382c21a84390cca358c6b785fb0b9a250a332c0410eea37f40d285d11c16383c70b866520a1044e20c806d007e01ac2d883e3008204f4037876f0cb63eb41e0848b0fd2044c68348179a5217244ad47e987c616c401f804100de1dbc7d683c10916196c036806b027a1fa46cc81138226403a3f4c86d1b3d02a601f80411ba233b468f80271b2201bc3b7865b015235ac0328dad0b7e205a054ce0b1ba2347c676803f1b221fa47268041004e01bc3b78fad11be01b4078877500d639442e680a9046a256e2fd872f0cc6195a054ce0b1b221fa472685cd0bf60104013806f0ede1df403b80a9086a38e44a1c665036a19620dec8df007e010419d833112863d5403787711ec6256c0de81b504a5256e7118dc50886204c6c241bd807e01b40f881bd0082250c46f8f5500de1dbc7d68e070b623eec4ad90cf1a05256e70585fb0cb21994867895b1d2d3d566fc8d9187c6381a681cd03207e364279bc4391f75237e01f806d00d2237c0f845b98b7212cc0d782411a15237e01f806900ce01b446f81f499d317ec2e586650cb1237e6ad851f023634ea053cd1b1ac633a46d388df004e01dc11b80a69a4f16543418d2691bf01bc86588de9caf3cdc38f4ddb90161c7a05cc0b91b3135ce33385cd048e40626b3c4251fb524de27c833b0662097427f84ad1ace33fc6a78d5f1ade35cc2468241126d334609f81410b0e16240114bed89f203c427f84b506620cec1298dc91a1637146cc8dd51bb63344120849317d939162e486588ef708d432d81ae814f029c3b7448f891e2b2a044c0890ef61dca5d6c13f0282061c03480228eb304ec09e8bac814f05fc3be865b035e06ac053856d01f21d62301c3e90b66180a720c54302b91e961ee87a49c57372471e84b31b4d378e6b781231c89352e28d83550e3d351e77c839699df0fac7014ceb9a3e0f6c68b4cd597a2334621b84351c4d32ae1f48597218d1f7e28d871e8f6b1ed43ef4c21886e33c25e8c50309f213c427f8d1b1ed610cc68b44c1898203d46b349e58472412c25949d385aa2f424dfc5cb2031256621a8a80926f10e45f649118daa12aa41cccd3027604f4091883919d5237e09f813b0052250c8618cd08fc708d405a47798fc629f201fc03f027604f47b640459bf2381c1ef8e02807f37f401f8045030e370419d813f065204ec19b814119c207640ea81cb0452237c1d98023006a0ae43bc8d3b145a034453048df9c0e223c6fc8d810b62426c7c4488f87b637e23bcc88f19c1011679480448887140c27c84f109fe339410c8f66808b37044e9804484a3347c11b8dac808b26fc198833b04a60ca43bc82290276011449b88df010e3eac4ac4045808a0cc419d8253122200fc09f814104a2110c01149bf86620cec1298911008a00fc6e08ce519ae333411b83b3027e0504221888d0045110e28184f1085229fc540844300e629f2488c0451b820cec1988f2904a6244466b8ccd086a3f0a488c33106763ca412983290ef208a402289111b81256e21a8d02922336046898d9f043210d411b8b7c911f08646c04779808a00fc6e0833b027e0cc40a08185006e008c1288f2904a6274c4ad84351a2509461d98df8808b3ca46d38ce9007e370419d813f06520cc40a082531a3608dc447888d004600dc1148e970432297a01fc03f1bfa32c420c8cab008a022e6a58df8808b32c4655808b19ca0f7412880451c0e3eec2d585b70b7633c467c866120a1022e658808b082601146558e0704a237e41ee8911008a32ac7038cb11bf20f7412889bf0cc21de24dfc329067608a40c2813f0276050459d89e5004600f40ce8d3b01a23082045ccb1008a00fc6558e0701161c046a3408b99c2011401f8cab1c0e0944281833b065213c4045818d045210a46fc8911a0821de685e8e0e811700fc0228cab1c0e0944281833b065213e427884ff011608a47b390bd1c81022e66a80271b8200fc12880451956381c28184f1085226fc0e68da3008e01bc3b8876f0ef2196c04584b3122126fe0248503007e13c42148cd5004e0114703825100de42f43b88779011624460e68185027e05044889041032a008c2fb89be9223140c19d84f9066213c427f8141027a09544884cd599de1dbc32d8dc1043200fc12880451956381c66a8e2b1bc539066c88fab208138ae85e82110a0613c421490411c1d378e10c82110a0613c46c284292082389c25981cd1b4533560228cab19aa381a677cdc1043201146558e072192335602480471b4607346c24cab808a32ac7034cc99c060f9c6fe4cab8bee3d7a5e1cddf025a380a5bfc06f1f8a12ca37acd9f004e011c037876f0cb612cc707451f827e04ec01e90c2807f011401f8e068173335c6d98da30fd2341a01fc0b91e52370419d833104b2050409f8329007e08a40c28195039a008c89e888e8833009c670403f81720cec1988cef04a200fc20c866f0a3e1d4c22e451f84a219bc1fd8dc08833140c28f82b087f72a2456083f784c229c2158c13b027a05ca01fc70304a219bc27883fb028204fc2cf86370b0e16240118cb1017211046e08607067604ec19884ff007e073401e819904aa121c15887010dea44f45bf8b1d17862f9c20c8bf285630fdc1588e0281d738ac72b903f1a4d00fe194833707f60aec1288141027e19bc2cf86370b0e1624011803f09e2) (ReplayFast.packedGroup 6 0xcc47d240a1814e06f433283b301522eb405080470086341a050c331076602a45d6833b04a637040de8cd1014e00a470585c5202a02820dec0a70052382c1d980a9175a370419d83310082018c12980a10227171481240a19c1e37f409d81410226084405084131b3e12cc3d587fb089a10dc689411393ca367a053c08b1b8202a4705802906760cc401f8019014e3eac0898bad00c606f41298fc9208244f437a8a8118423332089c0a91b82022c01f80a71f56010400b80191c1600a42cf8ce5004e01bc3b7865b055e01846d184b31c4e17ec33085c102250abe19d83311a2e0abc7138cd504b242120dec03f0052019c0f18ddf0242356a053c0410032386c5d6806700c6358c05381211bcd022e0458419011600ac0de8d808227195431981130b1d06f670580a90276050428f40b9805604ec0a084191b0210940de408b8152382c05c8d67011602e402483b91b820b6c301806f0ede3eb42db8bd119aa40fc71e45b79f7616dc7074603827a15a60308fd885b70cec198813d04aa02d407583b91f762f4466a82db1b4d022e05c8e0b0052167c2fd86610ad218cc31a8211044e360470584250b8219842fd8659046a180c0da808a8c070124037876f1b3e196c84a45699c1602e405486028117012403787711ec60ee47d485691bfa022c7dd46038276050404e86310135177600c8fd282271cbc08942af8b8217ec330833b06623e9401f80170b3e170400c85fb0b1e198419b84ff055e1a3c34f81cd1f9218d2157c0170b3e170400c85fb0b1e198436641d780ee1d72075c5b70b7e36ca05cce0b005200fc190804900de1dbc32d8dc1055e02e4024806f0ede3eb40e68d030ee23d8c1dc81d71bbe42fc07586ff0dd2385c3f38e0281730ee405c913d21290abe01f833b066204f403082ae8643005c00c859f0bf619842e0858f0caa0cdc27f879e855f095405a40a9801200fc01c80250052382c05485dd06420abc30181d712721a0c0938009007e00e40128d450cde33ea341cdef1a1e19be2db8f368c070024332803e864300a42ee85c7001200fc0088e0b0b3e17ec33083211f8d17766cf8009007e069401d904d00510c86190826688b316fc3d84321a0a2044a16dc047034a01bc3b7865b1f5a12cc715907b1c4d0abe004803f07ae0abc5c28df8855f19bc21284588153002401f8039001202a2133c633012e18d2054cd3b02521e84701402980da02a40148e0707c635f46778df90bba002401c9138805300a470341a3830a00ec0114029815201b47058321076600a40d183210152382c13382af0c06099c1d983b9175a00e46fe8d3b0252396a157c0a906420ecc1578bad007200ec16d42af8152068c1338d9f1e52011c0378dc1227a0aba133ce0b04ce00247ed46038c06369c02386830dda3ca468d914510411bb6705860386760cc430146839c160cec1988dc90c07450467445dd9ace382a157c76f0cb621846cf41a3864202a40d182af001200e401d86030d06363416dc13d1b0234ec2cb8e0f0b5a17744198f631f3e046c16d4683807600e41d98e0b1b0234ec6898597008601bc3b882ed1ec620dc0c885dd053616bc2d68e131c2e383c2fd86830b463f1a332c13d1fb1180e05482af0076068c6c08d9f008e180a2e8c5b30bb90abe0d18321076604fc0a08bad055e1744037876f0cb637046c08d9f030a208401180631a25174609f81410082011c01181851aed0abe19083b3175a01b40c681f083470c841d980a900da382c014c025005600a45d68d811a76169411381a3055e07d2190c0a90642382c09d81411c66147e113809a864300ec7194267884a37f20dec227014102a601f80a900c2367c01f80a900c2099c46f8f550642017c28f802719b6339466981bd19e22114090859519be1bb467a451f807e0104037876f0cb6218428f82391b81147e01f805f1ade378c09087591bdd0c8601f80411ba233b46d68e4d004e2dfa133c8df1eaa02a43f48e0b0bf600fc02f806111be0104190826719ca368c6af802700de1dbc32d88611fe608d47228e2c84cf00fc02088df0152018402f8e0b0bf61fa41338321107204f4013806f0ede196c7d6851f1a9e1f8c430451f9c1617ec3ba851f10c208d47228e168a3f18f470585d120a236e2190ce2319da36b46b580270b7e20540378e510ede1dec72242678fd2382c2fd803f0152017c03088df0f4a099c1908e231b5a35ac40a8e451ca10c8646f80a90f4a00fc02083210f5e0bb420c806e8643237c05487e90f4a099c70585fb007e017c0308e450642368c6af8ff31c590c8601f80a900be0184020866484cf00fc02f8061008208d41908e231b46099c4304321807e01041d6832119da36b401385bf21650c8601f804100da04ec13388611b32335c6a78321004e35dc4648a3f00de07d43b787730a3e1eec69882650176453a133c03f008204ec09e87ab0f5e1eec176806f004e336c0b8839104cd1e963d28e3907c6386a3f4c6631c1519960de80270cca36446d68d6b102a3942332c3e321a506f66768cd319ae33e41f188148153237c0548df882270cdc27f87230d1d02a60de88df007e010405483e30b62044c670802700de3eec3b782ed1f5a20dc3f486651e96348a332c04100ca33fc3ba8d290b62382c2d280190c7a17ec3328fc71a4e42aa3f4c03f00ca)) (q (ReplayFast.packedGroup 6 0x17b4357870897db02b45f64ced832607ca675c0df224d33a678e865c99cb06747ee4ce1846219cc114407b82a6026403d4cdf81b2037c0114cdb9e1e0e6266bc35d1fd1057677c815c99ab17ec1154cd386b60cd4153822890530714414806105b533467b2882900ca059a666c6330072410a664c335064e0cec4f24cbf836a01c40f94c21866a0c9c15d4bed8156008a5e8c0ad036a09725e6c2890d1d28562fb87088f0b04cc3c287e09427284c50a858e97871b547c14bad850e008a5c2c26904512dfe1ad8f011e2e0a242c747e98a461fa423f4b4b8a560552526c1b5015a095a4f2cf17210e0d024dfc2890681256e1d983fc92b30d0478b82070b1d25562ee80b292a7351c7cc494390623eb481f4425884a116a49cc05705b524de20183fd00ba3ce23f3c5230fcd243e2a5838f0e61237e07181548ca7194c2c742a3854608c2447c2072175218626a8484908b0da478848438ed60e5a41cc65d019a1a4424248218bea09c433d481786c2026411747ed870e0d023f4c4fb084d1f9e0bd87e386b6038c04c81548f7f135407184848f63066c0fb47ab84ee0fba3d2c28503660b9a3d0c58f0db60704173479f8336163a3c6c2850dfd1df615382308d271a4c81046db8da21b6c2c7477b850a42423bcc19303ed1dd61ad826d033e1dce101822a8ee3192c326858e8edf1c3c7c340eb87b603aa3b0c349226913ce1ed84f28ebb013485a42638d62098a28fc5270a3d123e299848e8eb3165469f41138b3a044a397c34d1e491bfe1ad90f48def011c86246f5809a4032233c3b108cd1bb61d887be8507060c14146e983061d82100c181040110261d784088c430d4431046658a861992288c3750a210f361aa83cc8da7015484a46cd8a26441a341c0530ee90abe15582ae8cdf0dec77b886b0a8619940ad86bb01e212ba310c5190c41199e070815484c70a1407182628ccb0dec395466186aa146c3c48efb028e43c432e46038a26034c1aa81468b8706cc7f645118a7614422dcc5431dee21ac0ad82cd0e5516de29b85528a3f038c35884828a0714cc287855289e33e2c0ad44c18a7a03d40ad44b98aa6127e7c2872a891f12e47834459870a436a221c335064a064c115441984aa096403c90ec87df0d6c18681930f1a43d21e6c51b02910eee197832304ee18a4117433180c23f92190c6d320510b6e1c78f80855f03143434251808e21820ebc0591ee1068e09f8141034506f633389be82270a6c0c840eb80aa13ca05cc4331fa102a60ed82bc814f15343ab4045a0c606ba014c029008a32c2050cdf91c060f646fe404587de382c09f8141014e00fc6b38045030e008c1d981d901510116053803f027a3f6402283d71c160fbc053803f1ace0504050813f04a20ecc4658022814f01c4022c1d709f213fc053803f00ba016425680b901d637146a98dcd008a123a075c1d7014e00fc198805b0676015c12980eb0172017427c84ff00b212b409e8045149a353c11b8cfe81d7017427c84ff00b212b409e8a7d150a130452340b9814e00fc02e84f909fe075c02c84ad1c160c8407581e5017103ae198805b0676015c129805d1b8a36640758112817300fc02e80570662016c19d8253227a06f453e8a8515020eec22140a787de075c7058d67014e243c02e805b00ae016412880450b82170c05c8bed126d09461e68dc0814f0fbc053807481533f6c70581410276026c30f80a103ae011405440a787de3f6c70581410276026c30f80a11ace017402d8057014e02e46e041d783ae094402e83f305b509460eb82af05b6428412882af06760cc409e805b00ae094c20c8e1b1a2e223c3bc4419855e094485084190662016c19d805704a613e428180591c1613c427f84591a36341c67f83db2132205440b8f6a88b30abc12890a10662016c19d805704a604f43bc83db1bf9106602b8dc51b92342c1ed8f1884a342843808e23005232fc6e882af06760cc471c82db00b6015c20c8ceb04a609444ac42dba06e00fa157c2af03ae0fe41f782da8833016c02b8dad0fda347a1f7c009006600fa16dc2db07ae382c09d81410136027430f8dc10152016c02b83cd9bf237f46cf87ed1a2502a60a0813f121e02a4467802281533ca405443c380aa1162054c187014e22c466a8bd10152386c71e83b980aa210a157c02919620abc16dc071007d0abe70580330141075e0148cb0837b0cec1948a5f03ca08a205cce0f227a0cec19882550171044e6e280551baa04f402b80591a1616e46a9843904821ebc1e18b4a814304ec0a0809b011718a404e40298052022c0508e1e817304f405a8a8119aa2f4421c8e1a8153369c68384371b650286014808b014200fc03385c507ae13e427f870117861bdc25783cc8143028403186648143382c1d980a9175a00a419d833104a6044c04583d7005243041d980a9175a370489e83310676094c04583d7066e02846cf8cc91c1e127c17780b91a26356c70b843705aa2f3205ccd6302421d646f340a19c1602a46b3408b9b8202a47058029067604fc1988141014202e404583b3175a0fbc857825319d244f44a980230082019c6b383310676094c89e895112aa0cdc03787710ede196c3be81bd0b72335c6838d4f03ae1c0c1728bc8837b140c27c84f109fe33c46d98f6b21ae35ba050c0a10117022c6fc40a78676) (ReplayFast.packedGroup 6 0xbdc3b051699df64442522ca4504c2291a8b3c50d0a16142463a51238a720db48914ac9898a2b228b2c345069229ca8afc533092940163509004a1ff04f48af81668fbf0d543c48efb079a1f7c04190fe815f015c0578074a2c701947a4515f85be0d026c2c1951b090b7e16f915ea157002c855516185220d028afc0c70d171a2c148515d8a4a11fa5a5c3611695199e29383610126199a8adc5491ffd42161c29084a2b31b7408840d78502035a8abc39102f1455601e8228a27b0a2c89e5153a29e1ae28a8c3490e3d453e367846d0955453636786d90c313f4e7e990368d13173c344514b806e3e9a8a4c1fb06961eca8a2c629102d450e2b985a51c89450625a84d8a27b0c1c2e1513985ea0a7a698c38503660dec2a185c31a620b9a270c4e10e3d43f60ca90fca26b0d8c1a05127860e0b9a88cc523085d035e1a680d72085443e00d8015016542ce36a90b2a20f203c36450ff8c0e08b287ec097045143d678d87da8d1b1a342378290a0f709ac1bf835920f535de1bd8d76a1e30a3417350ed84d206cc1c28d90a1cb09a40d983851e453e1e1b78f86a1bb1bc437d868ea1b707bc81dd03b03d90a3e38a828f0681435e2c185890ca9434e00d800d0139346e77b886b1a35426e34c851301aa1fe277fceff0cba033484d50c7a0863c7436650c58a9242ca795c3551e55430e17c8e1f0e5d3cae43788772022210a06bc0d71e5542f60ca8097045942d605981668f9703dc3e550b3899e3ffa843d0870fb13d361d68f4c986f0da41b78c369ab70e246ad50af8b8a163a855c0090165389e1c38e269e9b01547a686d2a15317dc0fa50a1870a06cc137830321421e6443a866522261aec31e9118a1430c0c137837b0a8639040ad80a301e2426684c8458a1371a447195099866a170a792cf250f1540461aa901080fb093c03e509584de424e0d99079223e057c22c47cb86ea1b143e58510a12306fc12950879dee3902842cef710d6349c19a8d1aa0f7080c78d886f0f2a346a831c4510855414679d84fb1f35413635686a10ca1412e28d872ea0870d3428a80d7028d410628d80d7221d40a63c490258fb640561b483969e370d5428d87891df63c6a68dc37b1a353c6e1e68f1b0e3d40463c48efb1dfe0a6432e500d8502146c068872f1e573cac14f50058d5a163a390c51b06aa1c841e64653876e11fa054c0a90581194632886529fdb071c12e4fe9857a00f415d4fd38026002404f45b986ea16e43c34fd18a860dec0ad4fcd86be1ad429287249c830dec7204fc98a4610bc27d84869aef0e5c77c8d769f8b08240478f729f8718f405182569f7713342348f3a9f57041c8854fa58b4618d20d0c0df03420afa7c5c66b08513e1e69d872c9f0706240c382549f03151c398456984b215a412a4f71836e095a7b7c63d0e513db614286af0d461e827b3c71720213d8623484cd1bf3148c23f41f990d637e4387837302723bdc4358e4105a2028c3e781f904b10406083810100450b461ba85430cca0b440ad49bf8e2a26fa7aac03900760afa6a2c0391a89083e2918f6e80fb01f41074f51927201d2675c52b06ba33aa7a5c35d01be351279bc34507313ca63cb8f258f0604ca78cc73d02f13c1e34880cd04b535f61c38d7c99af1ac466b4e4d8d62149c7264e5b8ea205e2693c54306f63bdc4358d268b4f0ae42d382bc8d0b058c3424e51870e0b9a141c2830ae136361c38d8c8fdb0a143f6422185760d040c681f904411e7e0718cd7057e0a243cf4e4d81c638ca722c1ef03ee016c7a44e3d83360aea71cc36f073138ce2678efc9c5b15240b34e2b8dae0ba2412c8250731389e2a4810b02cd0e761ce88748e431e443904e238a963c2270fcf0f072d13c629e84f09c37080c134822a9c27145470947f38a7e1fca70bc515068e384e06981469c1f015c02d82529c170d6c0ce8d849c0f16042c386549c070d6c0ce8db29a631aec0788d309bf318f48894def86aa3bfa5e6c46d0d9e1a8c5e64de78de6243a6c8c37b1b21378e14282e49273016449c4dc9810637226efcef71aed345e1aa851b1a2d1c8643487208117022c1144dd58df20afa3f1c5270fc534a606682b8815f002c057447188e2141207ec53d06f6144407e8d289ba30a9c1a04dcd833a0afa6e4c39d079937161ad819d01be0ae26e0c2850dae0b9a6b1cd631b73016408a4db3806608a26c8c20304a63c8c051863d1b2239026d6c1c104a9369e02d8fe49b47016c8494d9fa07a0afa6ccc035057d364677a91129b1b041c87e47758c461dd26c2c0930451360607884bb1e0d35f636e810b05d1237e29388de9aef150c7cc4d6f8a2e105438f4d4f850a342c78187151a9d35ae1b482f7072d359e7e6869c9053152c1c788289ac70a1c06182b89abf0d2438e4d5b8dc21cc26a9c1cb04a5353e1428f03070a1c5c3d04d478c5208b26a2c199057133460cc82be905320a4668890e9a7f14fc8724d3b908621da698c6651a533bd40ad4d278cca43740ad4d2389d613ec2174d1f83162eb2681c36f1a05346e8898f511c81345e38f8f1d0799344e27490fe9a1f1c5c10383409a170d6c0cf86af0575341e31e867a9a07217443485b910852d2e04c8b4a99ff067c35782be99f71a4437f4cf98be609dc0c981ee99eb3bec38f4cf1827e0a1c7804ce98a360d54674814699df)))) (q (q (q (ReplayFast.packedGroup 6 0x36ac0948d32893b011c24e4957867a0ccc31e823904aa17dc4ab482d905a3782692c655198920b60288cb3102b04846ae46f580a232ca2b1c5930bb506ae6ce8d571bca20546fa40539c0a32cc1f08dfa80a301441eb91e900a641cc0d541e18dea38120d5c6f107f1014e02991e900a207840e584f709fa06ac8f284b507f216fc70c85631bf51eee23984d88ac70f5c6ae8da11bc20ab416484930ac61eb408e84d9101e34f4365847d0cfa385237ac3e51bfd16fe6ff83db1bf50fe66fd83df1c0906ae028805d07ae42720d3c7170e2647ca029c05107ae452a028c1e500a601440d38e2480a3014c0f291ed0cb607846f681cb1b5e07746e980511ada3eb438980550b7e1b4c8078fcf09661bd411a82c5105a122c8018e4e834f014c0f291ed0cb607846f681cb1b5e07746e980511ada1c5438981a71a4208dc02686f503563f542d582c52116394a0d3c1e5039607740f080531ba647b432d8ded1b5e01446b683d51a49014638b871300a2429c16484b30b5606ac8f38e4e80a747b432d81e103ba1c5c3898dc3034e014c2d98d5d00a2429c7f981af096637c46fa823523d5014e0e58339066607840d382e503ba47b46e18fad006e1c543898d510f7647946d2905700a61a0c6d583c1077e36ec24586e50b92478c6da8d090866015c6d483f900e91eee0d381cb1aa207846ce80370f7601741f980748f7704946d541a7834e16cc3dd41a783ba47b46e1865b0e2a1c4c0d387bb10da06bc82c8235058a20b47b585cf211712a43724f6b9f5a196c2599059058a06bc11a886d0a021c5427b84ef0e2613f484586e50b9220bc7b5508b89160f044178d18905b0b140f0882d105e3442416d1ed0cb63f544178d2a834f072c0ee91ed1b86196c38a8713034e422c2e784a90dca0b146d0886d035a08d44168d14a1171eec02a8dfa8f77072c6d041a7839607740f091ed1b86196c0d387bb211636940278d08a11721b402a8d188f770ce419987ba834f069c692c3390666072c0f087bb85ce20aa0d3cd25039607740f091ed1b86178441a87bb0cb60cf41998253034e422c4368d2b05963442845d08b1b39069e0d391f49a4b0ce419981cb03c20b9c0ee91ed1b86196c38b833d0e2647c41298a7923ea21b411c91f31a4947d638b87131a1208ec8f98db4a3e3072c8f6865b23e206b46d051f38b96197a8f8c23506720ccc0e581e123df0b9c41751ed83ca20c42f08e08a3d7172432f51e983ca38228f3c2350cbd47962d885b31b49478e7d6865b10da36d481f8da4a3c336ac6e7886d1a3916562ca8e14a3bf01548ea51dd809a08dc8ea51db960a184456d51d98b8217340f851d7891a16ec3655049854e41222f1c5230bc6121a8eac5b30089474e2db8f8f20293c960698f251c2547461b685391f25473e0798f9905ea3ca28e6c35b1e02343c32c51cb8dba043a7e7c5bf1f9d472666d8ef0a38f1e246f74d3b9a7644228d3c537234e44228e2c4fb09da11fa8e1cacd08922b6a0a2c1451e62154289bc0f306e643aa77ec51d09963bf2151c35b066a0a8a420d1370c661c5c42050138e5e404c26051c185021f2a843d087073546a629b834906de155440c881b104621ac77d876b22121c741cb86bb0d220bc4384519b8d5646a28ccc50f23361d0c51f46b38c561acc392510d8d9a1a64886513186f212e284ac303212937061808dc097a30e2c5e84cf9861a33e23dfc6b10f7d34fe1a3919884c70de469f411386ba098a018c03102250cee1a6913086530cec0148607065208ba80bc05f202d10667c1841890b717a442d4e578a1a395a8dfc4490aad2f1e1ba8bc6a36f0d1c8db428f827e0a3a8b5c36922d543e636e84aa9d7b14dc87c855297af0dbc1b5836917ad3abe76d8e6a9d3f3abc75e8e9ea37b0d4c38e51bb8a1a143c48351b986a205228ccc351233133d61a48cf4a36f387c0a451b58f12180a8d9cf99156546c629b853914b93ec629c8fb09e3b3c7488851af86da13028d6c0651fd53bce33083cd066a3bca8d5d11114c92b2640d85548f271e4c2aa460589922b22106c20d0c0946a61af8724a34f45b443a50f9a1f220628d2c53722110cb619683230575468e29b836f1f25027e00d800d013d46863588486a32f06148cb4ce586b608ac672822ea33f14b4392519d86de1dba8cdc50d0a1e29028ccc3551739237e1ae88dea04711ac81147ed827a1fb28c9c34702913b6e8c98edaa32f062411551959cd6464e1f18ecaa323143428489fa9c730d2471c518f898a2aea8c6c6070051462e285850915a945d68ba8ab69d8f14342848c509d430dbc4124e8d9d1a3b1c16a8ea0a31329d454682611589461e2628a52897314dc25c4471850e11c2160c6fd058111c619c828908e146161ae8d1f057a0aec0c28cdea2f314ac213476d830a45e20acc5390eda05628c1c88d04c2221a811c2872045460635b82baa2ff1434287850b166d45f6286850b15b925661ad8958a2f714342878509167d45e60c381ec8f271e4c0ad50eb8a7243ac0ad415d86da057283fc713050a41fa065c15f019529165228a4aa2ef15340bd4de380be01846f1517594fe098453351738a1a142c5b1494b868a0d244a551718a1a142c623516f86ba04ec5d6cf17175a0d028b6c7d70aa93abe11d82371d5d3af61208ebc904b0d244128d5ea2d7) (ReplayFast.packedGroup 6 0xbee0108011076e0bea029c3b3065a157c37786f9097a0f84010801900220edc7658edf1dba014c74c81cd1d52207c093848b09263a04747811502220e1c7bb82fb8ab603b2029c3e107660cb42af86ef1dbe1be476e867d097a014c0108019002200ac85f859d052e15843d187190f9a212c3ab869d072211cc17d81210f5e0b1474780e902d2043a2c3d05f08f1158601590bf0b3a0a5c3d1884b0d3512f676183e187660cb42af805307c2161c3c98ebf0dde1be47688ecf0ac219f41f083b3097a130c40f8ea5039a3a54015859d217e0a5c6b3479387660cb4381855e8b0f0ecc19683dd0cea157e76d83e107d63b32196c3dd065a19d473583b307bf399c1ef8e6c8abb1aa426b455b88fe149c07343dd8f6e0f7226bc3b722b90f6e2a38586865b0f5c73587b708ba014e1d9805307b61edc26b83e119620cb226bc3db0f6e0ecc02984d7196a0cb226bc3db0f6e0ecc0298ca506590f6e1d9805307b60f74196c3b5076e0cb21eece6b07663b4c1ee8eca87b70ecc6528cba86e714e41b9879287b30ecc1db90f88143135c0f5856507660f642ae856701410f661d9856700a10cb62af855b0a0907ae26b83b310720f6c25b87b707b2270c1f28ecd03d607940ec8ebf10b23a944e286f90dde3b3c7688297059625f44c9832d13d70a1489349c5876620e41ed83d909ae270c1f285f31d99270e1d98ec887b3135c3db83d907be3b540f581d91d823a9c02a86f90dde3b5c76c867d1faa0b2c3d6880f23ad1ede3db83b313890f6e41c84d707ae0ecc1ed8ed31d92270c73483e30e023b521edc4d707ae0ecc1ed89eb1d9a0fa44e18e6693d70ecc1ed87011d950f6e26b83db07ba0f5c4f589c31cd927ae26b870107ba244473549c59cce0f64734491187ae270a41cc839118d22ee78e86209073110448889c51072206c3c483cd01063bec6a586071bde033432e86911f9222ea41cc4d70a36155c2aa84b7097a14c429b883913da161c4ff49c589ae0f5c22b49c38032004403a41838992155a0c0c18103061eca488c44109ae231c26189e10aad229e1ab828505fa198241cc3b71e7620f44f8458787660edc48844d789ae161c453851b138a27ac41c881b1386231a4f5c9eb1175270e4e1855493e3148c32949eb938a135c2c388a70a36231c4e1855513c346d440d49c589ae146c29889c50aaa206c3c486030a62135c28d89c50aaa206c45388391175271626b8587118d270e1d983b70a6614d429b89e1138627aa41cc4d51071270e26989108b0f159c6ff8dfd0ab9135e45383550a36161c4e184b709a6135c26a8a0313e2118c70980d30f16200c23c49c38b0e12dc28d89c512b6270a4e2c587096e146c4e289c39036134c4e149c588821e241e680831df6352c303842b1159270e4e185528b170dbc1cb458788820ecc2bcc5f707f915862c385810af2162c509455d8aba158478449c38a6a14cc4f0498d898a27fa4adc35512af1e2477d8d6f079920e63c48efb107237ba439c44107660ff42f889f490a713144e1483d8d220334674482d8e9e272240ac0831a2d1fae25f89c48f6f0ecc1f383e11d9117fe2fd85ff04b118de2b9857d0c6d010e02183e900dd1ebe74081271d851bd61aa8f111a951a4e1808f788c271d3c0bd449d8b66127221cc6790871092612480b68ba71c5c19e83330e26195405b85cd04a516862e6865e809f013c21a8872896717c44ad44398e221c4c1d385670ead0f3e38980b687830ea43ab43bf825a37d21dccc5f0c8e319a0e4c1c9196e38741f38e208393072465c83d9197907261ee83e11c6d069e7dc8cb907c63872034c17f1e9901466fd8dff07b23812024c0510dea01240d381c91bf637fc6f085d3024204b46ae8f5d1c09014637a81a70392073402883b900d220546f0406980d2174c86a84410ba601a483043b9809237ea171c83d0d26184a024c051009232ca0f1c50d235101260d381cd1c12069c0e48de10092385409681270242381469e8d5d08fa3d6a024c3e30b6201240d381c9038e402c4188fad22760efc2458de10e2e1c4c09381211a7a3574171806501863fac08a87b7212606ec68a865f087238420d3cda100a2069c65941db99720f9465e41a7834e196c41881e307721bf42ca83c0834f011c0f183b903b6069c1eb83e31b8612cc6fd83cf1c21069e1dc86fd03c6168402383b903b6078c6e1883705da432441884b310da094411a8e111a2a338c03c87af1fe6357402f81a7205a37ea3d7ce110e2e1c4c8f58e188b4316542e843cf8e2e0cf419987130b964364129865e83c70ee40f18e0887730ee41e78e088b23159c71b43cf830a16841e785911bc237ec3d786ef1c311ebe6d0901b0f5e1fac81387011c0916461dc8de100a2061466081df0b4217a41e787170e2a163c2c886898dde332a2c8cca9194e1c5c199871306721aec16582e70b2226344ab85f51a4916463808052879f1c5c38a83b3215d0ee602883b919650f062d985da8773378441683cf07c601246d088531c3217841f180490b621c4c418865b1f5a06bc82c83c1046a0b1424590031c220ee408c8d14879f378441681851b4237ec023859110a60fa41f58dff079e38122c8cdfb0e2a1c4c70c86890952173c41385910dca0f5c81746898e2e140419f84f709de38646fd83b30d1137b60968e489a67)) (q (ReplayFast.packedGroup 6 0xcac11587170e2a2e845d2893f082a19ec2c791d919c63f1c7fe8da123ba34521edd0011bf50f6685890cc87730ee45ef43b780ba40da1dac2f91c290ece23484cb08fd01e6008822f045601e479f43ab80220e1410182851e0633c40a083291a8a008c6f1909087070e0c7c04327866a0c9c15c432d885218e217dc0110b4a43420d1c011034600fa050c2631dea3e5a00cc6fb1e2500461da8a21014212dc00c83ab05f623bc26288f7065a004448691bb120e0ecc2f8890085f7028425b83b70a0e0bec22084b31b810bee1d583db0a9a028425b83b70a0e214c17d83d909ae4644196898d06de14dc2aa8819104621ac3b59109072e1aec1788dc10be21c2226bc3490686260a1ecc36507b10f6e05084b7076e141c1ed87431b810f6e1d580a1065a263442984b7138a156c8c885f707670ecc1fe844123510f664e2852d10721d0c392815502f2152421283da876f0edc34883ab014212dc4e2832d0d561ac42ad8853131a464429b8d5f10ce1f5c43943b7814212dc25f84c5076e20e42ae83d913d90ede34883b687b315344e284d6876f0cb41d580a1096e0ecc1db84bf07b2260c5158a0d06860be429b836f072e1f64435859d221224c435d8fe087b30cb41d580a1096e14341a48d5f10ce21a43eb876b0f5e1fac2988537115a0f644ce47eb8756028425b801907661554220884d0af21faa426c441065a006442689cf110a233a426c36f072e0be444b44d78a9205e2050c9c5014222821d5c9c511410286050832d11b50286510854d01420eac1b7887910fe135c46a850d069200842db8ebd0972097c40d88230d7616d477d876b1abe1c7c3d783970d2219f430385f90b320bc417c88cf2042225c42789b70f5617cc36588890cf61c24245845109b1135e3a188ce80430dbc29b850d1c3900460108011109a135c35a80e6944315344e28f4090e7131425b88730aa92846838881a93870d0c4e1459d9dee21ac777859d2211281e3238ebc93f71b746fe49f5a24618ec11d8ebc93bb0d1c2c549c58ea2233a49ec37d12790bf617e8f7693270dfc1358f2290a712dc00c8852927b0bf485c48ed86f61302463c50d237922d61d483a703ed22b629b85331421222645688d50c222222335c04903ed194e3b2871e87bb0cf44e240a181420ed6463856507b9028605086530c7a19ac45a88ad076a2282329c7510ca512ce25b80190966214a45ac0a1116a22b2442c4d309651b2607681548cd7194c39c88da892714dc39443b58a1646720f5c3750edd051626281448143194c1da80a103d6198c8bc40a18ca6028433584928143028432987390c7a0ed44c9853703d62214287876f0aaa0c4440d87890292051c04184290a461b22442c6530e72264c050863d120e14343b7836f0ea223b20f5c66b0ca5028632983b50882124c0f5917911aa028443f41eb83d6194c31486070882124c39c88db11aa22144378efb0a1a1c7c1a98888910b18f4889888483d7110432984930c0e18a40f5887f02d2277446a850d127a1c7a4eec65303d621fc0b4873910ba21ac46d863d0a6e1cb41b788a0927b0d241a9893c83d7194c22084930a9a07ac46a49c985e242e2329ce070ca60cb42b288c6938b012411549b1a252188210ec351043a05224c9ca2b014224324bec049067a0cac135822a8ca70f74463832d1c0d160613580528a0f149c329432d8e7a0cb21edc5810bee24da196cd6f0a961ce438983b3076e26c419683db0daa134c25a84b70e6627240858a2113261ebc65d87e113f61f5c8df89dc865b1ce44d88d6f138a141c2a58713140e14cc25f8e230e6628842a983491976206c4fd85271df627d438e871f0d9a1a44196897d06021e32711c739140e26c44c98739097e14cc6b789c50a0e154c411876b0f5e1ccc5104e1d86923e4270cc34305f240522a8c50f0aa138568d78ef9128937f6183911e9b8313144fa4d6f8a9a3c626b3c54d22ad3496287834723a132f6286834923a132ee0508900996b1bc44874cb187c639a20bac39102e9329625f80f521d5284e7c78396940711142aa49c5827a27124dbc0e3136d15462a889ff9e620cea4fdc13b0a563c224f8c523090d22d622288b4938b1c4c71144938a52124a4e1c2f9072d1fe63fc88690632210a3b9c6270ee526de1db8527234125261b281548f6f0d5c3db49118d560d7c15e4859850a0e24715484d876e149424048398e2204ec2968f08905b110c37f47cd9e1e051a3dbc28505fa0af23d7c3491ad51eb614282fd0f470df417247939e62155a364c0a101a627ea363c3791d791a6e1b784b88b3b03c435d84b08ac30e246e0455b936e156c26289fa8ab70ecc1db86b12106147c24284e9120e03347788787097e21ac50683db095628ac35d91a4828b034c0a244bd9f0a153a249c3b522410f763a783dc87c309ac79743dd80320f742fb89c887bb0ecc1ee856707f90f7600c882c865b2774308894880a70dfc7db401992220ecc196855f07ba19d41d9832d0abe1e4c25e86f90dde014c39383e1039a0f6c00c43e187c20cb41d9855b1dca3b8c755867d20360b2c2de84928ab73b7c76e8ea90b7619f480d82cb0927441c3d640198e4e12f41f0832d004200642ad8edf1dba3a642dd867d005642fc3ce884d0d8e1b2424982c5022a3a3a2adc3e107663b2a029c79300a5) (ReplayFast.packedGroup 6 0x1c0437781d909fa13dc2578fc1067a0cac0248031008a08a438b850109de1c44023805700ea00d4028867508aa10bc2f7863480a313f4277848109ee14047ac804906720cac15c833305d21c442148051023206ac6ae82c9059a36ea08ccbff164a2e446138c29029630b2023c4f709fa12bc0188047006a01d400b87170e2a0044075c5e9208d011627b833309fa00cc0ec8075002e017402c805702ce011425686ef008e05340b8805f8ea605ca023c33306720b94024804700be355c6a682951a59017e024805f024a350414a8d8880bf0cf419982531bea34446f58dbf1b3a124411b89d2808f012419c832b05720ccc17280471bea37ac6ce8d5709220b546014047808e04740928d40808f34b40958d68808b004438b833909fa216a021c6790ace0f02018c7031c12075402180310e060cac2778045047201741db83a70ace05ec03a803502a90116022870507f1011602181d50e06479427b84fd0dfa1bcc3828595095612cc418865b1f5a01146dd8e4b1c5e21b4369900f20ae34ac11a82c5023235d2022c23909fa13dc2558049096620cc4188f630cb601146c38da51f1221b4673909f1a3101167d6865b04be1a0c0228dab23c2405c6b44045809212348038fcf008235e481b8f8919b1010e6e184390063017c01886fd0b2900c612480eb039e1c0c018804500be011c0be82f100921c2c02185d1106620c47b1865b04a20dc43798d97193a00ac0c88813050245243e482d902461c14725404380be03ac0e7870300620114124817d008620cc2e84043825206c402f80eb039e1c0c0188045049205f42d9817f1ec6010c810412981d6073c3818031008a017c124804702fa0b4c2d9812905e201243888713139a272c0f883a50bbe26844188349072a196c3ec825110d6098c4e041b181d6073c3818031008a017c124804702fa0b3c16985b305e21c2c38887130cfa1afc2ef8c6910621bf4187865b1936396461f8251047a0d247d98394808703ac0e787030062011402f8249008e05f416782d302520bc4024870b0e221c4c0218c6903e20e9461f8349072a1f643ed8efb03622ea413b8c66836307f430584e10f9d010e2d980490e16177c41888370cb60bb4128864103fe38fc6c98c990056064440980430696090a0bec0490e221c4c6bc8da91b6a366c0be859700560f642d683a50862000c41988351ec61fec37988131b7608440d890210bf236c4339863918ce1d5c209863f0a9a112a0d8c67d0dfa36da023c24900be011438180eb039e00c402482191b2636d42cb804703610866124805f008a012410c804707860cb43798d968433017c2d68249008a073c07580490a0213bc3888d791b36165c015843110663d8c0c88813052608441e78cd9031e08646d843cf839e0f3c12443d9809235e401585ad086220cc7b188130422165c0c88293195633641e7c70510a234ca1e1c5ad0092011c82c865b10621d6419686fd1b290cb62cb81b0849304a4659402f8092328c28084ef0e22327c017818f1026330c10882198ce60cb2094c0eb0251076e120804d23a904a60f38dc280bf03ac3818dd307d21c0c02280eb039e36bc0188e4f0e0a390c0248d8b005642dc690812900be076a094c70301d6073c0188e4f0092362c6d78045005642dc69087051c861c4c10c86f31ca60c1c1248c2f05aa04a46b690351a850926381804501d6073c0188e4f0092362c6d78dd3005642dc69083a50de6394c1788307185630f416a90871ada057c5af42198e0603ac0e780311c9e374c0248d8b1b5e011401590b71a421c14721830704e220bc0edc1231ad9011638180eb008a374c38283ea808b03ac022870503b5011610c8dca806301146e98dcb006208661f283ce806301146e980491af6165c6cd85b30dfa1bcc2ef8dd91bba20cc4188f630cb600c47f98d351aaa41a410c40458e2619b438286fd0de6079c1248713008a072405b823507b210cc65b8cb91942329c21a83c2808b012438b87130b96195c11a83eb07b210cc6658ca31942329c2d78597009a0112219c4330b2e00ac2598831093a196c1288da8896717442ef85af1b75127641888370cb60bb412880431a1110ce0248d791b2a365c1288fbf0eb10f660248d8b1b5e394c69085bd009a0f6466043eb83b638ec72183e707d3079c66041db83ce076c1f483eb1c6d073e07581cf1b85105602484150866364c8678cc4882b012419e8501065613bc388871318c6318462f8c3b0ce633845d3836f085a2e8c1ca8c5b07b745a43ed43cf8e0a373a10dc5bf1c1103ae3818e091bfe03ac10d423984be086602481f081d701246c1859701d6086467181d51b4208e465983e90056127211ccda10092360c2cb8033047247748338d14847300cc7fd85be83ab08e40ea8cb2847301246c190cf07b503ae0248d830b2e03ac65983e90056127486783db1b4103ae19e825f0656012411c82291b06165c01983cf1c2207546d080eb1ff637ea1e7c663079e07546d080491b06165c12f833d066608d412990d91bf616fc8ef4239896632cc20a825f067a0ccc5d2866303aa38446d0825504722dea259c0491b060fa40158ba51026198c7b18e11106616b4218421b8e06012410d86fd0b51086e704821b082b1c140f0421b802238240248d831c1a086c2cd8dff09de1404213833d04be))) (q (q (ReplayFast.packedGroup 6 0x1dd4096841d034e024c04b8f5519ca2c0451e86910c0e1c82194c2031e19017e8a387088073080c19c835706fe00e46698329068100e619c837f04060d5c0a680390f1e0a9c1a0813d00bd0f4e2af83df1d5d00e61e9837f040600e419c8cf1034e198c39e8f1e87b32bfc2228ae687a70dfc19c860700523c04155820306ae26fc78b803919e2069c2fd814d039200c42e485c100a6073c384856502e50ce619c835700920aec37c86af00921c5c38a81ef206206dc01543cf84b23e0c0e743c380920cf41ee82290cc6069a1e0c28522150efe38685130f810ede130885e874b12fc2a943958d7613c21a5c53304790cb62378103095d0c8600d801500210bee25f850285db0d2487d839885b314dc28487650d990b4e1b789c28597080c1298f1505f608a2162c3470f9a2772156c7891df63bfa14bc0cd238d0a5677b8eee84f70dbc1a1851b21850946794815a84931e2477d8def1e0a1c72112ce1f1c25088e11182250681022603b80892195052e2be8301050a15fc2b9814a848717ec2e5802a847b14242a942398a8a41da008c011230908de0088958843f004468f421b80222eb210cc01122dd07f60088cde83d300448024101802204020f0c0112299076e0088f6c83ab004432841d3802241320e8c0110f3d073e0088bec839300445bf41b1802227920d6c011199106ae0088d4e834f004420c419180220c820bfc01121a105f60088618829700443d0412d80221dc2094c0110db503ae0088624817300442ac40af8022185a027c0111e790136008885a808b00447eb403180223f1a017c0110d4900ae008858e80470044011400b8016013402285d70062012419584f7066613bc01781f303de15941d4817902ce0164834802a805f00c4022800b0bae012401781f2808f143429b8652805f00c4022800b0bae01240f78057009a0cac277903d005704b481b8154801700ac02285d7006201240fb805b0056052c0758045009a140427b833309de13f401790370aca40f47ac807502e6002c85a402f82fe016c800802f02be02ba017c049005e011c7148d930b2e40dc7f78cf310663d8c7c440478092178441980471ec6361c7c4903719cd011e024883310623d8c7d6903f1a0a3e2481b8cce805f01246bd8dd71b8e34342cb89431fdd00ae024833900620cac01582b904be052c02684b70e221c4c37d8047182630542b283a9181e0084605402b83a200c4022804d02961c4437d859504be4004389856500860ea4094905d0ce619b4378804f0bb220cc7b180b90056379420a8de880571654017802b217e3ea467b821f1ca9052e02290010e221c4c0a581d10086069a0a5c04d0aca011480085d702961d4422e821a829705f40a5417f8e2e1c4c2d0417d80b6140427b84ef09fa40dc81e8f5902f5052e01880450bae19aa096c56520b503ae075804d0e221c4c13881298aca0f02091c513221903ae02686fb0de200c402290010bae012419e850109ee0ccc27784fd036a07dc07582590aca40f481b8f5902e6121c0af914081d7004438a8717030e06dc2c781b31eca03ac33185d281d701142eb8049009a1bec2d4404f8b5e16b472e404d9c0a013c0268045006203ac05c85971bc237ec2d88fef106620c47b18fad1f3e415c0968d3d1aba32cc01a806500e903ae800804c809f0134027804480ab16b47b48562809f40041fc404d808a175c018804903e60154075804d00ae40f484f84ef0a0213f427b8f5904f6184a026c031008a015407581230cda19e4339804d1a1236d46d48437158d0136024804d1b26363c682859303b501362d98431106620c47b1865b009a34447cf82ad19fa41a4680404d8b6610c44188fad0cb6165c02681db20b237c471f82cb0592013c72e8d71104e38a2091c67903c103ae0188049008a175c0f74055808a175c018804903de011401880551bc203ac83480b9024604ac69e4123a0d237ac6d58d411f3e1e7432d812305961b9c72541239b5616cc1998339201e41640d68e21009a08d441391ef1a3903ae7028de1024a357205cc0491b05015601880450bae015483480470e12209c022803100920ce419582bb07f2304202ac031008a01542eb805d20ea1c2202ac03106660ce417280450b2a175c38a84f70e221c4c27e84ad0752010c3ab87090dca17241fc91e50bbe20c432d8fad01d6048c05c80550b2213cc72341239bca0ab46b040eb9b56369405cd0571aa2359405c8d70808b382402281e901d504666118b890c22306a075ce09008a00c408c81d301d61be466340eb994e01246518cad0e2e1c54195833306721a4414b82bb0d12004435d82cb05ce258c07541199c121c04018804902323824022803103a6048c0a586ef02521bbc0be833906660b9c024832b057605fc6f58dab052e0b2c5ff417f825a37820becded1be5052e37c8e088247011438887130296382402280310b8a1be40e987170e2a1bbc2f785dd07a6122c091817d1bd5048e388871307ce04b4091417d9c92392c40f8daa823304646bf414b80860722094c3bf1c95048e0218de8808b3824022871500621c5c008876d01d504660968d8880a30bdc6bb40478092011c6bf8d95053234ba023cd49052e0a6c69b40459c12076401880450e020ccc19c80470dde0b9a023c05909ee13f437790c1095604540068074808b) (ReplayFast.packedGroup 6 0x9521fcc25f0b1215ec1c883e909ee0d848cb8189030a08a404c863307f2181c0c38385071616542c88349068633e44bf4595925a247c48a87af0a2e33d43ed43e987d221ea2c9c38d06810a7e1a3829e8b23061c4a284f90fb6277c5138efb0a2e454227cc4f9128908ee720823b22250a5e0c2835d052e13da2c7c519236d1636313919687f3061c0c483f8858b0dfc13582c48acf0d1c8e443e98e8a41ac1f4456586de0dac4b0454193120dc44a744558a1a0bb20aec54106ce0c8c0c581851f2e029477b815d0fb20bc41cc8f75068625e450f872305750fe61c6845487af062c0c2835b05710bbe1ad830107f105d617782e502e90bbe44984f705de0f5c13d833b141e13863c4881b05f50f5e36b84e085cb0f5c1724559830e062c36e82e687af13dc06b855f07f20d6c191839101ae1d3c39d83d70ab1113e348844e8abf0c3406b42978a360d1c1cc8297104915660c28559144515760c581852089156e17f87a487af061c0c4825f07ae435c12a45598a363a8471c82978d221f6c14b82be8a63062c0c282bb107a0ae2283c25f007d04460c3830102220baa27cc7d91dee21ac26344f791fa0e4430944f38692211438e442f885e0c6484d44e1830e062c1c4912689af14e47cc44d18a1a357a208c13d082108961a38224898f39047e19112807f00fc259c6fd047112461b6836912291156327825488a714342a9444f819a3bf21efc5370e5900fe11c830d01ae0c1c178803f113a221c449889902f6230c1b48281053623443b0909b0c0e184445b88cb1152149c0f8429b8e86232a0a7c30d12ca0c1c4c4828105e2053c84d89a2829f0c344b283071312035c4d4817902f60bc429383df0536053c20889b92382269c225c46908fd0a6e4c48017003e061471989a7022a03dc25f829a87bf061c0078017030a1c1c26a83de853739e4749829b1d0d110e4ba8991142e286c61b82810f9610bc5008e3313dd07c60c3800f002e06142f981f100ea0e8c21cc4d52389109e262823c882b143441244118e260e3c78b43e58a5a25221ebc95d128e09844d643b3861e08e201fc3a1007d0e8e2288426807f0e9c01f90310bee002a01fc3a30312062c1a0800f002e007409d809b007d0b160c4818b06b2465c8c6834084f30c14162408b86b2003c0c48185003a09e404591968223061c00b801f031604447288114866718cc8cb42c5830e005c00f818b06fa0f94097429f85e61f7c812425b86d20dac4a64239830e003c00b8185207640c206bc75301ad05c628d9012825f061c0c587a281af035c3a7897881af096c06b8745001e007c162834305f204bc0b582ef01ce1cec0b8851d1c661a4411c8909144e40344cc42398a3a38cc34882f90686134411c8903132a0344140829f0f861f6c4ee423986de11a417c834304f60e5c3ed8efb1abe145c79d88f082e327dc47a827b13f904be06b88b704b6148426884690902096c2a2852109a21d14162817104720ccc39d8583002e3d5c17c8343082a0e5c3ee878308d203341d986e70df212bc20180f100da04ba199c469027615142c485830af6061c0c48017030a007421c8481029a053c0588f5707ae113c1f88633082208c428287130666435c12e918304fa32a466e8d0d1b361d746eb44398b06005c2298f56847313442a28017003e43cc8e58238886b3cec0a68f9a84b7096c0b5874f112626b445f8343076a24a220ac36d06de24ca12dc74504b60b921efc07503e10b963a78a1e84b7096c3a788fc84b7224c12d82c58e9e26b212dc73b0e9e09ec51140d78e8a15ec0c3800f003e16340c584730d7203b4221844b02e2096c06b83870e760bbc172851307be23844b989851c2e14ec3c382c510d60bc488e910887bf0be434c843885cb061c0c5897f07be240c504834d09763c94078830705c9035e3a28443089605c412d80d7086a0d2434c88e112c6385c20a9028886b1d14221844b02e2096c4bf8903132a14541b4843081af10d44bf890301ae265221ac43519d2238221ac43519d2239221ac2f90502426a12dc47312ca23a44d984350a2a1a643c5880304b6269c1778989082a0a0482042ef830e062c1c3810b0dba0bba225c443001e007c23980ed0af616343a286b9002e05ac44984551366246434c844b092239ec08884d10dba3a14263899f093b0c1c50a4491830e03c407a89a7060e1222225c919002e007c087844b1311115646884550e7624cc246c36f085d11561b6842f885e1b32225c0f31cf5110e06a889288730c1c73f443591d2410c4d144338d5238ca218c34d218510be434876b138510662a390b2882b0bd417b896487f3003c00f818b030a0aec15c86b101d10fae136877287d304ec38883651e2d0f9e7ab84b082bb05741cd43e5a2b20b9a1efc97f05f226ca06bc2f301ad0ce6327873086532b342238ae6834f476c5384039834e0d5c19b80392205099e27c84ff0956159415841a786720dfc78081a70885089e2868b40824304847308e8b024e39da090c2271cbe048473e4227823a046c73241a787be1534194837f0672080c1ab89bf007233c411382bf0b4605fc13381a71c061be43bc4267844e0afc2d187231e2e33c42fd866304ce18cc0e7809902e505fe12c817f04a50f7e1ef875315fd0f7e194808306fe080c1ab89bf06723c5c678874b0eaa)) (q (ReplayFast.packedGroup 6 0x150c1bd84c109760eaa199c53d02720ec41d784bb077e0cca1d5c7970ece0c6a1d1c9f301c625ea1cfc74f11990dce1a4894486cf3f440ad836d13750cce403831b87620eb407a849685df152487942e586ae3f2a14dc14d22aa03b214bc12902cd096e56e844515d1090e1018325051608ac219803b004508e61c281b304aa13e419a82f11a61085638f85170a2631da0fecef710d608ea0f4c6a9090907861d783b10f81076e1c2911a83ab0d5472b41d38a4633a432e80cd10ce37247fb41d18be211442014123898a1b34091886709c61f5c21341cf84d211620d5c37d04de170c88f81b3066a1aec7b7825482930c6c10b821519b605220c8c6470edd062e30184c50f2500e61d38038801f003c2944189801e13da0c3c00f0485052e007814a830b003c1d54079801e01e20bec00f03f905b600781e88203003c080415d801e07820a9c00f03b5054600781d4829f003c0e9412d801e0742094c00f039d044600781aa81d7003c0c840d7801e05f205cc00f025902be007812880a7003c075404f801e02e2026c00f015d00fe007804e805f003c026402b801e00ba014c00f0055008e0078022803f181c6834017874613ec79d400f801e035c00b83b302f5003e00b803f001e014c465400f802e00fc0c2818906c208a40ae83b304720c1c8cb86070276003c00f84b3029e00a41b381110786160a0a7c017007e0d8406b8189030a0ecc0bc841104720c1c18682f1045205340a98443135100a64688029002e11540a740d78e8a035c0a88017007e061c67c415d802e16242bd836101320cca0a8c017007e16242bd8189003e062c0c280d70abe1bfc3c783d71e1a1ac4666412f8daa243a088c25b0a8102ee7cc8ef91dd900762858372800f02ec0168006802f14c41d4829b0aca04443ab829b0aca005c00e825f025e26b2088c25f053600742b28017022204bc1d489ac825f23441728151092204bc28b851301ae27643f188b6825f0b94176855d1049044600e83a9203a10441b0817a802f0ea4088801702f504461d4801d0aca04ec1b08111002e0a6c3ab41118e260e2478b40178aca007406b830107ae005c1ad818b030a0aec14d825f05de05ac0a689ad0b2a04442ac829712be24b40ae89e682231b9c088401781ae0c0400b839f025e05b42ac8fea8b0704ec1b08f168acb09dc00e455d8d22181c2ca814d0aba035a00ec3a9003a0a6c12f88d1113a22044468f750fb23bdc2c8401d803a0ea444e401d803a0a6c461815182d60b9200ec29b11a2097c14d801d12960ea413e86730a1a1534443888d11620dac29a82ed1f2618447ca8583115100764a5800f003a026c0a884110aca0e643ec886b111a22c413188d68a6309c446542978316061415c82bb0a621a4443d813b01c622dc28982971d420d9c7ef88d6852f0d241cc87db1df6062c0c285130d9a20944498691061a0a5c15d4595831206141b082308b233e5c458458d88d2132c2574583a0c6228a2b1c34900a114a6293804f1c65141e294872489ef02b40558023020244f2170c5f304e20b760fa803703dd012e17082dd0681001e0258077000d1386145911688e31b4414682e8886709b478a43f986ca467a1f5c4e10675047e1a387d90fb63bdc3c48eef023e051a0edc30103b50e8e29183a28447012411143b586860ed217ac2f523810f762d68562871b1494219432d8a920cb219cc38d06710c86006832085fb0df417e43638602216219bc5290d6506b619781ac86570cac1ee42c58c3e223a14fc3551dfd01ee09d807a83b70e140ed4279866e11c20f8c59f228506ae18081aa835b0cf40d6417582ae4202079c74702f102c610191448117284c2a9405386c61632014c5070312062c12f805301620d648cb86070052022c1d083e881170d6412f9197011605d4079816904f103ce0b78169111a226446888810c0e03cc1b888c30a1a14e40ad879511263bec1a7871e82eb022c12f8189030a0d641148099003a40ac1d383d6811705d40458a1e82eb097c0c4818506b208a404191970c0e345c04588fc8163141c0078189030a007412f80b1232e08b43c7836306c2020c4498175136623a41e690c70f22268c434865d0d22027429181f1135905d6449825f05ca13dc0c288d111860a7c0ba88988163014c283889d058a0d9c46586070c4e18a40c3800f002e061412f88d111520d2428b871f016221a43b5839705e201d40f642c5858a232a1f4c71122690b1630386270c5222a412f80290312062c162834106c21642162c71300161594058c25f11a20d2428b85f50e3e40c443482f11085014e1fc8507001e062400f8185003a097c029814307d602c44d987df10360b143c888691a9619743038691045a1e3c04e896501ce431c4d1852301ae38cc4d482fb134d0b1628d8189030a0f3439780831e162592058c18713260b14045871321ad014e28380530e220b141f440538a0e16242c181870312005c0c2825f0162264c162835900a61c4c11486551fb205a404540b187f2141c2c4857b030e062400b8185003a097c4748361232e08a404c86330cc6095c12a838b01610fe6283825f07f20bc411c43eb830a0faa1fcc18507f20fae1b183eb11950fe61fc814307221646172817a87f30e442c4857b030e06240c2825f07d213dc1b091970452026431983f90cc6) (ReplayFast.packedGroup 6 0x13e429b80010a1e0ec41d7912f1036155422289e2863f1d4444f84f90a6e000428783b1075e44bc3878137211a0c6c3c887db068e0dbc1cb812b1de10c7635887b68637000427c850f026e0ec41d7870f0a6e139a18bcf3907aa018c16d43158db21b3c0144233841204020f0c90f08d2152c16d8529095d04c6370833882370be42174001873e000446240038a92014c0b3400180020e7c84488fe80030004001811b02621314208408f811e02540114131898a27e208dc0030002234c25f84b70d521d0c293844b140903fe2938109007e44b2001c003092d01be1a4850d0ff21342027cf8f0f5d000e0018001097e2302002c60708a9000e00084b70992131429b850d0e1a0ec41d780030aaa206440d88230fa23bec3b5831d062a04e438e8691000a149c234848301c6013c29b850d0aaa20641d783b10e1a1f4418e813910461dac037892b074605a44e189ae80df17c40f18751113d013e48e896902d2270c4d040058a1a0ebc1d8870d0a6e155440c87d10272248c0b489a503c617cc4f940039172110423488b3088a229446688ab1ec210d435086ad0bca138a000c11b0666125c27c80010a1a1c3c24a834b0006227c28683b10a6e154c40d880108ee1a44411876b0a7a03340f087af05e200141eb889a8007227c28683b1075e1c3c29b908d062a154c40d8efb0e3a208c3b5831d097215bc2b6856b07861ebc80f869c8003046c0008a0b0e862812000c31b11a6125c27c85370666046c11980cd08a60004001853d117222cc22388cd009e2292001c003090e155c411876b000b0dbc22140038aae033440d880108220ec4284847880030dbc06685370e1e0ec41d780010006142c2a7881910361f443f884170c0e0fe437d8e00800714f42ab89d51046121c3b589c312d900061b780cd0a6e000429e89d5090e25b417c834313863e1c3ec87dd1dee21ac3c191a502661aec07889d1086e111c72089bd124213348ad40018a16112429b870f062e15bc0028003000215b42a9869b03c2207417b87830d9621543bb878100de03fc09842338e8626bc3a1833309f2125c393839f063e0e341198530871b0f9429687110a6e1c3c09d83b1075e15042a9908d103620041c683f90d2211dc4f9438d875a108c700849b1bed0c7e24b84f90a6e1c3c1d883ad075e0e3418f908d03c238046fb8d39094204746ac45418a1222e229ec3b10a12161c11e448788d2149c35a80e3090d14c62968e328a5312d426690d8892f236439c88cc892b0ec41d781390a724232248c46f020603643bf443f88d21aa41b3c4cf08fd0cce1cf88fb066614341b34333866623ac3a888fe86670e7c47d843f0a6e0ccc46e811b11f2078417883c305ee238c1df88e6887f242c39e83ab873e05ea199c70f062d0c7e284850b13a90c5e1d883af0272423208dc11b10f907861d883af0aa60c7c40c8317062a1f4208dc11b09f2078419983ab113e03c407b843f0a1a234c3a188cc887f14cc21f8533131e0e1c1e189710a660ec41d68553103220148af86bb0a5110fe44d8113112a0f0e1a182f9063d0eae0f08333073e05e218fc3b1075e022c18e831f21190cce07a834a83c313e41d581e1075a0ec429984970ece20742a9850d07860ccc21f816908a71d0c4d7443f92361d2c49543c389f20eb41d88533092e1d9c40e85530a1a0f0c39988d2878713e429983ad0762125c3b3881d0aa6143408d83c313f210463a189f2878713e429983ad0762125c3b3881d0aa614341d58871101a1dac1e18a2906de14444e18997022626021e1c4f90a660eb41d884970ece0eac438880d0ed61d0c512836f0a22270c557811312f50eae1d683b10a66125c3b3881d08a60d9e482874311fd07861d683b10a66125c406879b02720f0c0ad831f03c214347e883ab06ce1d1c51443ab86361ccc4da431b8e8e234a08dc4f9063614ec239848b073e0eb428483ab1c0237dc26c83f3195e154c1d883ad1032206c4028801092e046c23c43ab8a1214ec38783b1075e42321a5c16911050cce497816913690c6e18d839f07620eb41d7833311f6242c46e8533092a0d2c35d8819121e1fd4402863d092e03c416d80a3087e23ca199c3330756124449a839f143a14cc28983b1075a104424a834b130e1aec40c8805092e03c407b899b070e14a618090b88923144c1cf83b1075a1244492853308220d2c4898819100a125c07880f706c6245a24ac3b1075a457c799834a892305a428983b1092211e4400881b069613e2248c51308221c341cf83b1075a0ebc24a896712ee0d24299823d211a2064411831d100a1dac248449589f214cc24a823c89f30e7c462449587620eb41d78819104620143e8876b092e0c7418a80f101ee04741cb836313150eae1cf83b1075a0ebc50c8a29125e14cc11e88190fea201424b849501e21aec16d890f014618f421f89e886671ccc46c431b873e0ec41d78139078614f407a831b066620343b3879b0756056c18f87d30a1228744d58737143113de88984371c81138e205802883c30ec41d681e0889f3bec3c48def089e1972260c5450b1912ce35a8f128923125c08e83968887270c44a441187621b3434c8fb487af0d7488043c38a7a0c6c3af91ae877f0a146be41d383a61a443f491c50c0e20547cd41e183c2201c24b43b38d221c7c30387e88757))))) (q (q (q (ReplayFast.packedGroup 6 0x110e049802281e711ac079443785b610d67e28100885f18b430e802886470bfc0c9828506461fb220bc3070d561e32191c3271b1a371410280d900450b8e2cc82e32065080619182008823080c1c5813d06b626fc67f815101750fe62868555101644421ebc7891de50f560c98dd503e50f0e2cc83b38d3a212c1cf43b18e2a3dea1d7c20304d2205a1d6c6cb101e0e7a171c83f07550a8e15191cc8003000417143ab80021fba1d1c0010ffd0e7e00087fc869700043ad432380021d8a18fc00117150bf6102810085e7181c41041d189aa0742168c4d50fd102c613680b0858f190c39485bb0875032e136820306c20e2c09e8775137e382c05c8259079e0364678828709fa032a14ccceb06ba0a1418091011f560c840be828382523f1211cc0991a8d084e17b895283f30ecc38e41c9850a19820bac09907c104562f88c5c81df1aec075c93d235a0bf2063c0d704850306323844521cd001e0608006817703ac487400795fa001c29f8ae2800f001c1414065818e0192003caf90e86001a00bc36f068a098c1308768800f2be4003873915f9001e0008afb0a1a005c45e8ae3017629b40038abd06922be40778a8504da02c456b8a03088a206440d919d234621ac77d863f0c86442426891510cfa16642b887bd04c903be57c836f0c8e04e43b78ad7088e02643149063159502ee2868353000e2af41b780bb15ae045475091a308aa008434884410c0e12dc07740bb8a1a02ea08ac115150a0d4c57c8007157a097c0ba860706de17cc0e48441088e2b2c00f84b70cf6193449b417586de14348a8876110ba21a4178886b0ed6442439686bb0c7a05d200fc50d008e007c75e41c986de14342aa919d03c6208c31e84b70ed61a6c04586bb05e205d60ed87af155504561a9850d06f2098c323886f0ede3af477d8441088a12dc463871f15ae1a4430380ef8fd2423a003c017000e05a452a4017802e2be2032c0650229005e3a18af90e722be45718afd002e29b457d9199147603bc56b8a031032206c43587891df6098c1e68d4b150a020c303826d07c205d455e40ef95fa005c5368a3b15f60d548cc800714aa04f431480ef0ea22a1455e838b04da0cac0ba85550aa6110422384b71596074c2f88aed212e431c326864b15321dd40e44175903605d44114017802e030639c8af8802f2be45718afd15f628ec45d8ad706aa1c3409b800714aa03bc542838b018211042238acb0ea22af41b780170be2097c139886b22121cb435d863d0cf6181c68b86f504260bc43e7911b058e2aaa060d199147603043a88abc82eb1e2477d876b1e3637bc32e89dd06b60a6454c4139888a191c8ce401786de466451d8ea10ace11540108475019a181c25b801715d903061a891a30aaa206c3c48efb018103be8cc8a3b06f2098c323886f10ea1dbc75e87891df61f5c22084b70cba03bc1cf400782ea2bdc39d8006817744444058a02800f2bf40038a8501422b8a028c37b0e1e04e477b886b05a21f3a003c0070e862be2003cafd000e2bec05d8af914da1d4455e835304be01442a1837b060e08e4698863d066a1cb422c887501461e647204177850a0bfc69840bb95f22bec57e800703f22a641a7817701762af48768050817702ec18f41f9871a2af41a4817702760444028c051155505de1798afb03f2055c3a2817685e728ec0fc8abd068e097c2a1837b074629b4101834b15323cac396863d05e63c6c808832313ba346c3ec42f386f61e543ed8e41072e028c1798259070a2aaa1d1ca3b0a3607e455e834704be0dec387813904e63bdc43584c703662aac68182d11a9605243e741f9947607e457d874d07462bda0fcc37f04be0d5483d8a6d04e607e45558305210909ce28d878710ba030610e8d4a800f2bf4003827301822bec0ba874515ed05d61398174818322f411a8a99157a0304141caf70e9e2be2060c0010a860dec1a183990fb221ac396872b0b6a3bdc720841508aa32f434a8697018109ce3a88af881e7036c79d40bb84e614341bf8543040602c468d8ad71032280c571400795fa001c0798af701761d1457d40bb8a8605bc55e8e39069201443ec8aab070a0a1405d8d2681e72bf40ab854d050603cc57d428395f2000428682350a860dec45e8751157a32f417688251c7216643ec8ef710d63904395872d0cfa16d4060c4370c91001e57e8a3b07462bdc57c80070e922bea003c00714da0a4c45e80c1157a1d5457c40c18002146c1a8854306f61c3c09c8f3705da20943ec860f0c16052477b886b0f9e3f44395872d01820b4433f85b5050502ee180830b155602ec55e43a382ae41f21cfc1d315d9001e11a854306f622f41ad838d157a0d1c1cc87d90fb63bdc43587891fa23904396839f000e2bdc57c874904da3c6c57d4007800234947788437000d0e7e1e6919315f6146428a8ad709662bb21c6c26b00710d2e1ad820321da09a40c98f0d1556386c04186071a2e2bec3188ad7069600e455e434b8a320dec2c785b923250cce1918d26863f05bc57b431b8f2a21bc3328fd10d7603c449e43178b9e0c5a000c0010636050c1d5431b8e7a236427c80010a1e0ec41d7870f026e14dc84684c9063e271c18f833307620ebc27c8001225e14dc287870f026e4234262831b0f221cbc40d82fb140a25ec4ed89f306731ac47b04333863e) (q (ReplayFast.packedGroup 6 0x11042a68757065a0dbc29b8549069200648be8361027638e41cb825f05e21c2434886871abe2174435872d0c7a19ec31186b90afe15942b381610446126c722407b82ba08e48c7836f0a6e157c00c917d0a9a1aec395886f10ea21dc77d87d70ed645442aa8e390c0e110412f87570dde19ec19586d909a601ec16f8161085501ee33d832b0a920d840b3832f045e01ec25183fc82cb057426985a302ba08e48c7836f0a6e157c00c917d0a9a1aec36c872b10de21d443b8efb0fae1dac8a885551c72181c220825f0eae1bbc33d832b0a920d840b2842b066a1a2c117846f00f510ae1b0813b0682343c101865e82bb08e42af918f003245f42a6842b0ab20572215c2390abe463c00c917d0a9a10ac2acc36f0a6e1aec2ac872a8abf1314579455990ee1dac4378efb0a3338e48a884d109cf097c303869107dd08e62a68179003245f428c8e270b3a146471384d3003245f42a685370472154c35d881b10463bec3b5815d0ab2157c2ae836f0ada38e48a8825f0c0e139a2b6c9c3153d157655d8ac30d9a2a422acc32d0a920d842a681670962048c257832f078e110c2cb8155007a15b20aec4d30ab2058426985590ace0cb41b0815c8ab30cb42a4836102ce12c48928123065e0f1c2218155010205f228cc54909a600648be83610a32030c29b855310461dac2d786dd070e44cc085832d09d640e4031844302aa0eec14d855904be157456045af8a32030c269801922fa08e435d85a3865a15241b0813b02ca057c2588123095e018c27e846d08860a440aa834104060eea28cc01922fa146435d86dd047216765628b0915660d241b482f7011615ae29a8aea8a331534215c49109a60d840b2815f0962048c031844302aa168c3ab423989721a6c1ba8aa2824713ac85140d58ace05e2061caf5154203545848af502462a82021c3350ef900662a680430b620062021c54d008605e2058c62f0c3e00a2015c02b0045010e04c80b11696153411c80c300850bbe68785908473152411c40d98a1a142457940b18a9a036400c854d02f20bbc031854d169610ac06c85190eae02c47ab83bb0db2431228cc0990eae18a483142ef8a9a05e42a68b4b0856036404c83610a92146401e82ef0ad6165c37884b485df15241778597095914662ce854d169610ac06c80990a560d842b583bb0a92080c11885190c5e187c18a84b48b5b103401f459d8a9a05e42a6842b01b205942a48b4b01320d8409d84d305de12c481c84ad229e44542cb8d0f0b221652215c15f02f1067e1018b8481b315340bc816501b216c40cf40d9969603646758361027616ba0cfc54d02f215240af8165033e2d2c06c854d02f233ac2a4815f052e059404c852b06c216742d6817d1fc6103421545ad8a9a05e40af8bcd1696036467585490b5916765e681790a922d2c04c84d30b3916be03185af008a26fa2d8c6ab1e2516be6758b4b013214ac1b0813b00c605f4022840d0b3608c4314862f0c3e00a41e2845d0851067e5a5809906c204ec0cf82a70446343c18a8d23096916b614b806100ae004c1868cf903e602dc2f785e9058a25522d4c6e30ba90f5618683d48b47037c1b0813b00c60f1402289bf0b36035c11845a18df61c1415e459f8dce1bcc15e459d896212b436c84fd02761bcc2ce83351a1608da2cec361027615b42cdc0491ba10b0676a8cb11d9105760ae815509da014c0ce82c08a030de45e342c18eae338419a82c1064d014e0848053008a02020aecbcd092204242b3859b02160d8409d80df02fa01140408501081e0a941a082a7055e08c42ce815d0ead16767de87090b223d7a2b3c08d0acd166e296919b0c3a18b418a8bcd085e1aac388813b07ca037c0be804501020a947de85c50e11010e02183ca8b2f13ac23786c88b2b00d420045918bce17b4014458f8992131463245598a920e2c13681670ab20a6a14bc38b052d163617b82f91811162606a81228b0711a40ae88408af7199c1b081030212014c022808d04ee08ba2b8c8130b2e19c229ec2911a1d146627d8d23085710a4314845c8777114c88785188473059c04c83bb0ead010e01e80990eae18a411c8043085514a630082c488fb11a40b68df8879704240af8053005701147b94019813205e40158018856f152415b40199e2618c42a480190dce0ade69184ae80572d2c0bc802b08a63c4c31880990a560d8409d810b020605841578529056e343c29e822d085619e423d913f00321a7c3538401078a00a2015cf130e222d2c2958549027611a4333847d0a0a10342058053007e00ac1e582ee8adf12dc8ad456d99c21d5a2b5c4cf05dd157e0848103008a157a2b3c09300a5159623690dd095d157e081836100a603b4046815509da02022aec36f1c720e641a18c228537080c1b0813b05363c541148155044613ac2a086dd0d15150625a8541095d138e101826909c515662378549065a12d42a0c4d320024364791453d812614c601a83e48a5303b4011808d07c9146683280ec8a2b11b434744f9803611bc43244e78126065411644e386c23612221c08d088513366238c430d9a3032263c349234512ce262808a8937080c1368228892f0174258449588923e3223cc64f178511de53d8377157202940604475845208b42cf90e0818329ec5628ab701822ae2229c015001203b2032c06504a5) (ReplayFast.packedGroup 6 0xf1e18a868b1a1d00260f781ed0e021bbc2fb85e9001201d402c8496801300247fa83e680970414022804a877f454c38442819e6a1c0437785c722c612c2068c28101a244e21d7cac508ee08e414d8a4a865f278421342ef850a1b741c2830121720af47f48f9c85930434082802a856f0da41b58a78855700a405b82c4854b2b7c2228aea854711a425580671ffd08c634887aa842b3d8441e8fba842311a426791328263151c09841bd899e1b6423e403b80763f720cecaf514862a848638b0882cb2a745788a3f218e2c12002c00522ed03b62628b6a805700ac048802281bf2b9c2228ada81ab14e429a8a50807b3ab41648ec4804b081c11740198e26080c2c940058a9a001420c80190e72001200cc54d02f2009400285470a9a1b5401e84d30e021c14194845d042a12d42378019042a153422e832905b60d841e58165207a010e1608acc807b1b5415b83c6804b001439c854d02f2001436a871306c204ec1c781030ace0424487819d09a61c04382802520d200f406f80450682166c114832f008500f6834810b020603b4271803d105207ca012c005033a1c1437d870109a6042c2b381030daa153406a84ed1056014c6e680250652153422e890f071e0d8409d821109c60ebc2d58669006e0f6474b419d800a04241b0813b0a9a06740de82ef054906f62a6860506521174769419d800a1ccc06c86d5121e0424085856702060e3c07885470e260d8409d854d1696035422d84eb09da20ac255805320de172c20f82a3179a47340ce83351c1608c412f85fb037a164420882f1080601b409a87830fba20741cd85530a6a2ae2151c5cb0daa1c4c1b0813b077e0aac151441f898a2bc21dfc5770aea0a447d142a386c204ec15183bf0e11106620c84cf0daa151c23484ab00ce04ec38985270a0a107c1e280d5007e103c0b6847e81ab0d8406a8154883f151c23484ab00ce149c240906f01b6356c487810e8797151c0aa84eb0a42085425a43c7842a12c21dfc6b90d0e3e841df42a38b960d8409d82a309c60ebe1df853d1ff10a8e2e58bcd030e0a8a155c3f51e590a9636a832d071e1c4c2fb8403006a011407682a506820aac38442ef8216159c39c86d5065a243c1c785470e260d8409d845b0a562d2c1e58ceb05de12942e585290a0a3fe420f83ae85df453c2ca829105dd0ade39c86d5065a243c2a38361024612bc25885cb078e110c0aa82b708b63cb42218361006a165c022829703263dfa15bc4af08da02c415b43d98ae23b521dfc57f0b0a3fe2197cd7303e5085648790d905b5059649c845300c233b200cc567029a110c49c8120800b006400280638e862c1a00cc019000a018c0b284870e8608542858ada82cb0064002806302ca0cbc3a1918b042b14dc2a68adb042a1f843eb83d90aa90cbe25b852d23361aac5e6862d0c3a181421783150bce09de186870882cb05940318019231616dc411876b000a1d0c10ac36f13862a720b2c0630032462c00287430a9a05e4248836f1d7a18f456d816104d2080c1c58e0b079d058657381391511018e002804f8e862b02002c019000a08540278ac516122b7c5688aa1069211240618469099e132417c855710461dac4a2901514ba44cc559404f8a9a05e410a8005001600641b0813b0a92013c23485270cce133c899816509021aec06d915b095604240b080451eae0d042bf8290809f09dc1b78537042a001400c804f15e62b74567849510461dac2b6404f84ee0854002801922fa0d841a483bf009e1b747139133021640e4196860509d6018c01080470886097c3038597045a00f40aa404f803245f410a8277000a18142db804f065d0efe1a4836f0a6e0d8425b85b70d360084023808b10461aec12f860705e21dac3d7832f1c4e042c6be82eb00c20cd41458443045d0cbe55482d9151d09de2a68179042a14dc00c917d156e001455a84490aaa206c77d855d08d2133c2938ac315220d3c38e869109061c7c3038ac106c244cc0a6843304710856002801922fa393413b8ac516122b7c57a8ad10692130c224855710363bec10a8d5f0c0e1a443d58b0684ef420400280191c9a153413b83bf08ae0cba1dfc2770032001414d854d08ae0efa197d17d0c0a0cbc56e8acf08923b4a1dfd17d096e0cbc56e8acf1562112417b87051d810cbe2db881b1df6357c01084e722a109de29b8005003239342a68abb156a2adc24a881910d609da14dc301077d09de55c82630eae032c53d40ff94a61b345244005803245f42a6800501fe2b1456f8179161211a4269913315d62acc29a827681ff153407f817884ef1ebc7c78a0281ff0014726866708d2134c00c917d0a9a152489981650d76456c19684ab0ace03fc0af8161078a1d5c029840f0be215ec0b686070cc63d0c38482f104720dbc3b08add15d204e45454239956e2ae42808a7b088a06420b2d17d02ca0dbc8d288770ed615b43d789c3151d059629b8ab715462ae41ba849f140500162a6823900f600140bc415d95aa1114570407b898a2bd2002c5490472157c8c784d306c20dbc0ae807b0dba389c1c3913302160cb4275903900c6110c2cb8155215600f4101829b0462097c002407b82ba08e48c7855f09a600648be854d02ca01ec3ab85f103c61104197836f0a6e1f643ed886b1df61cb48a8863d0c0e09dc33d432f83c6))) (q (q (ReplayFast.packedGroup 6 0x11b439e80b703ea07b40cb86ef0326153422e8329003a1c041ec91b102e62d2c0668acd004a132402940258992027200ec045016a001413a8359003a0c0c1be80450a9a02cc090807300e20ac40b98443010200940e58229066a0cf402586dd05d1009613a835906060df4038844301ce048c0cb81e5004a02dc29080288103343c1458080804b0d6439b86e1004a41e42be8633045d048e0f7822d08ea17ac21741218166001413a8359003a048c0dd81b90396048429e804501aa470c002801d06060df413a83590e8e45f403a85550a5e2c1c40c83351a4e2962091c0b3000a0074181827506b2043636e907905d614bc7d340e78dbe43c2059c00504ea007418180450a9a02cc073810d090d04861038658821b06e40dd827506b20c0c1be8049032e06540d1804b0a020b2c1a08029051602040b940e7803a02cc0dc800504ea0d642a6845f23862b3480082c1039a1d1c22184748167001413a801d060601140f681f5032e065405940258a8e356c37080250a0a0baa059c00506b20df42a686ef05ce41e4175828b0a0a04340b9822f01021d1c319401d808a02d40228005016600746d18da70706037c3a391b122fa155440c8a59155e377c583401d8a9a048c22d801d09a615e201ec6d90ba9007609080450166048c002827508da01c403983f507e607bc0248193000a0d642a6845b01be0e8415884fd078a02dc0b98747003a00f420f8527225a125423f401d81aa45f42aa8819000a0d6407884a701ce0074293809d230e19bc0614123816600142a683a10562048402280d5238611b4002827506b21d1c004917d0aba065c0c9855500ea0f2c40c84b7099e21ac06183e704c62b9a090c73d000900f604e8e91007a29e2059c0b30242153422d8f3505020ffa090c0b3021f11b400282752151039e2538f4709c2043a059c0df0a9a116c0598f350502010a059c005074211b413a81f503da065c377819301be153422d804506b21cf438086f90bd202dc27680b30962048c7af847f08a60482059c0f12182007425584e908fe181404ece9f1ce9014e53b8a47239e29e200eca7f148e007453c4045800a09d41ac854d061e05a4022815f00a61b743bd8d7d09120cd4145845b01be42ac7ee80e70452015e0e5812080a71534002804504ea0d641c081690e8e04f4029800d21563f741178229087a3c34147822280a701141878275040a02cc02b8061093e42a40f687010dde17a42f7819307b1011613a835907020c3c0b487470a9204f40b38e27020604242618053008a07c431985850afa343c14881931e92436a022c54902ce042408180451c4e04f4195822f04560d040c9868d0856133c04e4053870215240b381090206389c13a8359061e05a409e84a9094212140f886330b0a15f42fe8d0f1eae014c14885f71ef213e2242c3810a92059c25284a10212040c0228e2704ea0d640b4813d065608bc1158341013a064c34380e70909130e3a3830f04ea0d640ca855d05023d2445a85730066130a2aec19503da127401984748ab314d4877454186121de2103c20719a90b2e1be83b0818f06fc06381a306810a3e86f8290851b0dfc1358359083a160416581bf088500ee135820306b200ea0e0c37f04d60d6420e809102ce042414740c7851a07040634025a032009229ec5471ab514be0ca8db280f302c403c451582d202d2240c4690902145403a4521878a16a2240c0350901009601286588a2b016402e90f28a0b043422144ff859213fa280c335040e0ba436f802889ff0bac174828b037200aa27cc3c5094a3914024809c8123025c048442ba1fe10ac25544e19a1e13e2221ce2702e6110c0a6810509c10246048809909cd01e6022807889fb11bc022842a813b14bc04e8fdb20a512d6415854080770f8401d822a801b006c006910f00050f661ac813d0a920e041ec84b5095d13b627f83d8896b4304255449f80c2015c0fa449d832a07ba24bc04911690f1e2a680050e8e1274039807106b209d418784970bee128c0f78193032e068c05a910f0a920e0402283c7085612ba24ec275061e125c2fb877903ea07dc030819709461b741be849d08e212d435c449782be05ca236c3a700090a3e101819f05963dcc0ca828f00450efe116822901620cd428a432782e60e8471641c584ea0c3c1ac805920d201d40ca90bd03de08a431781c5064e05cc2a49001093e11a41df42ab8ea21cf424b86ef0bde17a4155846d02e6057c7f84497892e05ca273c1730742000a261d0e3045912d60b9815f22b5128e79a8fe50961127e2a481c5200212aa24dc0572159125e13a8359061e0e040af8549027a1de40fa80610166400410284ad207210aa24ac16d01b602021f3c55710323bdc1f385391f322efc5e7858917a90f9e1f38b4c8103081c011840f010110f611785a504510a8624a84df0a1a2dd45b48b550fe610f418887f70f860a8224ac55510361f0c77d871b16ea2d543b783110541121e2fb81f6890706fc086848888fb2dcc8b98418855f0dfc135820302760d644c98569045208bc0aa81cd04460abc88a870888ef080c7ec8229045e169431985fb2235073e10181ce885713f43468340883307ac55740818046110c04044118a1a142c5f44403896a1bc425643e796a216245a443d988da1a3468780288797005402c805d0962) (ReplayFast.packedGroup 6 0x29d402dc36b00b501e61a282612345016e1308f3680af01e48bb40139572016c8b880130122015c5ec4091800a14d402d808195860fe453240138a6a016c8b887390aaa20643fa80130072311203fc0350025015e02b8c4880fb34fc3108e13173500e62a48d5b1c4e18f401c405b8e8645dc00280790a9a02dc22d8c4b17b609f402d83fb1d7501e61b28549027a00240098d5b006a389c855807d1fce41fc1dd83e480c3021c0a2405b8c8e315a02bc3790321014e1a283b6808718341d1403b897a098a01cc0a30ab100ae28684c680270024009805500720adc06f87430e72096c02b82a48027004c00480a300562adc55c8a6514f62a8c29a83f906e22b0c0608735158100ae15b803b0e721d0c8be9165008645d402d91890be604e429a802b1516297c25b881080770fec01d873315ce14d456d850b02c23e4c1a28a748073018402a403394e61ebc53140138a9a004c22b84d3006619d422087390e860024015803902f500ae8be91890472078c02940138a9a05ec2a6817900661ce43a180090056096c15280550026015c030d175088a016e540826114d1015e22a8e3900b61f64222886b04c629fa015c02b00661d0c8be8739001200e48c485f30a6e004c11c876f0aaa459431e881b0cf63bec303871f00a729cc1308a8a8073002402b803900a500ae01987390e86002412f802b04b60a9429b801300aa115471c87d910d61cb402d84450c8e29fa02dcad30c2229a202acab7088a2ae2015c25f00661ce43a180090056134c02a803988d2147c01c8aeb14ea2b7c584853507f10156019825f0e721d0c029d17d0012014c1d782b722ca010e7c991a30ad500ae00480330cee19b4339825f0a921ce43a1802b03ba010c7e98e970c0a015c7388ee71dd23bac02a818e805700cc12f87390e8600ac02bc4cf096e45f4004855710461dac02983af056e45941cc40538072030a015c0330cee19b4339800904be1ce43a180530c0a00ac234851f007345f401c823880a73b9c7378e751dd23bac1ee88310cb61bdc75681c71e6a3a5c8678ee080972f343578028808b103c1064043899e149c24040338066134c2a6845b0012010c06f80451e6a0a041fe404380121ccc01dc54d08b609f406f803a806715348bb8179238600240258733008600cc03a805b0089010e0258733008602dc8e1854d08b6002413e83fb008a398c7598ebb05020ee41f18eb68097470c2a6845b001209f401d4043a386002479a8043008b02dc2a6845b04fa0fec7398e9d1d760904544404385b604bc084906e806700cc298403d83de42740fa403b8c720fec0d38eb88073045c8d1401d8406031a004c0050ea20014004826b0072007201ac10b0dc2078200ec01d08d20014004837f04d6080c1ac854d0e7a1d1c2678035060a1b748998483056205cc06a83b10a4e0a340518fd908ee01fc1f081550452181c05881b321ca37f4066818d044617a431e80f104fe1c24348842908820a846c881590a1a2c2201ac01d099e001439e80090a9a00d401d852306fe09ac1018359074e0ac40b98b4b0132205c15782291e424124111403b806a007426780050e7a002406a800d01be155440c8ef70e8e15341d381730a4e0abc31e847d083246ca01ac549027a0074234800500120dfc135854d006a148c29481c1037a12d201ac0050012007426783a70a9205a409e87470e7a11a41bf826b04060d642a6845b01be00d420e8993096a00ec415858309de0d04345911521a6015c0cf40359e3e3c84836837f04060d641f0897d21a6458200ec005001209ac01c800500120dfc13582030e7a1d1c06c80c30a6e00d400e841f0aa500d6002874702d2059200ec8191036346c77d801c80571324568401b9df6006a009c375002500963238a94803b03fc52d4009800a1d44004401ba1ee0f5a009c37914f100363a3917c8013001400e800900260034004800509a614541e3400d80120074002800d002709d41ac837d060602d436e815f1afa0bac2388335051601840dd90fd00f10036006849b0011003600283a1001209d41ac800d00c23cd4198828104ce22d42a0819509fa004c2a480b4802720bc201400d800a0e9c004801d04ea15340fa87010a2a0aaa004c01d000a004c004837d0606003403986dd09fd003600e801300120014181837d0bee1b7445a819509fd0026009801d000a1534012807100e60024015801b0742139c0068b4b1e8a134c25140098026009400e80050a9a01cc038802b08de04fc00d827506b20e9c1d0809109ce00345a58f45018a343c2698009032e088c18a84b1095e0fc468940258026009479a828109a61002012c10f00270074002854d0026009471381b9007a01d40b98035169500f613a835906060df40dd86dd09fe025c0ca81f70df20efa012c013003a001413a83590a9a11b401281cb03b2016c03a809121fa42f401a83350c622d2c15c8327038a133c0b2402580260a040098f350a9a1174194804280270074002827506b2004c181810d03da07d40ca86ef05920baa009c46d003a00142a68025002617a42a68005003a11b401280130e7a02dc13a849d00ea017401e401384ea0d6400981e50df21bbc04883be80271cf405b82c504ea07bc24e819300ea004c2738b4b08a606f4267816d0e110096002827508da07d42f4800504ea)) (q (ReplayFast.packedGroup 6 0x18f477d91bd0d2204c42668491006602ac056812902fa0c34668413188d2149c1b3412b8a9a00e40bc411f807245da08ec3470a1e14e41b6811f0aa6022c08e90ea817f0dbc40d88230f121dac77889dd07320bdc0958c3317260874023405785ee300201cc75100262b6a019c30d04e202fa009c0130066037c22280050e6a1cfc098819f15d22a9c0d580548067004c00281450e661cf4019803900ae2b9c29a81d480af2f0c31e87330012015c0518bb70a6a058409140578012389c5db85350246208c3b581e280732ae429a805680671ce4009c03301be00cc1528013028a00cc0cf834500720d142228aa705ee40543ed8efb22221d0c12d40398a160dbc29b84450216052c14d86dd09a62a548ad82f909660572019c033160e00cc009850b0a6e1554411876b007206541a2858b03db0bdc5574195806606520f1caaf0f5e2ef20cac00914e100e60198013028a142c002810b032a0d1401c41958a1614dc2aa88230ed60b4c004829b171100ce002814500261d0c0048195006629d45848ab3035718448b54033a2ca142c29b85551036208c77d876b0066162c88882f71561065600491650a16042c0ca80398a6e469c2aa86bb10461dac2c582f1223d004e00980df028a004c01c8169158100e601c810f8a9a1d1c0bd4087821e092c3d64039802600e42a6875702d2051201cc0130012069c0d581d50a6e021c01c8b0883ab0fe458241ab945a29cc53a853703a9004e009875100a9004e0a280130e8605a456281690a6e015a05fc38b04b244ac19a8f4b0005004e3a18009017e1d440094125945a1cbc53040bf828a0014021c10b13f500d62a6908880570c0c0d540138a16122c009802b08e600d40928537080e048c1fc8819103624ec5c78b1310d61fd43c48efb225e07ac1ba8d3f0e560b1c6f7871f0d0218fc05f804283c309c43268f70828b35bc0a281c714b105160e380df038e2c1c0e380050a9a05e428585390aaa42840a241c78a9a396a0e2d1ab1585070e1c28fca838322ec52d41b98386095a0c8c301214904965cc8b2b0e8622ec62640b3860202ca08fc3470322047c4a28787024a0a520c8cef1068e047c0958944828b206477b8f99155d003629b84bd0e5100160a28a7f032200340024191828a00140c880df03721cf463f41b986f21dbc3238c6a828b05140c880de834705a452c419f888a002453440398a1600e20a2c191028a00140cf873d160d067e004850b0a6e155440d8efb032f2c148888a70832b2c2453a856b07f106463a880048317155c40d87890315063e53188111561062e310881114810616584911114e905963238b6682c320643fa812082b31984588414b8892111456341458e8e0012043ca43010e29d209fc34506922eca08ec11d142104e61b08322825f142c09c411f8a1e047a091c50b140502260138088824311142ac40d1869a034208bc2b30b35043e1be82e4821b002400340ff870a156a073c385029503561aa82ac8003166400040c787160f3a059c35b030901fe1b5836f15190186286834901150016030807f000a2b4c00480b30e722b6a062c349068e2cda059ca7f01660a9205bc4c5140d018605b8005088a01fc0048a8115d20184534401f8692008412f801e816f0014222874315cd024617c8343011502061aa8957103501fe02a800480fb142c2848c7280370d6c3c489dd1c2e3bc417882f7019a006c5ad91010d622db203cc2631571015e004805680c30dac062405781022ada002c005210100e61fc91110c22139420d4035973e2cc445d8c48805745c46238c59165e2e7429b89b0802745c4009802b0a6e155440d8789006a2c4c1fc8b28806b062c03e8c428027311c62c8b2f18a22e7429b801280572cc40c58c528027142c030400580ae004c01c8035000a2fac5f4841106de14dc2aa88230ed6270c3d78bc105362f2a002c36b000a31bc636802b0a6e143412f82610aaa2eac40d88231df61dac8a88d5f1386181c34883ef182d001629a800500f215542868bb3002e320203cc819104621ac3b5826300b62ed201ac03900ae004c03c8be908222f8429a855510461dac3d78bcb006a2f8c2c4829b178101e601c80570026001403c873918d501e629a807f0a1a0d2403c407f8a6a0dac2a48bb3068a098402d8f930fb21b5409784df22ce1fd431e8469099e441421d407986d63e4c1308739176100e602b8013000a00e403c807f16fa2fc45f7853707f101fe28585351406208c3b5807f06920fe43d78b8316f20dbc8d389c3072e0e1c08586bb13922dda03fcbfd018e0dbc4e1829b178901e6285809100f203542aa853715d501e66468079177100e6002801300ae01fc540850b0a6a280c40c88230fea1dac01c80c707f202da063cb8117aa02d61a28d6a80ff00140098057016a031c06a8557098a01fc57040d590363bec8888a68818f1ce464440b5a2ca02d2062c2610c221152021c467008503061ad801a816f1ebc5bc40b586d6142c29a8a031f26206441182610fea1dac01c839705ee1ce45ca40b185ee301204bc7af155d015e02b8013000a025c058874317cd02c605880b30e8631aa059c01714cd02c63a18c7e812f025c04ec7431511025e285800500ae004c04880970a6e1554411876b00b61d0c5db40978e86322a048c50b0a6a04e450188230ed6) (ReplayFast.packedGroup 6 0x132408a869282230dbc29b8f910b6e011c40d8789043902d600e8751156d02c6387837922621f5435e86c10295028e08b82090045025e18081c881272ce40408b0a80ab09b41c38361027a080c02a406d86b604f41c38301050a44047f482bb1a1e342c08b80af03150076002801d00da1ce4003850b0266206c77d8733032d01b6285800500da1f843eb8133000d01b6002801d016a044403687390e660d8409d850b0a9a001c29984bf0aa620643fa845b01be04bc10180190126035c04b813104be049405180ad01563224090863d1bce243c65a86e71d8a138c00880b082630d8409d801904060e3c3898eed180e33c427182690252049204bce19155d024e06b8096811b024c0468101052d04be399812f17f2142c29984bf0aa6208c0988096825f1ccc3898b05025e025a099c533074904c6389876b151204be1b589c302722a72092c38f00ca0b6a036c06d210104460369176816b0074036807d8e722b02036c73d003900ee10481c2803b01f401d850b000a007403680070a6612fc2a988230ed629d405a8ab2816712fc045406d8a1604440598007156614cc25f82f701ee154c0458819103a0c4c3e3878305ae04d409981a500da03341ea41118166163428580070a6612fc045834315410076088807d0076142c002801d024a0d7409780070a6612fc2a9881910363bdc77d91af14ba061438887ed041204c2097c01d0a16001c29984bf0aa6208c3b58a7500b62a32092c005007601f4088801d0a16001c29984bf0aa620644118ef70ed646bc0928a8d14ba04ac583412586d6016c4e18b8c803b142c1b080070a6612fc2a9881b100200740898af502470a1417f819305723c1c37f401d800e142c29984bf0aa6206477b91af10363bec0928a5d15420d0c0918b09160e189c00e41238e3e048c5834125800e142c29984bf0aa6208c3b58aa100fe270a059c369156502761428387027a0fa4102835b1a1e02ca03ec07d0076142c0a48105097e1a6c2db86c5013a063c092409d8a1612fc2db88230ed6206c77d869b0d7604bc02d911101fe0274545412f8a1612fc34d86bb025e03fc52f412f825e29a20a5c6e9073d052601d850b000a05240a58007097e1a6c362818f8e862aba0a5c149082e01f20a4c03b0a1600140a4814b000e12fc34d86c5155d052e01d814900fa142c002800702962c120c5c2fd0ef5052603e803b0a16001400384bf0d3616dc362881b10463bec3b581490a322ac20b0cefb0692134438f808b0d22181c178882c8293001c28584bf010205840a4814b14b6032c545414b850a12fc0a541498a1616dc40d8efb06de14dc0978ae9050a05220b0c50b0b6e206c1b7853702c1052e2db881b06de14dc0a54161850a1e241ad814b14820c0477881931a51052e77d814986921344045869105e21bfa091c607003901f601d800500fa048c3a18a9c82470dbc29b850b05f20d0c169808b0fc212fc3eb81230e86321a0a2c7bb0d3901f601d850b000a001c25f85b710461dac169881b1df61a6c36086bd06de15b444883490042011c88886090c1a0d2c3dc8265025e2a5201dc07d158a00ec03e8ac082630a1417f8f4b0202170a095c30704e206cc170818908b208cc84c403b8076001403e800718aa142c25f855310363bec3a181c48077001403e8c55022200ec56040d789c606240e7403b800a00ec0034055803a0ec431180d7017236b201dc7430a16020425f8a4b1586015454880cb14f600ec55c40558a16020452584bf05ea0d3c5518055157200ec53d801d0a9e181c6ed401d84da080c1c38361027610cc115832b011a00741a08253015a090a088d17700fb01f43a88b0680fb044403e41259032206c4358efb0a22298c8888ab0823f1b144044111800a001c28580810ea2068a03ec74700fa041425f85370a16154c40d8efb0222047c51691111481047e3c4895b0c4229ca088c1050a1614dc25f8553103221ac288807d0a16154c40d8789031e062c0928a2d114e29ca03ec7470ea204140888b0500fa28fa088c1050a6e12fc285854f103221ac2888751155e04143a883590a6e12fc285854f103628fc2a88305160a072454e4105800a001a059c3010d56342c7f480af020242e201dc50b088a00ea040c37b194901f604082fa80af0ddc652403386de004c1a48d0300a205246a540138fb209cc79b400982220cfc059400580260014019800900ae151c399847917861b5409f863d01be04ac55782f706d240543f087d70aae01f425b84df22ce04142349104820b04fc1cb87d90fc21fd43eb807d09b6143421d8c6c80fb155429a8c6a80af00cc08f8013025604c402b8145029604141a2807d18fd04160048bb080fb14dc03e810482971d0c02b41458a5a10fa082c10502b9015e0098009006604fc095805722ce04c456f814b0a6e051202bc013006604ac02b813186de0da461a4057825600cc009811f1c9a015c004813f072e1f6c77d81310d22134456e415d8116052e17b8aa482570014021812a828b022c2628ad4820b1314639405785f2015a073c6dd070a04ec1ae830101ce0a145e6819109063d9c014810502a6169c0d080230576082408b403986da084a019c039002631143a180390026311401c80550072004c002812b0086309423c8c490a6e45c46238009172e047c2aa81eb1036)))) (q (q (q (ReplayFast.packedGroup 6 0xd54023832f079a37bc38e860f010a033c33e839f07561bb4204908c8127143c1bc8ebd0c8a190489886bd15d2024c29b850f0aa6206c77d8ebd0e1e04dc1aa80470e3a0604171409d8ea2313a049c3790e1e07ec1a8850f026e140c75e9131008e206440d88230c821b1430787cf0f12060405880bd028d0236264855280ff408c06e80c9209d01ee358846b01ba1684827405b8a6e15aa012cae114d6005c57a401f803e0e4409e8025070e01ec5828a9d15121c443998301050a0d7c355809d0036141c1fd8a710c0e0d1402d87b5044101ee3a1873900fe2a2c54f8b090536001c25f808d0226036403d408da33201ee75e864715d1009600f8025160a2a7454480190b621ccc5388b07002e2b9a012c74315162ac4012873916110096010810d14e6005c574401f80f6007c54483490a1a0dac54e829b000e14cc09984bf10363e4477d83f70126134200fc01900f60d24286854d0e720094546807f14ee222c180829b000e04cc25f881b008e12e475e8efb0d761b0435e85f909a21a442cc85f30696007c384884708a20512012c07b0e720064209850d06d6023455080a714c2043425f80251d79029e1b5811e811b0dac39c83490a1a0a6c0038533026612fc40c881b1f2221ac77d826109a21a440368a7504c629a203dc07b155e01ec08e83910166001c086827d07f6023439388290daa2a243d7836905ee1d8428684f30b3202cc3ed83490e1a0c346de8e9b1d6206040d482cf0cfa1ecc0ff831e811b0e4438c80a680f71ce45eb807b023a29e41a4850d025e14cc09984bf10363e4477d8261011a13445318607046104be00c8413021a2acc531811f80b609843ec87e1082a115443587d7023d04865e78339179101ee39c811d00f60da41a4850d05ee1ebc3b084f30fb21f842cc869110d61f5c546853723a63e1c8d28427096e13242da85f90d7619f413b869d0be2211c4a8834a80f704741b4850d00320bdc3d784130ec213cc3ec87e110d61f5c08f850d0f5e1f843eb8133000e1f6c17b801906d201ec521822515ea148c06a407b8a1a1ebc3f087d70266001c1b482f71c9a01ec2b58060823f1664286853704c646942db8555084e19f4264869d10921fec226411d951e047417b8369069214343b0901509e61f643f0886b0fae1434099810d14ee0da408f8b8d04c62e1a08fc5990c162a8429b80170e5a469421386450cfa1a74423896f0695047639c8a9c81670bdc29983690692143405941198f12412a08ac86f0f2a08ea088c0af01fd041619a828902fd040687a837281af0d5412440c599f61c7200ec0f10981006600d87330036007400c873918f9006600e801b0032001400380bf018a143409988230ed61ebc08a40c58e722aba045c54d0e7a05ea00cc01b0e66001405f801b0202044400c8007097e14cc1ae87130fda044c00e91670116041436b8561018a243c12683fb027e04747c8408b817e006c00e81148033006c39980bf0222040400d801d000a001c39c808b1036208c77d876b022a006463e808d8a1a454200cc739023e006417c80d702310066303839b04be069c2a5813b06c2006478a828b0119047e60d89c3023b0dac5f341158e723112088c0bf2101022e0458132820b1ce400d4101817e45da062c6d7121e15842e68285027a0e2438991cc817f1cf400d4021897e14dc1ba86c50042137425c40938d2201b200dc01b003a2b6a045c50d18f9006e3a1917d0035008628880f7023d006e3a1801b003a2b7a00dc0930036007400280bf06ba031400384bf02661a6c40d88230d8a200477d876b004230cc0898c750256048c5d9805b17d1008634d86bb06de14dc00e834900421344045869105e205741ae839102760e1c142877b00da44047f482bb0202045c1049174818b02fc1b78391003a001406284bf010204cc34d8ebd16c6206c35d86c50c7a0d240108efb16ae011c12f84d10602181c34881db07de2912062c36f0a6e31e45b08349042630c4180811318e2131411e863b13ea206412f908517c902fe1b7801d000a02fc08284bf02661a6c75e881b10461af436086c51df61dac1698c1d12d6300426891510b3217e41a5812b10762f0402d8614817f001c040813316a6208c3b582d28127007404987511891024e049801a816b12fc23185870265024e00e8005000e04cc40c886b0a2202040498c2502d22d5a049c081016a04ac0998169103221ac04940b58ea22d72049cbd904c6310200dc01b0e8645fa00dc005003a02d43a180c500362cd459c8093166e14cc25f813306de1a6c02380211036208c04586c50c0e097c77d876b05f22c9c38e8b230d2204ac1f78b1900b62c5200dc0c5023a0454099881b10461e243b58e170e5e35ac00d8b65183e30d40978bb500b604ac5f5401b818a04cc411876b1ad6206c3c4872f1c2e3bec25f853306de1a6c7c88ebd0d7a1b0412f8121003604446198161017d044677d836f1d7a048409781111766016c0958be882230dbc75e804702221c742fc8941078504be036835b0d62025c63a401b823a2d8c00d8111168904864b58c1d008e1c742fc83c2822b275c63d8c790a6e0dbc13d832f022a30c417b87af09e63e1c37a87d90b3217e443591a50d7e1b0c1d9411584f6306429b832f18e21ac41b7811d16c201b45d7801310d6469435d8111096e) (ReplayFast.packedGroup 6 0x36149804f0a9a000c39e817b00ae0b6c0338fc5000e33ac1ae81430826055c25f830d001a00dc7a8845d06523b1473a8ee11d6a39bc0938e83029a05f473881b5011201dc75683bd10ad00de02b82db00ce0e2c1ae813d0e2604941a08f670a9617dc01b80c907f900de2fb830d21521ec412680ba801b0c341c5813d0e2604941a082db196a13642d0824d03ae42a2001c293009e1534006816919d61d5c355803d0a9a00340b487570a56466c30d80370d5633ac001848b09b20a4c027838b1f8a0c340088a4d036a0294025805e814b07d42f48654809707640f280b4807b02ac056830d002100de149804f0a9a00dc05580ad001a05a4675817d0eae087c1868910806f0a4c027854d001a05a46758fc50eae0c343558011036a01c4854400d800615340bd87470a6602ca001c54d0526013c003805702f60c2c1ab854901d2002c00186d90de21bbc00680ad02be0f4422e84ad023a13ac27d90370851003607480030dde1bc43738293009e001c02b854d02f61d1c8bd830b071638b4084803d001a367c45a400d8526013c1c58e2d104e1b6435d8bcd0336072c18a81ad0bfe42ec31e832907a600342c784c503d630a2006c00d15a1000e2a68293009e001c02b817b0616000c056815f006e12c48008f5f007900de149804f015a002c2a6817b06160d5c37d8701006e0472001c00b0a9a0a4c027800700ae05ec1858bcd0a9204341c5813d1c5a0424001804b0e1217a42f781ad0052094c12c840b039a41bc22e82bf09564024275842880971d1c1858357179a1abc37c80b7007a06dc02581ad036242ec154906f116a12ac81b8d228007001c149804f071638b4084854d00ae05ec18584b70df61c04001803780ea00dc6cc4003800e0a4c027838b0a9a015c0bd8747021a22d40cc8003014a020c194817e81d31534149804f000e015c0bd830b06ae0e2c09e84d30bee03a405580ad026a01cc094821f065a3d9c3738e3d062903a62fb800709a61534149804f00ae05ec185838b1c5a040c0b286e709521004039800301d208246a982be82cb001c149804f071617dc26980570a9a05ec3a3917b06160d5c5e6810d19de1c24348816500e6000c052912b010618f40c284c5160e2cf40c087870f2221ac43483df0cba0dd461c4185960e14dc0988552830346e41e68bba82ff155c098c131103505961c5813d116a051402481619ea606c2018c1e106ba058412982590c9600c435b812c82c719340dc4161866a01f40d6415d99d608620acc1dd03ce358a0a3c16304f2051c054414b836a01c403540c98a56075c6dc8155019210820a4c2ff2131051e09e868482631e248cc8131147d049619a8285024905160db85eb03e9019619a806481ab0354574413586120d5c24b811c82630f348dc8a72823f1034001411d815a02ac1c5813d03ee07d41258199043502de2ff8fa4816b3084129406780ce02da052c2091ee5015e1c5849119d604a47e28002809f029425f804f017e007c3a380b500ae1434284811d06fa047c39e831d0269047602b850d0e8e1cf43a88c390042325a05ac04f003e02fc05281450ea21cf41428747061612fc1ab848b016a0c7408980eb02621aec0998b712262056440d40b5850a00643a3830b06ae122c08e813316e2206c33080b5161a0a141858d0b06fa0d5c09d8b4b1a1e02bc07540b596d604cc40d8efb168e02d48de4145809e007c052873d0ea204fe5ac802116e504e617b87851dd9047e06683770a66122c02b80f509ba094427882f10d7642e48d68f76814b001c09c804f017e007c3a880a481ab111c56740a58e8e15340b9873d1c9a035405284c5023d02961bb87a7014a2b9a09cc04f017e007c3a887470e7a04e42a681731c9a2dcc07681650d8d04e608e8e4d026104d609a8c8481ab143428480d5026b028464941318a1a143c587412f89a633ba090c50d0a12323a08fcc830142324208ec50d0a122db206ac50d0a12321205fca77003e013c3a887470e7a2d3c08f811d098a132425f80bf0e8e047c5fc8357000e2fec06a81210636025c58e40d5898a132426b879517e61ac429180d51ec22c5a08ecbf90a1a14e42a9811d10362064185835706fa0a1404b8d271641047e08f812f097e13140038e4d17e504be28691370a7214342a988191dee2fec1bd84b91fa21aec078893d17a5047e3a38a8a823b143489b8bd2809f420400fc01f009e2a2200fc751009e007c53d40dd837627aa05ec1691521013e02780bd1539033e0fa82dd1f4d02f600f804f0ea22a4205bc31720aa243a03ec19b2301013e027873d00f902ce5828a3f065e2bc203ec04f003e01f2042c2631675013e042801f009d02c60af9022809f013c3a380b0809f013c058c0b101660de451980bd1c9a3b1c55d80b7157102f60038ac30a1a12fc1bc8ebd0c8e2ae205ac50d0d22440406680b481672b14058c1690ea228fa053c751168502761138552810b007c042801b0a6a0274053864704c621d43eb83790a1e04cc2138ebd000e13243a88abb06722ad2053c7511589027658383790c8e098c43a87d70a6a143c09984270ede001c57883390651021600d801f15ce1d0c04e8413010a12fc0038ae9098a13245708093842a2b1a042c3790a6e1c3c28781371d7a44c42a986410c8a206c3c48efb012604344578ae914d2)) (q (ReplayFast.packedGroup 6 0xfea034c739021a0134033850d0a660d0c00c82f9097e04cc5a5809900c2206c41180cd06321f0c77d876b053a1c7c1cd818d0c0e097c11640678e662c12032cac300bf162455d404d8e721cf45604031806201340a689f110c213ec22e917880bb04f42a38713041e471479d80cd0d2201ba02ccb4107d63252027c5f108a2074426a80f307fa01740478f9b0b5a4142026d119087211ea025c2f906d60182022c0e705dd00de29c8ae9006e2c22020c44103a6037a01dca5b042a00ea01ec32502a900ee0e08a4e806f1e1c3c48ac9006b3bdc43584f680631b9c0a7890e804b009455d402780f229ea011c0851639008619980968007050401d4001800615340bc800105260e34027400d809a06b485d4001804e1d4400c80032102000401080310006003400384bf01ea2c142868081194a04cc89b83111032206c55788051df6044c39e871d19221a4424780ef0f6d0036010800100620a4c0278e4d01ce0484557841f226d00062a6800302f20084675803100060a4c0278b71168e14340008b6f02662064402800d0e7a04fa000c3530a1a000c493830b08260a4c027854d0e7a39340738b7301da2dac5ac8537047a011c1ba881b0c0e183c3058ebd09723bec31e85b50d76231c00086910f5220cc01a80f1059a0b5401185db036a3a343808ea280470a4c027854d004500d6073830b046a09bc0118041036a06bc12b882b093e1c04744402384de0c2c1908bcd06fe33ac295808f00220824206804504aa10b40db845d025e00a2006c53306fe0c2c1ae813b050a044c7b38b6b02a61edc006832101d6082401186bb1b02442a018c747004f153400181788043000c83e400d850a070c02482ba80070064149804f001a0e34001854d0fcd00360068293009e09c41868293009e000c35882c3006a0a4c027800d0ea2000c1c5813d0a9a05ec1ae8cd700620cd44df400d8032008400186b10526013c2a6800d06ba05a40718ceb004e0c340548037057e0cd40ee81df17a2012c3ab4035816204a2013c54d0526013c0018021001a0c346758e4d02d21ac41908cd7025204943ab400d8a9a05ec1d4854d02f6000c3588293009e0d5c185805f004e000c1ab8293009e0c2c02f854d006a00f4003873d0042003402c833509ea031c78f8f272232020c29984bf02620bec04e405f850e01ea02cc035071604a40068065052d003601a86b1071604f403e8f67057a0aec31a81170412026c0119119149a13d432a82971b72003201ec6b1071604f42a484cf067201fc0058129023e083a01ac6b10fca03947aa84d508ba178a013c357071604f41428fab0f6e0aec7f480a28043000c3998fcd0e8e1ac4149804f0716009c18682c3004218dc8bb8f4f11be038c66b8fe7057e0cd47f640218006009c18686b105863f341af87330526013c2a683370c3600540888007021e237c0718cd70f7e00dc0968425057e0cd4144832917a217a40ee8187058230ac0108c66804f000c3998fcd0d620a4c027810f11be009c31b809f1e9e0c34161812d0416031a013c0e31f9a0d7c358838b066e33ac0f4803d020a168200ac525087d00360db85e903e9000e00c80030e860a4c027838b027a17cc1868271001a002c013835d0a5633ac02f8075002a02b40b181b5149a383c02c81ef066a0a5c0cd8035057a13d40a68f8a80bf33ac186838b027a1ec40fb81f5036e06d401b80358d460ad40b0400d8526013c0018271061a17cc09587510e861ce42a68451006a01c4039802706ba015c00380370d221abc35180b90cf6181c02681e1036e02ac7be821f02fa12fc006859f0a66019c558805f1d19019e28687651f5d017e558802105ee316201bc3210506004201ac271061a17cc1c5813d21521ec40a281f7036a01240cc908906ba04747e2821f00221a8c0d84027806a000a006c6eb07e61752001c293009e15340018037001a0ea4013817a806f1cf41b1817b02be33ac21b400d801a05a4013c2990d561d5a006c301050a04f41c5817b06ae3d9c0a987b705763fa47ce8049010e0522001c293009e153400183a902f6015c003835d07160c34006854b0e6600dc0b3806702b2017c26c845d06523f14299852b046a12fc7628e751c6238d47708e6f0aae049c40c8e83029a05f42148e71036a0364202802700ee3ab43e8846500d1017e18685f7009632d4200404b871604f41228247137e07cc0cd8150801b0a4c02780030a9a0ea40bd80570a561d5c18686ab064233ac0948fc5002206d48cd862b0c36001c12f838b027a12fc025800d0d560c342a6845d06523ab473a805f066a0a2412e8029228e1704384405f8d561c44186835d0682244415d8245029a077c0ee8eeb1ce21c247738e6f0eba43a48ca400d8a9a1d5c355830d000e0d742fb80710e1210041e486e5001a0a242cf400d819a2abc07b800c8097000c1d48293009e15340bd8ceb0eae1aac186832102523f1400881b50a56466c315871100ae001c1ae838b0e02136465f807100960cd414482a704ba061c0aa806b0846051a025c30d0a9a05ec67586ab0526013c19081291f8a004402b84d90a56097c48880cd029a012c1c58167029613d41f68428809703c4006c4bf155e008409c8c5680070a4c027854d00061cf40bd800d006f33ac1ae8713071602ac056817d02ba087c2cf824f121d) (ReplayFast.packedGroup 6 0x8c286834f0aa6206c77d871d0d220014003801908d2133c6fc4005802a001400d80230a1a14dc2a9881910d6002c2888a308047002c520401b804e0054005805b0055001600d850f0046009c00a801b0a1e00ac1f58007000a11a426785232266035c7d88070804714dc011402b80622c2200dc00f004e007c01e8537008614342a98819060a00ac842801b008e0844003402b801e09bc00f401b801e010c1a78027007a143429b855310363bec04080470062006c291871d0d222064402886b060a14dc00f83850366425401586bb01e20b7c24984990c7a118412a847f0416135401780ce808f002c3a88b0c8087002c00f854d02e6010c00a800b003e15340b9812b00b100f60058031014d009e01e8537006a002c00a917b007a14dc2a98027008e002c16c8a40804f002c01340478ea22cf201ec0150062030a01ac50f004727fc2a940158e8e003e8bb800b80160004018801b001e008c00a84c9009e2a4a011c00b000200542628a96802b00f401a802306de14dc0058001153e018417b801f001e0054005800102562a3a01ec743001d00d6018800b00022a82011c0150016000405e4015838e003e00580011539002e018801b003e008c17c803d0096017c005853706de0b4c3ec87db0fc221ac77d87d722121aec007850d00c2357c09984b70d22001c8ad8469021200fc827400f8046002c16987e10fae00c400d8015007a011c02780d503062b3a005c01f0062006c025805f002a00f40118343027601342868063000e11a42a4804f099e002c899820f006a102c3ed81bd1df60a8c0078d5e80c714341a1801f0266208c3b5812b006901360188047161100f60238015004600f429b82f906863e1c16987e10fae109c31e836f072200c400d801f00ca2bcc302876108a20bca01ec0310079011e3a18015808e008c026801505a61f843eb87db1df614dc17c836f0062006c582850d0ec2357c2aa86070d221104168832880bf02ac7e2401580be0054023405f8046001c026853305a61f6443591090d760bd402380310036007c0258025155d012e6b38022808f013429b802305a61f843eb842715e100f657a8589161100d66b580311565008e01e8751007a05a452c80310036011c25f8007006a13140258af1069e1434264853715ce2b347b0869100461c72023c03d006a14dc018801b003e012c286834f0aa6011c40d86071df605d438e86970d2a05a429b850d0aa620644358a710c16232452c8ae7010244dc88986650c860eb2025c03d0e8e2c1201ec05f007a1624018801b0096132455d804f1569012e025803d069e143401a85370aa6206c77d871d0d22007c018801b00be14ac0318007099e112a031c2f501022a8c0958a4a80bf1534018803d0e321d5a025c05f007b2b043a18ac2804b0e1429581b3004a449c04a80e1007900d6026875100622b12012c307031210d488f402390ba00d4433401f8046143c034853700ce007c19d87891036154c26483eb00d600c400d802500962a2c003821514f9008e0118025145d008e03381690062006c0128067003e018c037853700e60d0c17c836f05a61f6c3f087891df61f5c19d84271636008c58f850d00c2155425b844103f1008e033801f00de01cc16987db0f120cec03187d910d61d0c011406f80c60094033801f006201bc5ee8bf716422fc4287833b086214d43c48bd71036042c21385530dba15bc5fa406380c601a4035807306de019c00f82f90a6e00c400d802500962a2c03084c9009e29f2039c02514f501ae3a1806280d300c40128a8c80c70094544404b804a019c00f8a8b0b122a0a007c691001d009e40d88230f121dac19d82d3165a162459740258096019c00f8063004a1d2c0138031003614dc8cc806900e604cc2a98555000e12dc264844100f2098c43787891df60cec0358a4080f328dc0498ae880e7206440d886b0f12098c19d8a3680d314dc03a833b0f0e1e24435881b04c6109c570402780e60096012804b00ce007c8cc802710de21dc3c4876b06760b4c519402786f2098c0138431146d009601280630062006c025853700ce007c03d8079021a01f403485530aaa12dc264844100fe098c43788771df61dac169806b158501fe0278ac680d314340348ac3002e29ca03ec74300c501e603d8031003612fc09985570a1a1d0c02780d4804b018c0258067003e0de429b803100f2043403d8427004901ee40c882310d61dac13182d3157101e625f874300c9018e031806702d201e2031c04b06f2019c00f8a3f00c60cec1ce83de80f3012c1bc8067003e018c1ef88770ed60b4c56040759482162451c406580ca036404840638c8e2b9a025c067003e018c025807500b71434018801b00b6290c1f5833b000e1e2410a881b011a2b4203ac06700ea007a025c06702d2018c033801f00f20134018801b158a016c02584c9009e2b4203cc067003e018c03ac58900622bd2039c16900cd018e0188b090062018a01ac03522d901c60188a5c80df02fc01883eb1641019e0e3806714b101ae1a781f880cf019c54440698a1a2ba2033c04d00bb0284573404d960e00c639c8001153a022c39c80671ade013400c82f90b122bc4018800708d2133c02e4031809a01a40338d6f05f2162457880190a1a0d0c39e854d0266206c4118efb0ed61c7c1cd86070062))) (q (q (ReplayFast.packedGroup 5 0x28fa00ac02d1582003c3ed8efb0f121f64435802f1c2e2bc428e829f000e144400a4013801229640b5802e801f00bc00a802d15820d241b7839703da00b4560834906de0e5c1788e3904be002452c802f13862a740b5829b147e001c29d800f0d761cac437886b0182004c538400f850a0e1c7bb80ff03760fec01b8d0b001d0026004803b000e00cc1da8ac0806700bc01e803b000e00cc582800906f601040b88a3e808305bc017403d8e822c1a01dc03b005a2b0201dc02f0a8a00cc582800906da270c08d87d915e211a4265866f002900ce3a2802e80132a7401780330e760c040048b0701e203d400386dd214a01745444033955e00bc00a802f0e8a2c140168563158100260168ac106020022016c753005d00260108b071fa23bdc3ec87951df6200401783910e8a00b45828007001238e451f835d02262bc40bb851302460fea016c391050a00bc3a28b0500120d2471c8a3f0226039c57883fb0a260312010c73b005d00260178009002b1cec58340098a360d5401788c906f61d4c560801515e2431c54e800907320bb43ec87db00423bdc4358789155e3f447209113079a37bc07c80fb00a200cc03b85f9005a08fc1004009802a2bc48638a9d1582146c0048a7107f600cc0bb8aae8013097c1ad800906e604043ec81fd1511002612f837b0a860bc4060886f0f2a04543958fd115120b340048aae802b2b041bd851b002a10c454e4015805e2b0400a800701fa2abc01083011c72097c47687951dee03041398a70806f0bfc1428387027a0d6c0368d0f1a161a8c05780dd046d008618082850fb200843ed40358002007c17a8018802f005c00d400180022ab2018c001150d00be0008afe8057000455f402980022b62013c00115dd008e0008a56803f000454d401d800229ba00dc00115c900660008b02802b0dec2a1844f10de1e54332815b0d760072007c7150e2e00a2006c001157e29bc1308a86800b000454d80051601002e0008b00800b1b3457740018002003c3a88a9d0016001400a801b003200348638537096e12fc003801f099209ec01187511569008e10a87511575007e863850f06761e2440d855500822bc2006c50f096e00c425f84c509920cec086800715e62b3c3c58a7308d23d843e28691006e034401d91331561002e002801500360064006834f0a1a002c25f84c900ea001c51a8f610d221c744348a3f0ed60b4c3a88a32801b12dc005801f097e13142648007167e2ccc7b086ad0d422d0422880b90bca00340b6401b800a005400c801b0056002c018819d097e1324003821515a1006e00580311485001600d8537006a006c29b8027002a) (ReplayFast.packedGroup 4 0xd402a801b0c8e00c2002c0210056007c1a182f9008600641b783970fb63bec012803300090096010802b003e0be41a1804300320dbc1cb87db1df600b4003853b001e1aec70a8023006a011c00e80250052444401b4025804a0102016c03300860064010802b003e002c016848d004d00b600580210056010c00c836f008e007400f804105f20d0c234802d01e20e5c00987d900523bdc7e880230212017c01f84cf1e7500b6010802b008600641b7801f05f20d0c1cb87d910d6006c29f91090d7643140164047803a00c400d80210056007c17c80530fb221ac131801900871ce4004403d807a0062020d089001100f6131801a802b1c64015800106920bdc1b4817b02f20e4c3ec87db10d63bec39c80190a22001c00d80150062032c02b801d222200a201dc53f003500de00580338e860022016c17900431d44004401584c621dc3b58f750015004e1a283db072d002601780090e8a2c12007c36f1a7500260048a59005e00cc00787db0026046454e4013801e1f6c77d87890fb221ac0168ac106921c344648293002a29c40098a3f026e0f346f7865d1a96085c2cc860b15ce0084583836f0a7e1ecc395872d0cfe16d41a5884701a61a7200ac00f0fb6002452c802f06b60054557816b012e28fa00ac00914b200bc00a803382d6)) (q (ReplayFast.packedGroup 3 0x44c0138003008a0e1400880070782041c0df84bb08c603c4011839513d5000602180010ea200ba000c01f003a0064004801b001600ac1a4803b00020dd40028041002a05e417b800d001e004c362802900ae001a00fc0190012006c005802b069200ec000803900461ebc0028041019600c43ec886b0079006e38c8036800b0084015801f000a009c004811b0e86002a002c02102f2010401280db0086006401d80050cce0084015801f05f20d0c00d8f870c7a191c0048031040609b40634025806e0084015801f00820be41a1804300320dbc2938005072e1f6c77d803b1f0e2d2c01485171abe00243488e33000e) (ReplayFast.packedGroup 2 0x874f001100060218021005600641b78003000a01040008113004e0d740bc829b000e003c34886ab0016144c1a48ea10e3a003443188030245003e010802b00320dbc0018031000a000403680170039000e002800106020a14020835d02760e147b381531fd20014000830100820d7414282bb0092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27458 : (runProg 6 (evenMask 217) (s27458,get4 s27458 0) p27458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h12 h34 h56 h64 h72 h76 h80 h84 h98 h103 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27458 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1065,Z4674,Z1065,Z1065⟩,⟨(R Z1868 u98 98),Z5589,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2719 113),(R (R Z6541 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,(R (R Z3982 u8 8) u72 72),Z244,Z244⟩,⟨(R u29 Z1255 29),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u98 98),Z5816,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u49 Z2907 49),(R (R Z7250 u34 34) u98 98),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z550,(R Z4176 u56 56),Z550,Z550⟩,⟨(R u124 Z1443 124),(R (R Z4896 u8 8) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2325 109),Z6108,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4463,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5429,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R (R Z6362 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1117,(R Z4716 u56 56),Z1117,Z1117⟩,⟨Z1954,(R (R Z5628 u56 56) u103 103),Z1954,Z1954⟩,⟨Z2772,Z6576,Z2772,Z2772⟩⟩,⟨⟨Z298,(R (R Z4008 u8 8) u72 72),Z298,Z298⟩,⟨Z1332,(R (R Z4837 u8 8) u72 72),Z1332,Z1332⟩,⟨Z2224,Z5960,Z2224,Z2224⟩,⟨(R u124 Z2975 124),Z7581,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4219,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1483 29),Z5114,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6148,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3183⟩,⟨⟨Z929,Z4515,Z929,Z929⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5464,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2552 113),(R (R Z6412 u34 34) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z1167,(R (R Z4766 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2030,(R Z5717 u103 103),Z2030,Z2030⟩,⟨Z2802,Z6630,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4027 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1358,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1358,Z1358⟩,⟨(R u12 Z2251 12),Z6008,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3016,(R (R Z7689 u34 34) u98 98),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4333,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5188 u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2397 45),Z6208,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u128 Z3300 128)⟩,⟨⟨Z980,(R Z4559 u103 103),Z980,Z980⟩,⟨Z1789,Z5512,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R (R Z6454 u34 34) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,(R (R Z4800 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2083,(R Z5766 u103 103),Z2083,Z2083⟩,⟨Z2867,Z6771,Z2867,Z2867⟩⟩,⟨⟨Z503,Z4138,Z503,Z503⟩,⟨Z1403,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1403,Z1403⟩,⟨(R u45 Z2301 45),(R (R Z6062 u34 34) u98 98),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3044,Z7769,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z756 80),Z4418,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1534 93),Z5279,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6260,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3321⟩,⟨⟨(R u84 Z1029 84),(R Z4628 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1827,(R Z5551 u103 103),Z1827,Z1827⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6496 u34 34) u98 98),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),Z4686,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1894,Z5597,Z1894,Z1894⟩,⟨Z2742,(R (R Z6548 u34 34) u98 98),Z2742,Z2742⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z3992 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1287 93),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u98 98),(R (R Z5833 u56 56) u103 103),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u113 Z2933 113),Z7325,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,Z4186,Z556,Z556⟩,⟨(R u84 Z1450 84),(R (R Z4903 u8 8) u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2330 45),Z6120,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5439 u56 56),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z6376,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z4731,Z1142,Z1142⟩,⟨(R Z1972 u98 98),Z5665,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2776,Z6588,Z2776,Z2776⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4014 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1342,(R (R Z4842 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2235,Z5984,Z2235,Z2235⟩,⟨(R u124 Z2984 124),(R (R Z7590 u34 34) u98 98),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4238 u56 56),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1487 93),Z5139,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),Z6162,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z954,Z4534,Z954,Z954⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5472,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R Z2574 u98 98),Z6420,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,(R (R Z4771 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2041,Z5724,Z2041,Z2041⟩,⟨(R Z2810 u56 56),Z6644,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,(R (R Z4861 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u12 Z2260 12),Z6022,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3021 u60 60),(R (R Z7733 u34 34) u98 98),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4356 u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),Z5222,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),Z6224,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u84 Z1017 84),(R Z4576 u56 56),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1801,Z5522,Z1801,Z1801⟩,⟨(R u113 Z2612 113),Z6462,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1228 84),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2110 109),Z5788,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2872,(R (R Z6840 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨(R Z507 u76 76),Z4146,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1409,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z6070,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3080 124),Z7798,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4431,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1554 29),(R Z5290 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6268,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3337⟩,⟨⟨(R u84 Z1034 84),(R Z4643 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1837,Z5557,Z1837,Z1837⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6504,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z4692,Z1095,Z1095⟩,⟨(R Z1920 u103 103),(R Z5613 u56 56),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,(R (R Z6556 u34 34) u98 98),Z2754,Z2754⟩⟩,⟨⟨Z283,(R (R Z3997 u8 8) u72 72),Z283,Z283⟩,⟨Z1304,(R (R Z4827 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2199,(R Z5849 u56 56),Z2199,Z2199⟩,⟨Z2946,Z7370,Z2946,Z2946⟩⟩,⟨⟨(R Z560 u76 76),Z4196,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1468 29),Z5072,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6128,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z907 u20 20),Z4494,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1606,Z5444,Z1606,Z1606⟩,⟨Z2522,Z6386,Z2522,Z2522⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,(R (R Z4756 u8 8) u72 72),Z1146,Z1146⟩,⟨(R Z1976 u98 98),Z5674,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2780,Z6601,Z2780,Z2780⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4018 u8 8) u72 72) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1349,(R (R Z4847 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2239,(R (R Z5990 u34 34) u98 98),Z2239,Z2239⟩,⟨(R u124 Z2988 124),Z7641,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4248,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1491 93),Z5147,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩,Z3263⟩,⟨⟨(R Z960 u20 20),(R Z4540 u56 56),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5477 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6432,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1193,Z1193⟩,⟨Z2068,Z5736,Z2068,Z2068⟩,⟨Z2828,Z6666,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4042 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1376,(R (R Z4867 u8 8) u72 72),Z1376,Z1376⟩,⟨(R u124 Z2274 124),Z6034,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3029 124),(R (R Z7739 u34 34) u98 98),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4381,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1508 29),Z5233,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),Z6244,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R u84 Z1021 84),(R Z4591 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1814 u103 103),Z5526,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6470,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3883,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1234 84),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2133,Z5796,Z2133,Z2133⟩,⟨(R u128 Z2880 128),Z7009,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,⟨Z1413,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z6086,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4443,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),(R Z5308 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z6280,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩,⟨⟨(R u84 Z1038 84),Z4656,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1851,(R Z5565 u103 103),Z1851,Z1851⟩,⟨(R u124 Z2671 124),Z6520,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z4703,Z1107,Z1107⟩,⟨(R Z1947 u34 34),Z5619,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2764,(R (R Z6564 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨Z293,(R (R Z4002 u8 8) u72 72),Z293,Z293⟩,⟨Z1323,(R (R Z4832 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2212,Z5938,Z2212,Z2212⟩,⟨Z2965,(R (R Z7524 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z564,Z4210,Z564,Z564⟩,⟨(R u29 Z1473 29),Z5106,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),Z6136,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3158⟩,⟨⟨(R u84 Z923 84),Z4510,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5456 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6402,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1155,(R (R Z4761 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1996,(R Z5703 u56 56),Z1996,Z1996⟩,⟨Z2784,Z6606,Z2784,Z2784⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4023 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1354,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1354,Z1354⟩,⟨Z2243,Z6000,Z2243,Z2243⟩,⟨Z2997,Z7662,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4316,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z5164,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R (R Z6193 u34 34) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u84 Z970 84),Z4550,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1765,(R Z5486 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6442,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1198,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1198,Z1198⟩,⟨(R (R Z2079 u72 72) u103 103),Z5752,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),Z6692,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z491,(R (R Z4047 u8 8) u72 72),Z491,Z491⟩,⟨Z1383,(R (R Z4871 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2290 u76 76),Z6052,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3033 124),(R (R Z7746 u34 34) u98 98),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4386,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5254 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6253 u34 34) u98 98),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3317⟩,⟨⟨(R u84 Z1025 84),(R Z4606 u56 56),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1823,Z5533,Z1823,Z1823⟩,⟨(R (R Z2649 u56 56) u60 60),Z6484,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3894 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1242,(R (R Z4814 u8 8) u72 72),Z1242,Z1242⟩,⟨(R Z2158 u34 34),Z5805,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u128 Z2886 128),Z7181,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z524,Z4167,Z524,Z524⟩,⟨(R u12 Z1425 12),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2321 109),Z6094,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4454 u56 56),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1568 29),Z5419,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z6352,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3373⟩,⟨⟨Z1042,Z4667,Z1042,Z1042⟩,⟨Z1862,(R Z5582 u56 56),Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R (R Z6534 u34 34) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1070 93),Z4676,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u98 98),Z5592,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2720 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R (R Z3983 u8 8) u72 72),Z247,Z247⟩,⟨Z1278,(R (R Z4819 u8 8) u72 72),Z1278,Z1278⟩,⟨Z2185,(R (R Z5819 u56 56) u103 103),Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z7265,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z551,Z4182,Z551,Z551⟩,⟨(R u84 Z1444 84),(R (R Z4897 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2326 109),Z6114,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4464,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),Z5430,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),(R (R Z6364 u34 34) u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R Z4718 u56 56),Z1128,Z1128⟩,⟨Z1960,(R Z5648 u56 56),Z1960,Z1960⟩,⟨Z2773,Z6578,Z2773,Z2773⟩⟩,⟨⟨Z300,(R (R Z4010 u8 8) u72 72),Z300,Z300⟩,⟨Z1335,(R (R Z4838 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2229,Z5976,Z2229,Z2229⟩,⟨(R u124 Z2976 124),Z7582,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4227,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1484 93),Z5118,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6154,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z934,Z4526,Z934,Z934⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5465 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2553 113),Z6414,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1172,(R (R Z4767 u8 8) u72 72),Z1172,Z1172⟩,⟨Z2031,Z5718,Z2031,Z2031⟩,⟨Z2804,Z6632,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4030 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R (R Z4857 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2253,Z6012,Z2253,Z2253⟩,⟨Z3017,(R (R Z7690 u34 34) u98 98),Z3017,Z3017⟩⟩,⟨⟨Z671,(R Z4338 u103 103),Z671,Z671⟩,⟨(R u29 Z1501 29),(R Z5189 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),Z6212,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z981,Z4564,Z981,Z981⟩,⟨Z1791,(R Z5517 u56 56),Z1791,Z1791⟩,⟨(R u113 Z2603 113),(R (R Z6456 u34 34) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4801 u8 8) u72 72),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u45 Z2084 45),(R Z5767 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2868 128),Z6821,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z504,Z4139,Z504,Z504⟩,⟨Z1406,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2302 45),(R (R Z6064 u34 34) u98 98),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3045,Z7779,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z757 80),Z4422,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),Z5283,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2479 80),Z6262,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3325⟩,⟨⟨(R u84 Z1030 84),(R (R Z4635 u56 56) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1828,Z5552,Z1828,Z1828⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6498,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z4687,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z5598,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,(R (R Z6550 u34 34) u98 98),Z2743,Z2743⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3993 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R (R Z5834 u56 56) u103 103),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z7345,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z557,Z4187,Z557,Z557⟩,⟨(R u124 Z1452 124),Z5064,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2331 45),Z6122,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3105⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4471,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5441,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z6380,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,Z4732,Z1143,Z1143⟩,⟨(R Z1973 u98 98),(R Z5668 u56 56),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2777,Z6590,Z2777,Z2777⟩⟩,⟨⟨Z340,(R (R Z4015 u8 8) u72 72),Z340,Z340⟩,⟨Z1343,(R (R Z4843 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2236,Z5986,Z2236,Z2236⟩,⟨(R u124 Z2985 124),Z7598,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4239 u56 56),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1488 93),(R Z5140 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z6164,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z957 u20 20),Z4535,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1659,(R Z5473 u103 103),Z1659,Z1659⟩,⟨Z2575,Z6424,Z2575,Z2575⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,(R (R Z4773 u8 8) u72 72),Z1186,Z1186⟩,⟨(R Z2051 u56 56),(R (R Z5728 u56 56) u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2817,Z6648,Z2817,Z2817⟩⟩,⟨⟨Z455,(R (R (R Z4034 u8 8) u56 56) u72 72),Z455,Z455⟩,⟨Z1369,(R (R Z4862 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2269,Z6024,Z2269,Z2269⟩,⟨(R Z3023 u60 60),(R (R Z7734 u34 34) u98 98),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z696,Z4362,Z696,Z696⟩,⟨(R u29 Z1505 29),(R Z5227 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z6238,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u84 Z1018 84),Z4583,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1811,Z5523,Z1811,Z1811⟩,⟨(R u113 Z2613 113),Z6464,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z1229,(R (R Z4806 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u109 Z2116 109),(R (R Z5792 u56 56) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 Z2874 128),(R (R Z6841 u34 34) u98 98),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z508 u76 76),Z4147,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1410,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z6074,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3081 124),Z7799,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4433,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1555 29),(R Z5294 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),Z6270,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3339⟩,⟨⟨(R u84 Z1035 84),(R Z4648 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1838,Z5558,Z1838,Z1838⟩,⟨(R u84 Z2664 84),Z6508,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,(R Z4694 u56 56),Z1098,Z1098⟩,⟨Z1924,Z5615,Z1924,Z1924⟩,⟨(R Z2755 u56 56),(R (R Z6558 u34 34) u98 98),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z290,(R (R Z3998 u8 8) u72 72),Z290,Z290⟩,⟨Z1307,(R (R Z4828 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2209,Z5852,Z2209,Z2209⟩,⟨Z2952,Z7380,Z2952,Z2952⟩⟩,⟨⟨(R Z561 u76 76),Z4203,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1469 29),Z5091,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),(R (R Z6130 u34 34) u98 98),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u84 Z920 84),(R Z4500 u56 56),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1627 u16 16),Z5445,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2523 49),Z6388,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1147,(R (R Z4757 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1983,Z5678,Z1983,Z1983⟩,⟨Z2781,Z6602,Z2781,Z2781⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4019 u8 8) u72 72) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1350,(R (R Z4848 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2240,(R (R Z5992 u34 34) u98 98),Z2240,Z2240⟩,⟨Z2989,Z7652,Z2989,Z2989⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4250,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1492 93),Z5155,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6184,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u84 Z967 84),Z4546,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3855,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1195,(R (R Z4777 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2073,Z5737,Z2073,Z2073⟩,⟨Z2831,Z6668,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4043 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1378,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1378,Z1378⟩,⟨(R u124 Z2276 124),Z6038,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3030 124),(R (R Z7741 u34 34) u98 98),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4382,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1509 29),Z5238,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6246,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u84 Z1022 84),(R Z4592 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1815,(R Z5528 u56 56),Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6472,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3884,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1236,(R (R Z4811 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2136,(R Z5798 u56 56),Z2136,Z2136⟩,⟨(R u128 Z2881 128),Z7110,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4159 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1414,(R (R Z4887 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6088,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4446,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),(R Z5309 u56 56),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z6286,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩,⟨⟨(R u84 Z1039 84),(R Z4659 u56 56),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1853,(R Z5568 u56 56),Z1853,Z1853⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6524,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z4706,Z1108,Z1108⟩,⟨Z1948,(R Z5621 u56 56),Z1948,Z1948⟩,⟨Z2768,Z6570,Z2768,Z2768⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4003 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1327,(R (R Z4833 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2217,Z5942,Z2217,Z2217⟩,⟨(R Z2968 u60 60),Z7567,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4211,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1474 29),Z5108,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),Z6138,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z924 84),Z4511,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5457,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z6404,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1158,(R (R Z4762 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1998,(R Z5709 u103 103),Z1998,Z1998⟩,⟨Z2786,Z6608,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4024 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R (R Z4852 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u12 Z2246 12),Z6002,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2999,Z7663,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4325,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5168 u56 56) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),(R (R Z6194 u34 34) u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u84 Z971 84),Z4551,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1770,Z5492,Z1770,Z1770⟩,⟨(R u49 Z2589 49),Z6444,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,(R (R Z4782 u8 8) u72 72),Z1199,Z1199⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5753 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2837 u103 103),Z6694,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z492,(R (R Z4048 u8 8) u72 72),Z492,Z492⟩,⟨Z1394,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z6054,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3034 124),(R (R Z7748 u34 34) u98 98),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4392 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5256,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2470 80),(R (R Z6254 u34 34) u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3318⟩,⟨⟨(R u84 Z1026 84),(R Z4607 u56 56),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1824,(R Z5538 u56 56),Z1824,Z1824⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6486,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3978 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1245 84),(R (R Z4815 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2159,Z5806,Z2159,Z2159⟩,⟨Z2889,Z7185,Z2889,Z2889⟩⟩,⟨⟨Z529,Z4171,Z529,Z529⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z4892 u8 8) u72 72),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z6102,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4455 u56 56),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1569 29),Z5421,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),Z6356,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3375⟩,⟨⟨(R u29 Z1044 29),Z4668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,(R Z5583 u56 56),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1076 93),(R Z4679 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,(R Z5594 u56 56),Z1871,Z1871⟩,⟨Z2731,(R (R Z6544 u34 34) u98 98),Z2731,Z2731⟩⟩,⟨⟨Z255,(R (R Z3984 u8 8) u72 72),Z255,Z255⟩,⟨(R u93 Z1281 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2186 u98 98),(R Z5821 u103 103),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u113 Z2927 113),Z7275,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z554,Z4183,Z554,Z554⟩,⟨(R u124 Z1446 124),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2328 109),Z6116,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5434,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6366,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨Z1139,(R Z4719 u56 56),Z1139,Z1139⟩,⟨Z1966,Z5654,Z1966,Z1966⟩,⟨Z2774,Z6580,Z2774,Z2774⟩⟩,⟨⟨Z320,(R (R Z4011 u8 8) u72 72),Z320,Z320⟩,⟨Z1336,(R (R Z4840 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨Z2978,(R (R Z7588 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z575 12),Z4235,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1485 93),Z5128,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6156,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3209⟩,⟨⟨Z936,Z4527,Z936,Z936⟩,⟨(R u128 Z1650 128),(R Z5469 u56 56),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2555 113),Z6416,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1178,(R (R Z4769 u8 8) u72 72),Z1178,Z1178⟩,⟨Z2032,(R Z5721 u56 56),Z2032,Z2032⟩,⟨Z2805,Z6638,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4031 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z4858 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u12 Z2255 12),Z6016,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3018,Z7705,Z3018,Z3018⟩⟩,⟨⟨(R Z693 u16 16),(R Z4340 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),Z5213,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z6218,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z988,Z4568,Z988,Z988⟩,⟨Z1799,Z5519,Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z6458,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4802 u8 8) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z2096 45),Z5773,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2869,Z6831,Z2869,Z2869⟩⟩,⟨⟨Z505,Z4142,Z505,Z505⟩,⟨Z1407,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z6066,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,Z7780,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z758 80),Z4426,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1536 93),Z5284,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6264,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3331⟩,⟨⟨(R u84 Z1031 84),(R (R Z4636 u56 56) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1835,Z5553,Z1835,Z1835⟩,⟨Z2660,Z6500,Z2660,Z2660⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1088 93),Z4688,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z5599,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,(R (R Z6552 u34 34) u98 98),Z2751,Z2751⟩⟩,⟨⟨Z281,(R (R Z3994 u8 8) u72 72),Z281,Z281⟩,⟨(R u93 Z1293 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R Z5837 u103 103),Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z7346,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z558,Z4188,Z558,Z558⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5069 u56 56),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2332 45),Z6124,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z883,Z4476,Z883,Z883⟩,⟨(R u93 Z1594 93),Z5442,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z6382,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1144,(R (R Z4753 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1974,Z5670,Z1974,Z1974⟩,⟨Z2778,Z6594,Z2778,Z2778⟩⟩,⟨⟨Z343,(R (R Z4016 u8 8) u72 72),Z343,Z343⟩,⟨Z1345,(R (R Z4844 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2237,Z5988,Z2237,Z2237⟩,⟨(R u124 Z2986 124),Z7605,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u12 Z585 12),Z4246,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1489 93),Z5141,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z6172,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z958 u20 20),(R Z4538 u56 56),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5474,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6426,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3850,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,(R (R Z4774 u8 8) u72 72),Z1187,Z1187⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5730 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2820,Z6658,Z2820,Z2820⟩⟩,⟨⟨Z459,(R (R (R Z4035 u8 8) u56 56) u72 72),Z459,Z459⟩,⟨Z1370,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1370,Z1370⟩,⟨Z2270,Z6030,Z2270,Z2270⟩,⟨(R u124 Z3026 124),(R (R Z7735 u34 34) u98 98),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4374,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),Z5228,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6240,Z2435,Z2435⟩,(R u128 Z3306 128)⟩,⟨⟨(R u84 Z1019 84),Z4587,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1812 u103 103),(R Z5524 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),Z6466,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3585⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1231,(R (R Z4807 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u109 Z2121 109),(R Z5794 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2875 128),(R (R Z6842 u34 34) u98 98),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z509 u76 76),Z4148,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1411,(R (R Z4883 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u80 Z813 80),Z4435,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1556 29),Z5296,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),Z6272,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3341⟩,⟨⟨(R u84 Z1036 84),Z4652,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1849,(R Z5560 u103 103),Z1849,Z1849⟩,⟨(R u124 Z2668 124),Z6512,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,(R Z4696 u56 56),Z1099,Z1099⟩,⟨Z1940,Z5616,Z1940,Z1940⟩,⟨(R Z2757 u56 56),(R (R Z6560 u34 34) u98 98),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z291,(R (R Z3999 u8 8) u72 72),Z291,Z291⟩,⟨Z1321,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1321,Z1321⟩,⟨Z2210,(R Z5858 u56 56),Z2210,Z2210⟩,⟨Z2953,(R (R Z7522 u34 34) u98 98),Z2953,Z2953⟩⟩,⟨⟨(R Z562 u76 76),Z4206,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1471 29),Z5093,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2336 45),(R (R Z6132 u34 34) u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z921 84),Z4506,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1628 u64 64),(R Z5450 u56 56),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2524 49),Z6392,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,(R (R Z4758 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1984,Z5679,Z1984,Z1984⟩,⟨Z2782,Z6603,Z2782,Z2782⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4020 u8 8) u72 72) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1351,(R (R Z4849 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2241,Z5994,Z2241,Z2241⟩,⟨Z2991,Z7660,Z2991,Z2991⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4251,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5159,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),Z6188,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u84 Z968 84),Z4547,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5480,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z6436,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3857,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1196,(R (R Z4778 u8 8) u72 72),Z1196,Z1196⟩,⟨(R Z2077 u103 103),Z5742,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2834 u103 103),Z6680,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4044 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1380,(R (R Z4869 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u124 Z2282 124),Z6046,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3031 124),(R (R Z7742 u34 34) u98 98),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z722,Z4383,Z722,Z722⟩,⟨(R u29 Z1510 29),Z5245,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6248,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u84 Z1023 84),Z4595,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1817 u103 103),Z5530,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z6478,Z2626,Z2626⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3885,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1238 84),(R (R Z4812 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2152,Z5800,Z2152,Z2152⟩,⟨(R u128 Z2883 128),Z7145,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u12 Z519 12),Z4162,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1416 12),(R (R Z4888 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2319 109),Z6090,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4450,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5312,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z6288,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩,⟨⟨(R u84 Z1040 84),(R Z4660 u56 56),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1854,Z5571,Z1854,Z1854⟩,⟨(R u84 Z2673 84),Z6528,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,Z4707,Z1111,Z1111⟩,⟨(R Z1950 u34 34),Z5623,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2769,Z6572,Z2769,Z2769⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4006 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1328,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1328,Z1328⟩,⟨Z2220,Z5946,Z2220,Z2220⟩,⟨(R Z2970 u60 60),Z7570,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z568 12),Z4215,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1475 29),(R Z5111 u56 56),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),Z6144,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z926,Z4512,Z926,Z926⟩,⟨(R (R Z1632 u16 16) u64 64),Z5462,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z6408,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,(R (R Z4763 u8 8) u72 72),Z1161,Z1161⟩,⟨Z2001,(R Z5713 u56 56),Z2001,Z2001⟩,⟨Z2787,Z6614,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4025 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R (R Z4853 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2247,Z6004,Z2247,Z2247⟩,⟨Z3011,Z7669,Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4328,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5174 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R (R Z6196 u34 34) u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u84 Z972 84),Z4555,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1773,(R Z5504 u56 56),Z1773,Z1773⟩,⟨(R u49 Z2590 49),Z6449,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R (R Z4783 u8 8) u72 72),Z1200,Z1200⟩,⟨(R (R Z2081 u72 72) u103 103),Z5755,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2838 u103 103),Z6696,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z495,Z4123,Z495,Z495⟩,⟨Z1400,(R (R Z4874 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u45 Z2298 45),Z6056,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3035 124),(R (R Z7751 u34 34) u98 98),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4406 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z5259,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z6256 u34 34) u98 98),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3319⟩,⟨⟨(R u84 Z1027 84),(R Z4608 u56 56),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1825,Z5541,Z1825,Z1825⟩,⟨(R (R Z2651 u20 20) u56 56),Z6488,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3979 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u72 72),(R (R Z4816 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2178,(R Z5812 u56 56),Z2178,Z2178⟩,⟨(R u49 Z2895 49),Z7240,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,(R Z4174 u56 56),Z531,Z531⟩,⟨Z1440,(R (R Z4893 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z6104,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4456 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5423 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z6358,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3382⟩,⟨⟨(R u29 Z1051 29),Z4670,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1865 u98 98),Z5586,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2713 113),(R (R Z6538 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),(R Z4680 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z5596,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,(R (R Z6546 u34 34) u98 98),Z2734,Z2734⟩⟩,⟨⟨Z267,(R (R Z3990 u8 8) u72 72),Z267,Z267⟩,⟨(R u93 Z1286 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2187 u98 98),(R (R Z5824 u56 56) u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2928 113),Z7313,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z555,Z4184,Z555,Z555⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2329,Z6118,Z2329,Z2329⟩,(R u124 Z3098 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4467,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5435 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z6368,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z4730,Z1140,Z1140⟩,⟨(R Z1971 u98 98),Z5663,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2775,Z6586,Z2775,Z2775⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4012 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1341,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1341,Z1341⟩,⟨Z2233,Z5980,Z2233,Z2233⟩,⟨(R u124 Z2983 124),(R (R Z7589 u34 34) u98 98),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4237 u56 56),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1486 93),Z5129,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),Z6158,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3211⟩,⟨⟨Z953,Z4530,Z953,Z953⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5471,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2557 113),Z6418,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R (R Z4770 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2035,Z5723,Z2035,Z2035⟩,⟨Z2807,Z6640,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4032 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1364,Z1364⟩,⟨(R u12 Z2257 12),Z6020,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3020 u60 60),Z7716,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4354 u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5218 u56 56),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),Z6222,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u84 Z1016 84),(R Z4575 u56 56),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1800,Z5521,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z6460,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4804 u8 8) u72 72),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2107,(R Z5785 u56 56),Z2107,Z2107⟩,⟨Z2870,(R (R Z6839 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨(R Z506 u76 76),Z4143,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1408,(R (R (R (R Z4879 u8 8) u56 56) u72 72) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2312 45),Z6068,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7797,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z776,Z4427,Z776,Z776⟩,⟨Z1553,(R (R Z5288 u56 56) u103 103),Z1553,Z1553⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6266,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3333⟩,⟨⟨(R u84 Z1032 84),(R Z4642 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1836,(R Z5555 u56 56),Z1836,Z1836⟩,⟨(R u124 Z2662 124),Z6502,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,Z4690,Z1091,Z1091⟩,⟨(R u109 Z1917 109),Z5612,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2752,(R (R Z6554 u34 34) u98 98),Z2752,Z2752⟩⟩,⟨⟨Z282,(R (R Z3996 u8 8) u72 72),Z282,Z282⟩,⟨(R u93 Z1299 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,(R Z5848 u56 56),Z2198,Z2198⟩,⟨Z2942,(R (R Z7355 u34 34) u98 98),Z2942,Z2942⟩⟩,⟨⟨(R Z559 u76 76),Z4194,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5071,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2333 45),Z6126,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z906 u20 20),Z4487,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1595 93),Z5443,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),Z6384,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,(R (R Z4754 u8 8) u72 72),Z1145,Z1145⟩,⟨(R Z1975 u98 98),Z5671,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2779,Z6596,Z2779,Z2779⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4017 u8 8) u72 72) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1347,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1347,Z1347⟩,⟨Z2238,(R (R Z5989 u34 34) u98 98),Z2238,Z2238⟩,⟨(R u124 Z2987 124),Z7614,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4247,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1490 93),Z5146,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2381,Z6180,Z2381,Z2381⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z959 u20 20),(R Z4539 u56 56),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5475,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6428,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3852,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,(R (R Z4775 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2067,(R Z5731 u103 103),Z2067,Z2067⟩,⟨Z2822,Z6660,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4036 u8 8) u56 56) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1375,(R (R Z4866 u8 8) u72 72),Z1375,Z1375⟩,⟨(R u124 Z2271 124),Z6032,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3028 124),(R (R Z7738 u34 34) u98 98),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4378,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1507 29),(R Z5231 u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),Z6242,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u84 Z1020 84),Z4588,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1813 u103 103),Z5525,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),Z6468,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3882,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1232 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2122 109),(R Z5795 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2878,Z6856,Z2878,Z2878⟩⟩,⟨⟨(R Z511 u76 76),Z4152,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1412,(R (R Z4884 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6082,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u80 Z819 80),(R Z4437 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1557 29),(R Z5299 u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2502 49),Z6278,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3351⟩,⟨⟨(R u84 Z1037 84),Z4654,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1850,(R Z5564 u103 103),Z1850,Z1850⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6518,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z4702,Z1105,Z1105⟩,⟨(R Z1945 u34 34),(R Z5617 u103 103),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2763,(R (R Z6562 u34 34) u98 98),Z2763,Z2763⟩⟩,⟨⟨Z292,(R (R Z4000 u8 8) u72 72),Z292,Z292⟩,⟨Z1322,(R (R Z4831 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2211,(R Z5871 u56 56),Z2211,Z2211⟩,⟨Z2964,(R (R Z7523 u34 34) u98 98),Z2964,Z2964⟩⟩,⟨⟨(R Z563 u76 76),Z4207,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1472 29),Z5105,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2337 45),Z6134,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z922 84),Z4507,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5455,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6396,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1154,Z1154⟩,⟨Z1987,Z5701,Z1987,Z1987⟩,⟨Z2783,Z6604,Z2783,Z2783⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4022 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,(R (R Z4850 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2242,Z5996,Z2242,Z2242⟩,⟨Z2992,Z7661,Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4314,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5163,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z6192,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u84 Z969 84),Z4548,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5484 u56 56) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6440,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1197,(R (R Z4779 u8 8) u72 72),Z1197,Z1197⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5749 u56 56),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2835,Z6690,Z2835,Z2835⟩⟩,⟨⟨Z478,(R (R Z4046 u8 8) u72 72),Z478,Z478⟩,⟨Z1381,(R (R Z4870 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u124 Z2285 124),Z6050,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3032 124),(R (R Z7745 u34 34) u98 98),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z724,Z4384,Z724,Z724⟩,⟨(R u93 Z1527 93),Z5249,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6252,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 Z3314 128)⟩,⟨⟨(R u84 Z1024 84),Z4597,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨Z2628,Z6480,Z2628,Z2628⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1240 84),(R (R Z4813 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2157 u34 34),Z5801,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u128 Z2884 128),Z7180,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u12 Z522 12),Z4164,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1419 12),(R (R Z4889 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2320 109),Z6092,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4451,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1567 29),Z5418,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3359⟩,⟨⟨(R u84 Z1041 84),Z4666,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1861,Z5576,Z1861,Z1861⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6533 u34 34) u98 98),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z4714 u56 56),Z1114,Z1114⟩,⟨Z1953,Z5624,Z1953,Z1953⟩,⟨Z2770,Z6574,Z2770,Z2770⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4007 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1330,(R (R Z4836 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2223,Z5956,Z2223,Z2223⟩,⟨(R u124 Z2973 124),Z7571,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4218,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1476 29),Z5113,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2357 109),Z6146,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z927,Z4514,Z927,Z927⟩,⟨(R u80 Z1640 80),Z5463,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2549 113),(R (R Z6410 u34 34) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3813,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1164,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1164,Z1164⟩,⟨Z2003,Z5716,Z2003,Z2003⟩,⟨Z2801,Z6616,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4026 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,(R (R Z4854 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u12 Z2249 12),Z6006,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3012,(R (R Z7688 u34 34) u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4330,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5176,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2396 45),Z6198,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 Z3299 128)⟩,⟨⟨Z979,Z4556,Z979,Z979⟩,⟨Z1788,Z5509,Z1788,Z1788⟩,⟨(R u49 Z2591 49),Z6452,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,(R (R Z4799 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2082 u72 72),(R (R Z5764 u56 56) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2839 u103 103),Z6756,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z502,Z4134,Z502,Z502⟩,⟨Z1402,(R (R Z4875 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u45 Z2299 45),Z6058,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3041,(R (R Z7752 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z755 80),Z4414,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),(R Z5273 u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2476 80),Z6258,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3320⟩,⟨⟨(R u84 Z1028 84),Z4618,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1826,(R Z5547 u56 56),Z1826,Z1826⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6494 u34 34) u98 98),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3980 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z4817 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2183 u98 98),(R Z5813 u56 56),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u49 Z2902 49),Z7245,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z538,(R Z4175 u56 56),Z538,Z538⟩,⟨(R u84 Z1441 84),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2324 109),Z6106,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4462,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5427 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z6360,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3385⟩,⟨⟨(R u29 Z1057 29),Z4672,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1867 u98 98),Z5588,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2714 113),(R (R Z6540 u34 34) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27458 ok27458)
