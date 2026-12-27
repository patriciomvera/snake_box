import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s31611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 1071946878650286116) (lf 57349)) (node (lf 8412526040113556504708) (lf 7822122132363240767512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 7379517379178834346028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1130538758749208632) (lf 7986798631) (lf 7986798631))) (node (node (lf 11208417415) (lf 3441021) (lf 1062958370958999622) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 7896107267041817853976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 8265060179407863906358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8657952817) (lf 7305577260705321746440) (lf 8657952817) (lf 8657952817))) (node (node (lf 96766553849992) (lf 1144000075715338268) (lf 96766553849992) (lf 96766553849992)) (node (lf 65424767508531) (lf 9371810766343270563868) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798001593970114710) (lf 747682759690207244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1908921) (lf 6051198666989325418510) (lf 1908921) (lf 1908921))) (node (node (lf 1677910025) (lf 963864884029186092) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150015983770) (lf 963882476215304222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 1153059503383511062) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 9076590800270807924758) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204359) (lf 3539285) (lf 9076861025044543668262) (lf 1204359)) (node (lf 1400875) (lf 94568200896536) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 9371954890327439704108) (lf 15503909063) (lf 15503909063)) (node (lf 128108541542600) (lf 1044943975603830854) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 900803497552822404) (lf 13087473688) (lf 9076861061328427384936) (lf 900803497552822404)) (node (lf 8781505959783715618958) (lf 900805692213149724) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966907023) (lf 8265096213702441074752) (lf 14966907023) (lf 14966907023)) (node (lf 7986913395) (lf 8707610875103090622472) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004497941) (lf 105564055535646) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 13422362654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008923978503880856) (lf 1098963530625744908) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 14093889002892771967038) (lf 6051207677487115059220) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 12416393353) (lf 900819991971561526) (lf 12416393353) (lf 12416393353)) (node (lf 12684992669) (lf 100067235512366) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 792724804284579878) (lf 843843) (lf 843843)) (node (lf 3178785) (lf 891795194960723990) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 9076861030542101807152) (lf 2483200005)) (node (lf 90673421238059478307651620) (lf 7895981166252251250712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532526851584983048) (lf 7822320302841473335342) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7315497005) (lf 138005219033168) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758472331) (lf 954870333587488792) (lf 13758472331) (lf 13758472331)) (node (lf 12282405043) (lf 139648446742556) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 9371954913417183887446) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260727) (lf 8560181037701221892104) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6641530511650192507012) (lf 139646432993310) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 819750793317302302) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 1153059502846640142) (lf 2056415) (lf 2056415)) (node (lf 1056833) (lf 7305793440084505690132) (lf 1056833) (lf 1056833))) (node (node (lf 2080563215) (lf 1008913531800387648) (lf 2080563215) (lf 2080563215)) (node (lf 17114325175) (lf 112162400469046) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 1130538757541249062) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 7305658340891777351716) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3178869) (lf 9445804923614265196600) (lf 1543577607)) (node (lf 8707709976289488486564) (lf 7896017195049270280216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 7896107282434980642868) (lf 13758980235) (lf 13758980235)) (node (lf 17114718443) (lf 1108015258624950299) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603750407) (lf 810733699330375708) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025196665124454420) (lf 7895990175650529263644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510330671253) (lf 137997836746760) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 6051207673089068548108) (lf 16577896681) (lf 16577896681))) (node (node (lf 84023517546408279848181766) (lf 14362001475) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11584834534455200006170) (lf 864791188308672542) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761933) (lf 1130537656821645332) (lf 761933) (lf 761933)) (node (lf 3326211) (lf 6493992586751244533782) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 1008922871206674499) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 139651667968076) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241445) (lf 1098975076504469552) (lf 15638241445) (lf 15638241445)) (node (lf 3440955) (lf 828752496758816804) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 90119) (lf 3424585) (lf 8707908128071660404772) (lf 90119)) (node (lf 10847144912193109418018) (lf 10200793112) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172896167502018) (lf 7822284272944942678060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 107762542051396) (lf 15638257863) (lf 15638257863))) (node (node (lf 1188963496369373188) (lf 3359103) (lf 9076861042636729712710) (lf 1188963496369373188)) (node (lf 105015240155303) (lf 7896125281440327368728) (lf 105015240155303) (lf 105015240155303)) (node (lf 112713566560397) (lf 8265105215404137693238) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726385) (lf 9002677715489687502856) (lf 7315726385) (lf 7315726385))) (node (node (lf 11812323464) (lf 1597470) (lf 11812323464) (lf 11812323464)) (node (lf 65424633258023) (lf 7822338307344378200092) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430150809) (lf 882790748511567884) (lf 14430150809) (lf 14430150809)) (node (lf 2056427) (lf 6789140487533087719438) (lf 2056427) (lf 2056427))) (node (node (lf 3825410069) (lf 810743601377476654) (lf 3825410069) (lf 3825410069)) (node (lf 532541) (lf 1008922871206674462) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 882795697320525860) (lf 17114587351) (lf 17114587351)) (node (lf 3326223) (lf 828744800177422358) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3490135) (lf 8707746005082144538672) (lf 1597579)) (node (lf 11745468587) (lf 105563317338136) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 7527082325669036064814) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1071965573368102982) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 783715955561054232) (lf 9445804952201567518828) (lf 11476770955)) (node (lf 3288719405) (lf 1008892084880654364) (lf 3288719405) (lf 3288719405)) (node (lf 130855441318030) (lf 9371954901322555981888) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577880275) (lf 8560117987306438590472) (lf 16577880275) (lf 16577880275))) (node (node (lf 83417800140907063963435012) (lf 109955995164702) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 15033171998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 747682759824424974) (lf 778323) (lf 778323)) (node (lf 9445881521099734106302) (lf 9445408587055846572052) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 253979) (lf 954863182198366262) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 116559910174766) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 891803996086911014) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 1062931982679932950) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 882806687403638840) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 6715398552731947221016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012103) (lf 8265060175009817395246) (lf 15638012103) (lf 15638012103)) (node (lf 130307833233612) (lf 1071984265065775208) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11610988677) (lf 1144003925751349272) (lf 11610988677) (lf 11610988677)) (node (lf 16308953267) (lf 7379472334386467536924) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 698140414741495816) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386258998) (lf 1044909887320621064) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7822230220957683957892) (lf 13087637548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 954858784151683102) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 1130504671472320532) (lf 1728667) (lf 1728667)) (node (lf 141304358772929) (lf 9002893894868871446548) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 4362330141) (lf 918844286085726280) (lf 4362330141) (lf 4362330141)) (node (lf 4362575929) (lf 112163071557696) (lf 4362575929) (lf 4362575929)) (node (lf 7315726437) (lf 1130511270421233712) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 6789194542823244169252) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3162487) (lf 9002902928456405270596) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 7379517368183718068248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 9371864822732938641460) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 1130537662861443182) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215997190170861578) (lf 864780749122306076) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 101716973625493) (lf 7084360458003596869660) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 1130533257969762312) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001657) (lf 6125057699778824273932) (lf 17249001657) (lf 17249001657))) (node (node (lf 118207768879239) (lf 17046986878) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548443) (lf 1144014369366392862) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1130504671606538262) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 738672807629848598) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 1144037461594194016) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 6641611587432091074604) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 882806692436803640) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 8560172045895129923620) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 9445777891021384646692) (lf 548883)) (node (lf 100617059360903) (lf 819738698689265688) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 7527172396562072010796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 1062957274601717828) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188989885655097350) (lf 3473791) (lf 1153049056546455632) (lf 1188989885655097350)) (node (lf 131403519221903) (lf 8265105198911463276568) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970472097464516) (lf 7896107289032050409536) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8657903697) (lf 675614716265152520) (lf 8657903697) (lf 8657903697))) (node (node (lf 10134659219) (lf 95668450738206) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 8265105201110486532124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761433) (lf 85221547048972) (lf 1761433) (lf 1761433)) (node (lf 1711438234930348092) (lf 8560027918612425900046) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 101715094462613) (lf 1144009973803499566) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 1144037459110920222) (lf 4094009373) (lf 4094009373)) (node (lf 8657838161) (lf 137999715794980) (lf 8657838161) (lf 8657838161)) (node (lf 3277079) (lf 9445561710542689075222) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1062946276331094064) (lf 1089541)) (node (lf 15772016811) (lf 117657945423896) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 7084369475098456277038) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 1153059506604736582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143932939) (lf 810731500307120152) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879702701) (lf 98966515908636) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 9371954905720602493000) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 7305793433487435923464) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626131) (lf 116553870237726) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 819749693805658142) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765570287955020955674) (lf 85221681266702) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2105473) (lf 738671708118220820) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 918839882200670272) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 105565196386356) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1044926383417786406) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 8781695096670051434518) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 891813886658396216) (lf 11074117765)) (node (lf 97318390243469) (lf 7895990173451506008088) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 9371954891426951331886) (lf 13490495625) (lf 13490495625)) (node (lf 1067481769849749676) (lf 1108013062084804712) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758734477) (lf 107212852936732) (lf 13758734477) (lf 13758734477)) (node (lf 31339638579237) (lf 8264916049926136627228) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544200348022960848916) (lf 792718755695558664) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880247) (lf 1152996279988125704) (lf 16577880247) (lf 16577880247))) (node (node (lf 30238650343447) (lf 12886237248) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 819754091852234782) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 85222083919892) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 1044916484390387732) (lf 3187075) (lf 3187075))) (node (node (lf 6510092319) (lf 1144024264971190339) (lf 6510092319) (lf 6510092319)) (node (lf 8657575985) (lf 139650862661696) (lf 8657575985) (lf 8657575985)) (node (lf 7315693637) (lf 138000521101360) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 8560081973902582349860) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3309943) (lf 1098986069003206724) (lf 4765048839)) (node (lf 61026184060971) (lf 7379562404179991855128) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132727140421) (lf 9371954894725486215220) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449976937) (lf 1153059509289091182) (lf 7449976937) (lf 7449976937))) (node (node (lf 11745222791) (lf 918820090991370268) (lf 11745222791) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 7527091322972686172188) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419007622332438) (lf 1153006725885853704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248985321) (lf 7305649320498383061004) (lf 17248985321) (lf 17248985321))) (node (node (lf 963870386017198226) (lf 819749701120606252) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564827) (lf 963875879145439262) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 85222218137622) (lf 14832738461) (lf 14832738461)) (node (lf 3227913) (lf 9076536757075279380502) (lf 3227913) (lf 3227913))) (node (node (lf 10773348923200854310916) (lf 85772107743256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 7822203208151649861676) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 101165472284728) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 891802891542118436) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 9076590809066900946982) (lf 1204357)) (node (lf 1035927981531652258) (lf 954846689523646488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821732469624815622) (lf 9371864818334892130348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1098986071620747332) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370119) (lf 878287699444989976) (lf 1153051255569743952) (lf 110511187370119)) (node (lf 7010555477762724118670) (lf 783712100156686364) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 7896125303430559924288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577380159482921549872) (lf 9445408580458776805384) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 14161207443) (lf 107214463729694) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 11677319198) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745049) (lf 1062934733606715404) (lf 1745049) (lf 1745049)) (node (lf 70927023792239) (lf 1062927584633421838) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 12416393367) (lf 954862082686738484) (lf 12416393367) (lf 12416393367)) (node (lf 12953559213) (lf 109962706092076) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 1071946881670430756) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522845) (lf 8707745990788493377558) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 8781695110963702595632) (lf 4630585349)) (node (lf 26941055082509) (lf 7084324427007554584600) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 7379562416274619760686) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 138004547862608) (lf 7315742797) (lf 7315742797))) (node (node (lf 9887797112474035109892) (lf 878307490654584856) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466419) (lf 112160655638556) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060552) (lf 9371909871923351961676) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443547829) (lf 9002893888271801679880) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190661) (lf 123156241842206) (lf 99516071190661) (lf 99516071190661)) (node (lf 11511056563710617616408) (lf 963864884028997662) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056413) (lf 1062934733740933134) (lf 2056413) (lf 2056413)) (node (lf 8658083937) (lf 828743700665794580) (lf 8658083937) (lf 8658083937))) (node (node (lf 990878240020267148) (lf 963875879145463872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 117659824472116) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1071947981182058534) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 9445795897723312766998) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 1071957873766563896) (lf 13221798021)) (node (lf 130304812884133) (lf 7084360455804573614104) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 7379562419573154644020) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 1071986464089030764) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552966797) (lf 774704902311346204) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 7084333436405832597532) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 1130511267736879112) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 9003074032256896827400) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832446984211) (lf 13690830883) (lf 47832446984211) (lf 47832446984211)) (node (lf 499739) (lf 954862082686615582) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 1062934734143586324) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 9003074038853966594068) (lf 3260675) (lf 3260675))) (node (node (lf 6510092313) (lf 963882483530252364) (lf 6510092313) (lf 6510092313)) (node (lf 141300197695665) (lf 123158724870216) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 1062946279485440048) (lf 6778560549) (lf 6778560549)) (node (lf 3277113) (lf 9076590807967389319204) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 9076843027138708570180) (lf 13355786375)) (node (lf 25841409253391) (lf 8265006119719660945432) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 9371810780636921724982) (lf 59928551661581) (lf 59928551661581)) (node (lf 8657952873) (lf 8707502788712033533960) (lf 8657952873) (lf 8657952873))) (node (node (lf 9597722761) (lf 963856087936163868) (lf 9597722761) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 7527136358968959959068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650887) (lf 1130484879725854732) (lf 16577650887) (lf 16577650887)) (node (lf 2007225) (lf 9076536751577721241612) (lf 2007225) (lf 2007225))) (node (node (lf 1253401) (lf 900814488306475052) (lf 1253401) (lf 1253401)) (node (lf 2056371) (lf 963880277192015902) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1062934734277804054) (lf 8523620447) (lf 8523620447)) (node (lf 3178765) (lf 6789194535126662774806) (lf 3178765) (lf 3178765))) (node (node (lf 810742502000967812) (lf 6715317487938654404632) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 7527082324569524437036) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 1062950677531951160) (lf 7986864231) (lf 7986864231)) (node (lf 3162439) (lf 9076689887159191650340) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1098968476817162276) (lf 90117)) (node (lf 1368103) (lf 7895909108658213191704) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 8264961094718503436332) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 1153059505665212472) (lf 6912794663) (lf 6912794663))) (node (node (lf 13355901063) (lf 3473789) (lf 1098987168514834502) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 8265042148516679974936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 9371864823832450269238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449747505) (lf 666607517010395144) (lf 7449747505) (lf 7449747505))) (node (node (lf 9530605704) (lf 1144021518205829148) (lf 9530605704) (lf 9530605704)) (node (lf 31339772698647) (lf 7527172387765978988572) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101255893) (lf 792718755963994124) (lf 15101255893) (lf 15101255893)) (node (lf 1153056760913526968) (lf 6051207674188580175886) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 3825410071) (lf 1008900880973979692) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 1008918473160097822) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 747687708499165220) (lf 1843423) (lf 1843423)) (node (lf 3211535) (lf 9445525681745670045718) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335431) (lf 3359063) (lf 8707691961886615994416) (lf 1335431)) (node (lf 3154485291) (lf 95667712540696) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 6715425586424339398702) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 1130531063107223622) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 774708756306296856) (lf 9445795942803289505896) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 918820090991067164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040648847) (lf 9371900858127027437632) (lf 16040648847) (lf 16040648847)) (node (lf 7852679219) (lf 9445525674049088651272) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 105557613084702) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 13690830878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 1130537656284774412) (lf 778333) (lf 778333)) (node (lf 14093884494345342271550) (lf 675621313334919188) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 828746454143238280) (lf 918834390481076278) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 105564793733166) (lf 1564735) (lf 1564735)) (node (lf 843811) (lf 1130504672680280102) (lf 843811) (lf 843811)) (node (lf 3211553) (lf 8560181045397803286550) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 9445795912016963928112) (lf 4630683653)) (node (lf 90673421184014633310388236) (lf 8264916047727113371672) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490512069) (lf 8265042160611307880494) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 140754333728848) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049483) (lf 963853888912908312) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 6420241642551826022428) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 698134917183275016) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 8707754990291166740488) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822122132367603810436) (lf 139651063988254) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107974297) (lf 864786790262095902) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 738675560972320788) (lf 1826971) (lf 1826971)) (node (lf 8657838145) (lf 882786896194338836) (lf 8657838145) (lf 8657838145))) (node (node (lf 4228112399) (lf 1144019869408149568) (lf 4228112399) (lf 4228112399)) (node (lf 17114325167) (lf 117659958689846) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 1153059504457252902) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 747687703466000420) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3195253) (lf 891820483728162884) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 8264952076524132401176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 8265042163909842763828) (lf 1925323) (lf 1925323)) (node (lf 140203773485231) (lf 1108015261108060268) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961448981879698046982) (lf 819744752848519196) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740197) (lf 8264925057125391384604) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 1044920334828765192) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023669) (lf 7231799293808627335180) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 15033720928) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 900819985864507422) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1153059503249293332) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 6789140491931134230550) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 1144030862041055299) (lf 319523) (lf 319523)) (node (lf 1153027620231119024) (lf 123159530176596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 1107982275759226928) (lf 16443613413) (lf 16443613413)) (node (lf 3473723) (lf 8560118002699601379364) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3375437) (lf 8781695104366632828964) (lf 548871)) (node (lf 10847144907794593103878) (lf 774702701744472088) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 7896071249239915102252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 138001863278660) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205143286557491204) (lf 3383707) (lf 1062977062656868432) (lf 9740205143286557491204)) (node (lf 97318524477583) (lf 9371864807339775852568) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 9371954895824997842998) (lf 130306960629957) (lf 130306960629957)) (node (lf 8657936465) (lf 9445399573259522048008) (lf 8657936465) (lf 8657936465))) (node (node (lf 11812307080) (lf 94568939094046) (lf 11812307080) (lf 11812307080)) (node (lf 65424633159703) (lf 8265060165114212745244) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255881) (lf 891789696731144204) (lf 15101255881) (lf 15101255881)) (node (lf 8658002029) (lf 7231862345302922264590) (lf 8658002029) (lf 8658002029))) (node (node (lf 31337759285257) (lf 819750800632234030) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 1144030862041055262) (lf 4094074925) (lf 4094074925)) (node (lf 2089183) (lf 891802896575283236) (lf 2089183) (lf 2089183)) (node (lf 3195157) (lf 8560117995003019984918) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3359067) (lf 9445615768031868780592) (lf 1335443)) (node (lf 11611234443) (lf 109961363914776) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 7896017207143898185774) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 1130534361642156102) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 783709902542848024) (lf 9076897092324469669996) (lf 11476787339)) (node (lf 4362477615) (lf 1144000075715035164) (lf 4362477615) (lf 4362477615)) (node (lf 130856783528078) (lf 8265060189303468556360) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 109964249595934) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 17046683678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 792718756098211854) (lf 778315) (lf 778315)) (node (lf 9445881521099733975230) (lf 6493992585651732906004) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1286299) (lf 1144014371850010678) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 123156980039726) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 1130512369261789222) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 1071939182068891670) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 8560172056890246201400) (lf 11074084997)) (node (lf 97318390292645) (lf 7084333434206809341976) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512009) (lf 9371864819434403758126) (lf 13490512009) (lf 13490512009)) (node (lf 130307833233580) (lf 1130534363923857512) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13758472325) (lf 1143997876692082712) (lf 13758472325) (lf 13758472325)) (node (lf 16308920467) (lf 7527046286976412385308) (lf 16308920467) (lf 16308920467)) (node (lf 46734814781461) (lf 738675560167014408) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798700558169410289718) (lf 1062924286098538504) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230220957885309060) (lf 11678277678) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 963865983540641822) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 882790749048438804) (lf 2056395) (lf 2056395)) (node (lf 17248821441) (lf 9076680871163843870740) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509813789) (lf 918844288233209928) (lf 6509813789) (lf 6509813789)) (node (lf 4362543153) (lf 116561118134336) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 891809493645049904) (lf 7852597349) (lf 7852597349)) (node (lf 3408175) (lf 7231916400593078714404) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3211639) (lf 9445624786226239815748) (lf 4764852231)) (node (lf 1433647) (lf 7527091320773662916632) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 8265096207105371308084) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 1108016360619688046) (lf 16040911023) (lf 16040911023))) (node (node (lf 1215997190170861574) (lf 864776894858919964) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702591025317) (lf 7379508363183486566428) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672326) (lf 1071941932593037320) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023657) (lf 6493992581253686394892) (lf 2023657) (lf 2023657))) (node (node (lf 118209782161559) (lf 783720904101576748) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056381) (lf 900825483422728222) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 882790749182656534) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 8560027923010472411158) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 1144037459110920259) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 6715398563727063498796) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1130511270958104632) (lf 16443547813) (lf 16443547813)) (node (lf 3522881) (lf 8781532974780047196196) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 9076861023945032040484) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 864774695634059288) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 8265042159511796252716) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1130533261996294212) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188989885655097348) (lf 3506559) (lf 1071986461069115472) (lf 1188989885655097348)) (node (lf 131403384971431) (lf 9371909843336049639448) (lf 131403384971431) (lf 131403384971431)) (node (lf 990904631520952460) (lf 8265042170506912530496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8657903665) (lf 8559964864919107715080) (lf 8657903665) (lf 8657903665))) (node (node (lf 12013707411) (lf 107214061027358) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 9371909845535072895004) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843413) (lf 137998105182220) (lf 1843413) (lf 1843413)) (node (lf 1711438234393477180) (lf 8781388847497343172622) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 10268893333) (lf 864790088998453300) (lf 10268893333) (lf 10268893333)) (node (lf 499757) (lf 95669054717996) (lf 499757) (lf 499757)) (node (lf 12987084341976450695248) (lf 1044925283906158628) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293463) (lf 7305793441184017317910) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3490139) (lf 1071953475720052784) (lf 872488965)) (node (lf 8633859947400709554314) (lf 123155503644696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 7379517380278345973806) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 127553751547984) (lf 1941613) (lf 1941613))) (node (node (lf 42334217674763) (lf 819744752580083736) (lf 42334217674763) (lf 42334217674763)) (node (lf 12953460911) (lf 100066027552796) (lf 12953460911) (lf 12953460911)) (node (lf 5436448841) (lf 8265096220299510841420) (lf 5436448841) (lf 5436448841)) (node (lf 13724904574675183108148) (lf 882780299124572168) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657349) (lf 116561319460894) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 864785690750451742) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 137998239399950) (lf 1827037) (lf 1827037)) (node (lf 1056895) (lf 8560027921910960783380) (lf 1056895) (lf 1056895))) (node (node (lf 1946329101) (lf 918841539252813888) (lf 1946329101) (lf 1946329101)) (node (lf 4228243487) (lf 109963242962996) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1130531060959739942) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 9076843001849941131286) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 8560181064089500958776) (lf 13221601413)) (node (lf 130304007577765) (lf 8264925054926368129048) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 7527091336166825705524) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307430383788) (lf 1130538761970434152) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 95118293049477) (lf 10940022812) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 9371720694350722990108) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879316) (lf 1130500272620437512) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783975) (lf 8707908112678497615880) (lf 17114783975) (lf 17114783975))) (node (node (lf 47830836387863) (lf 13087801408) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526425) (lf 864790088797028382) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 137998642053140) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 1062930883168305172) (lf 3195139) (lf 3195139))) (node (node (lf 4362313753) (lf 954875276826345539) (lf 4362313753) (lf 4362313753)) (node (lf 96718788228421268288241712) (lf 112163608428616) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693605) (lf 1044931880975925296) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 8707655926492527198244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3342711) (lf 1107993268392165444) (lf 9597689991)) (node (lf 26941189316623) (lf 7527136356769936703512) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 7527136373262611120182) (lf 59928820162629) (lf 59928820162629)) (node (lf 8657952877) (lf 1130538762775740532) (lf 8657952877) (lf 8657952877))) (node (node (lf 1171591) (lf 918841536836894748) (lf 1171591) (lf 1171591)) (node (lf 9002857885867424759972) (lf 8264961085922410414108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 1153059502443986952) (lf 14430134471) (lf 14430134471)) (node (lf 2105589) (lf 738667310071709708) (lf 2105589) (lf 2105589))) (node (node (lf 7896026202252887867526) (lf 819749694678155308) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056383) (lf 1008911876090232862) (lf 2056383) (lf 2056383)) (node (lf 1008927826794610844) (lf 137998776270870) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260681) (lf 6494001593950499291158) (lf 3260681) (lf 3260681))) (node (node (lf 10773348927598900822020) (lf 6346382606463792283672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 7895990184446622285868) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 138001057972280) (lf 7986815079) (lf 7986815079)) (node (lf 3227973) (lf 8560181053094384680996) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 9445525690541763067942) (lf 1335429)) (node (lf 1035923583015338118) (lf 963853888912605208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504384708614) (lf 8265096202707324796972) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258185) (lf 1153059506470518852) (lf 7047258185) (lf 7047258185))) (node (node (lf 10268778629) (lf 83567380250648) (lf 1153052355081388112) (lf 10268778629)) (node (lf 8781505959783715651750) (lf 810733698323562524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472097415308) (lf 8265060184905422045248) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577380159482921353264) (lf 6493992579054663139336) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 7748434236364146507923) (lf 100066497314846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 12080021534) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843401) (lf 1130533258238197772) (lf 1843401) (lf 1843401)) (node (lf 14093889002893308969054) (lf 8707908115977032499214) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 101715094446217) (lf 963869282075697204) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 112161729380396) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 1130537657895387172) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8781532967083465801750) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 9445777897618454413360) (lf 1409392645)) (node (lf 59926672416805) (lf 7379472332187444281368) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 7527136368864564609070) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 130852286480464) (lf 7315742765) (lf 7315742765))) (node (node (lf 9887797121270128132100) (lf 918817891968114712) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 116558702215196) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 9371954907919625748556) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 9076680864566774104072) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136316053) (lf 123151745310750) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405154423445291032) (lf 1008900880973791262) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810587) (lf 1130533258372415502) (lf 1810587) (lf 1810587)) (node (lf 8658083905) (lf 8560117993903508357140) (lf 8658083905) (lf 8658083905))) (node (node (lf 990895282651873428) (lf 963877535526600768) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 123157382692916) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1130534359494672422) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 6494001601647080685604) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 1153022668267192376) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 7379508360984463310872) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 7822284277342989189172) (lf 7181279307) (lf 7181279307)) (node (lf 8523735143) (lf 1130534364192292972) (lf 8523735143) (lf 8523735143))) (node (node (lf 7527046286980775231620) (lf 783712101566103580) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 7379481341585722294300) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416773) (lf 891797947497889800) (lf 16443416773) (lf 16443416773)) (node (lf 16577650871) (lf 9076861008551869251592) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 13691543628) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 963869282075574302) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1130533258775068692) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 9076861015148939018260) (lf 3285391) (lf 3285391))) (node (node (lf 1297089471254331416) (lf 1008918473160097859) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 869299194305118384) (lf 139651399532616) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 1130533260654116912) (lf 15906709733) (lf 15906709733)) (node (lf 3309881) (lf 9445525689442251440164) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 9076861041537218084932) (lf 10134610055)) (node (lf 61026049810447) (lf 9371810764144247308312) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 7527172402059630149686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944145) (lf 6051198663690790535176) (lf 7449944145) (lf 7449944145))) (node (node (lf 11879440525) (lf 963877533110681628) (lf 11879440525) (lf 11879440525)) (node (lf 9002857885867424645268) (lf 7822284264148849655836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430036119) (lf 698140415009931276) (lf 14430036119) (lf 14430036119)) (node (lf 2105577) (lf 9445471633052583362572) (lf 2105577) (lf 2105577))) (node (node (lf 1677910037) (lf 918828892922937388) (lf 1677910037) (lf 1677910037)) (node (lf 1400987) (lf 1008916274136809502) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1130533258909286422) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 7305703369191469744150) (lf 3195149) (lf 3195149))) (node (node (lf 1026919682631049378) (lf 7084252369413516525592) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042086981) (lf 7822230229749414133804) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 1130533261190987832) (lf 7449927751) (lf 7449927751)) (node (lf 3211591) (lf 9445624768634053771300) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3375433) (lf 1107975676206120996) (lf 155653)) (node (lf 56628540203047) (lf 8264843990133075312664) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 7379562415175108132908) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 891820488761327684) (lf 16040927463) (lf 16040927463))) (node (node (lf 13356032135) (lf 3506557) (lf 1153030364848586822) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 9371846792941266337816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114897932) (lf 8265096208204882935862) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8657936489) (lf 8559955857719852957704) (lf 8657936489) (lf 8657936489))) (node (node (lf 96766553849992) (lf 1335326) (lf 96766553849992) (lf 96766553849992)) (node (lf 65424767508519) (lf 8265042150715703230492) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150857) (lf 1130500272888872972) (lf 14430150857) (lf 14430150857)) (node (lf 2089211) (lf 6125057700878335901710) (lf 2089211) (lf 2089211))) (node (node (lf 31337759301641) (lf 1144008874291871788) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575925) (lf 1144026463994478622) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 792723704772952100) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 7231952421693516349462) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3408215) (lf 9076626843361478115376) (lf 1597575)) (node (lf 3020251147) (lf 98966247473176) (lf 3020251147) (lf 3020251147)) (node (lf 15503777927) (lf 7084360467899201519662) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 1062958374113345606) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 878296495538143256) (lf 9445804950002544263272) (lf 2885804043)) (node (lf 1450033) (lf 954848888546902044) (lf 1450033) (lf 1450033)) (node (lf 130856783528134) (lf 8265105220901695832128) (lf 130856783528134) (lf 130856783528134)) (node (lf 7986896947) (lf 7231952413996934955016) (lf 7986896947) (lf 7986896947))) (node (node (lf 46732801155093) (lf 107215269134366) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 14227767326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1153059502712422412) (lf 761931) (lf 761931)) (node (lf 141304358887615) (lf 8559964871516177481748) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1269787) (lf 918834384642531382) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 109962840309806) (lf 4362592311) (lf 4362592311)) (node (lf 942115) (lf 882796796832153638) (lf 942115) (lf 942115)) (node (lf 3244321) (lf 9445624760937472376854) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 9445804919216218685488) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 9371720692151699734552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 7822338317239982850094) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307900154029) (lf 1062977065811017832) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093899) (lf 1008889885857701912) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 6641602571436743295004) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 698136016694919176) (lf 16309182611) (lf 16309182611)) (node (lf 13798732086116386390102) (lf 9002902895471056437256) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822230220957885309074) (lf 11543085091) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 900815587817930782) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 1130493676355878932) (lf 1728715) (lf 1728715)) (node (lf 17249067233) (lf 8560172037099036901396) (lf 17249067233) (lf 17249067233))) (node (node (lf 86441664369572064459407374) (lf 1144019866924638272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 828759098861748272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 8560036937906308562980) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 8560181070686570725444) (lf 4764803079)) (node (lf 8707709976289488486540) (lf 9371756720948718764056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 9371846808334429126708) (lf 1663115) (lf 1663115)) (node (lf 16040943791) (lf 1130538762238869612) (lf 16040943791) (lf 16040943791))) (node (node (lf 1215988393071165446) (lf 819740898585133084) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 103916265447589) (lf 9371729701549977747484) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 1130531058946473992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001705) (lf 7305586270103599759372) (lf 17249001705) (lf 17249001705))) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 918834384642424862) (lf 1548467) (lf 1548467)) (node (lf 761885) (lf 1130494776001740822) (lf 761885) (lf 761885)) (node (lf 3449251) (lf 7231862349700968775702) (lf 3449251) (lf 3449251))) (node (node (lf 1351843) (lf 1008923970718318659) (lf 1351843) (lf 1351843)) (node (lf 1153027620096901296) (lf 123159664394326) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676933) (lf 1153018272033013808) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 7305793448880598712356) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 9003056033251550101540) (lf 155659)) (node (lf 10847144912192639614982) (lf 783709901133430808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 8265006130714777223212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 1044942876092203076) (lf 16577847527) (lf 16577847527))) (node (node (lf 1188989884648439812) (lf 3408255) (lf 1071984262045827152) (lf 1188989884648439812)) (node (lf 131403519221927) (lf 8265096191712208519192) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 7527172407557188288576) (lf 121509793800333) (lf 121509793800333)) (node (lf 8657936433) (lf 7231799291609604079624) (lf 8657936433) (lf 8657936433))) (node (node (lf 1204243) (lf 94562496643102) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 9371864809538799108124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843415) (lf 891797947766325260) (lf 1843415) (lf 1843415)) (node (lf 1711438234930479196) (lf 7305649321597894688782) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 3825410057) (lf 954858789453594670) (lf 3825410057) (lf 3825410057)) (node (lf 4094074909) (lf 1008923970718318622) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130512369127571492) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 8707691947592964833302) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3391835) (lf 9445624775231123537968) (lf 1597587)) (node (lf 15772000427) (lf 112160387203096) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 8264952088618760306734) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1130537660177088582) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 878297595049787416) (lf 9445840980998586548332) (lf 7453250302387237781643)) (node (lf 4362477613) (lf 94568469331996) (lf 4362477613) (lf 4362477613)) (node (lf 130856783495310) (lf 8265096218100487585864) (lf 130856783495310) (lf 130856783495310)) (node (lf 9224480056519836713138) (lf 8781478916191355863048) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190675) (lf 112155286855710) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 783720896249823262) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 882790748645785614) (lf 778267) (lf 778267)) (node (lf 9445881521099197104318) (lf 7231862348601457147924) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269907) (lf 1144014369366499382) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 139649654702126) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 91269867634726) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 1153003976569520150) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 8707746009480191049784) (lf 13221568645)) (node (lf 130303739125925) (lf 7527055291976643887128) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 8265096203806836424750) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 1099005862830047336) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11611119757) (lf 89620666892316) (lf 11611119757) (lf 11611119757)) (node (lf 8929043885775664726162) (lf 7822194192156302082076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 747682759421771784) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086115580952630) (lf 1098953083654373384) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 1008901980485435422) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 891797948303196180) (lf 1663131) (lf 1663131)) (node (lf 141304291655872) (lf 891794095449096212) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 4362330137) (lf 963880277192015939) (lf 4362330137) (lf 4362330137)) (node (lf 70922862534705) (lf 117660629778496) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258181) (lf 1130512369932877872) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 7305703376888051138596) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 1044942872669454404) (lf 2617434119)) (node (lf 26941189349415) (lf 8264961083723387158552) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 9371900851529957670964) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718383) (lf 1130538762373087342) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222795) (lf 878307490923020316) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 7527082315773431414812) (lf 134702591025301) (lf 134702591025301)) (node (lf 12617996332616565440534) (lf 1130534357481406472) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577798329) (lf 6789140486433576091660) (lf 16577798329) (lf 16577798329))) (node (node (lf 819738705199775878) (lf 878297596391964716) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564851) (lf 918839882200645662) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1130511268676403222) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 8781388851895389683734) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1144037463741677664) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 891813891691561016) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 9002893903664964468772) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 6789194543922755797030) (lf 1106053)) (node (lf 127005875298439) (lf 900803493189894168) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736550504451858498) (lf 7822338316140471222316) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 1071964473856475204) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268778631) (lf 3539327) (lf 1099008059235991632) (lf 10268778631)) (node (lf 131403384971407) (lf 10469228572) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062962225558880396) (lf 9371846814931498893376) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7047094321) (lf 8707538817509052563464) (lf 7047094321) (lf 7047094321))) (node (node (lf 14161191059) (lf 98966985670686) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 9371954881531346681884) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239449) (lf 1044920335097200652) (lf 15101239449) (lf 15101239449)) (node (lf 1711431637323710524) (lf 9002749776382260445198) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 101715094462601) (lf 878307492533633076) (lf 101715094462601) (lf 101715094462601)) (node (lf 499741) (lf 98967589650476) (lf 499741) (lf 499741)) (node (lf 17248821471) (lf 1130531060825522212) (lf 17248821471) (lf 17248821471)) (node (lf 3326231) (lf 882787995705966614) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1153018270220681264) (lf 1409359877)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 7527091332868290822190) (lf 57729259986953) (lf 57729259986953)) (node (lf 893035) (lf 138004279394384) (lf 893035) (lf 893035))) (node (node (lf 42334217674757) (lf 819738699561877528) (lf 42334217674757) (lf 42334217674757)) (node (lf 12953460909) (lf 105563585773596) (lf 12953460909) (lf 12953460909)) (node (lf 6510223437) (lf 9371900864724097204300) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 8560172030501967134728) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339658901) (lf 117653516083230) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953542169) (lf 918828887084204062) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 1044920335231418382) (lf 1810643) (lf 1810643)) (node (lf 8658083937) (lf 9445471637450629873684) (lf 8658083937) (lf 8658083937))) (node (node (lf 85837127663780156267462668) (lf 954868679756505152) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 112162266251316) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1062940781927301158) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 9445777883324803252246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3359083) (lf 1044936275599687736) (lf 11074183301)) (node (lf 130304007577741) (lf 9371729699350954491928) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012041) (lf 8264961099116549947444) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 1153059508886437992) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412517) (lf 6641611578635998052380) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726246480931749908) (lf 1130504670667014152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783959) (lf 9076842994153359736840) (lf 17114783959) (lf 17114783959))) (node (node (lf 47832447000599) (lf 13423108168) (lf 47832447000599) (lf 47832447000599)) (node (lf 864792845495992472) (lf 900818886352863262) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321741) (lf 1044920335634071572) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 1098959680724140052) (lf 3219847) (lf 3219847))) (node (node (lf 6509797401) (lf 954875284275494988) (lf 6509797401) (lf 6509797401)) (node (lf 141300197744817) (lf 116561655005256) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 1130531061630828592) (lf 7852564549) (lf 7852564549)) (node (lf 3178809) (lf 8781442902787499622436) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 1153029265336959044) (lf 10134560903)) (node (lf 61026184060967) (lf 7822284261949826400280) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 7822284278442500816950) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976913) (lf 1153059509691744372) (lf 7449976913) (lf 7449976913))) (node (node (lf 1433743) (lf 954848888547205148) (lf 1433743) (lf 1433743)) (node (lf 9002857885867424759956) (lf 9371765730346996776988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134423) (lf 698136016963354636) (lf 14430134423) (lf 14430134423)) (node (lf 2007273) (lf 8560027917512914272268) (lf 2007273) (lf 2007273))) (node (node (lf 963870386017198214) (lf 864785690951942188) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1466539) (lf 1144019866924613662) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1044920335768289302) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 8560036930209727168534) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499013) (lf 6420169582758764707864) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1044936279022436408) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 8781541981979301953572) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1062940778772955174) (lf 1597573)) (node (lf 1035927981061849222) (lf 1008889885857398808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430052551) (lf 9371900847131911159852) (lf 14430052551) (lf 14430052551)) (node (lf 1621353597059760200) (lf 108862053679174) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13490004101) (lf 107212584501272) (lf 8781713156148537688168) (lf 13490004101)) (node (lf 8781442908838841073806) (lf 819740897712521244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040681671) (lf 9371864829330008408128) (lf 16040681671) (lf 16040681671)) (node (lf 13577380159482652917808) (lf 738665111048454152) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1220629) (lf 100060054863902) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 12214255646) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843353) (lf 1071941932861472780) (lf 1843353) (lf 1843353)) (node (lf 14093889002893308969022) (lf 9076861011850404134926) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 10268876937) (lf 1008905279020490804) (lf 10268876937) (lf 10268876937)) (node (lf 12685058221) (lf 123156845821996) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 1130538757407031332) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 9002893895968383074326) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 8781713125362212110384) (lf 2483134469)) (node (lf 59926672416781) (lf 7527046284777389129752) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 8265006131814288850990) (lf 57729796874249) (lf 57729796874249)) (node (lf 893005) (lf 138004682096720) (lf 893005) (lf 893005))) (node (node (lf 10537246859) (lf 918841536568459288) (lf 10537246859) (lf 10537246859)) (node (lf 3691405331) (lf 117658213859356) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 1103514964915290292) (lf 9445615746041636225032) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339626117) (lf 123158389325854) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937331224) (lf 1144008871808172062) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827027) (lf 1071941932995690510) (lf 1827027) (lf 1827027)) (node (lf 70927023611969) (lf 8707691946493453205524) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 990895282651873420) (lf 1008911880586788928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114341567) (lf 139650057355316) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 1130537658029604902) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 6789149506826970382372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3457393) (lf 9076861034940148318264) (lf 1105927)) (node (lf 130304812884109) (lf 7527082313574408159256) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679563) (lf 8265006135112823734324) (lf 1679563) (lf 1679563)) (node (lf 7449927727) (lf 1099008061853302892) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 878297595318222876) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 7527055294175667142684) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295802005) (lf 1130512367248523272) (lf 14295802005) (lf 14295802005)) (node (lf 9372058511608756486326) (lf 6051171644292049518604) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84022336846697872777953286) (lf 13691805772) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516139) (lf 1008905279020367902) (lf 516139) (lf 516139)) (node (lf 761941) (lf 1071941933398343700) (lf 761941) (lf 761941)) (node (lf 3293443) (lf 9445831925420820168724) (lf 3293443) (lf 3293443))) (node (node (lf 1297089473536049176) (lf 1144026463994478659) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 9445602264933595545776) (lf 116561923440716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443580645) (lf 1071953478740197424) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 7231952429390097743908) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 9445795923012080205892) (lf 11208351879)) (node (lf 34637770711055) (lf 7527172385566955733016) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 8265042165009354391606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944113) (lf 6789068426640514777096) (lf 7449944113) (lf 7449944113))) (node (node (lf 11879440521) (lf 1008892084880957468) (lf 11879440521) (lf 11879440521)) (node (lf 1499191) (lf 7896071240443822080028) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 1130485979237498892) (lf 16577650839) (lf 16577650839)) (node (lf 17248886969) (lf 1062926485121794060) (lf 17248886969) (lf 17248886969))) (node (node (lf 13745439023113) (lf 918828887084392492) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 1144024264971190302) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1071941933532561430) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 792716003158392854) (lf 3244301) (lf 3244301))) (node (node (lf 1026915284114751620) (lf 7379400274593406222360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926090784102505085681668) (lf 8264952087519248678956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 1071957876786708536) (lf 7449927719) (lf 7449927719)) (node (lf 3227975) (lf 1044925280483409956) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3408201) (lf 1153011673150914596) (lf 548869)) (node (lf 10846928735012479320070) (lf 9371648634557661675544) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 7527136367765052981292) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1130512371275055172) (lf 16577798375) (lf 16577798375))) (node (node (lf 1122313) (lf 3539325) (lf 8707908146763358076998) (lf 1122313)) (node (lf 97318524510375) (lf 7822338305145354944536) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886871749) (lf 9371900852629469298742) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315726417) (lf 8707529810309797806088) (lf 7315726417) (lf 7315726417))) (node (node (lf 11812323468) (lf 548894) (lf 11812323468) (lf 11812323468)) (node (lf 65424767508503) (lf 9371846795140289593372) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761493) (lf 1130504670935449612) (lf 1761493) (lf 1761493)) (node (lf 2056435) (lf 6493992582353198022670) (lf 2056435) (lf 2056435))) (node (node (lf 1677893641) (lf 1144008871808360492) (lf 1677893641) (lf 1677893641)) (node (lf 4362575917) (lf 963886874261880862) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 1130504672546062372) (lf 1827031) (lf 1827031)) (node (lf 3260687) (lf 7305739397988488773654) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3424599) (lf 9445561724836340236336) (lf 1204363)) (node (lf 7181033515) (lf 100065759117336) (lf 7181033515) (lf 7181033515)) (node (lf 8486466154191170060422) (lf 7379508373079091216430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355938164705535279146) (lf 1130533262130511942) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9597722763) (lf 783709901133471768) (lf 9076870070726705397868) (lf 9597722763)) (node (lf 35737416622125) (lf 963856087935860764) (lf 35737416622125) (lf 35737416622125)) (node (lf 122059348295822) (lf 9371909865326282195008) (lf 122059348295822) (lf 122059348295822)) (node (lf 16577896691) (lf 828737103596027912) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 109955994902558) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 14362001438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 738675560569667598) (lf 761883) (lf 761883)) (node (lf 9445881521099734106334) (lf 8707538824106122330132) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 237595) (lf 954863187500105782) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 112161863598126) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1130511269750145062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277089) (lf 1044917583902015510) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 7305793459875714990136) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 6641611576436974796824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 110514274869385) (lf 7896125293534955274286) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 1130533264412213352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10537246853) (lf 1143997876691820568) (lf 10537246853) (lf 10537246853)) (node (lf 12282388627) (lf 7084324429206577840156) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 1130484879457419272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086116386390070) (lf 9445624753240890982408) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7822230218758660702340) (lf 11544059948) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719513) (lf 918829986595848222) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 792718756500865044) (lf 2056403) (lf 2056403)) (node (lf 17249067201) (lf 8707745989688981749780) (lf 17249067201) (lf 17249067201))) (node (node (lf 2080612377) (lf 1144021520621748288) (lf 2080612377) (lf 2080612377)) (node (lf 4362592313) (lf 109964048269376) (lf 4362592313) (lf 4362592313)) (node (lf 1876069) (lf 882802294390292528) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 9445480653445977653284) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1543626759) (lf 3309941) (lf 8707755023276515573828) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 7084369463003828371480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 1153059509154873452) (lf 17114718439) (lf 17114718439))) (node (node (lf 1215997189164187654) (lf 878301993364799516) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 103916265447573) (lf 6715425576528734748700) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1062934733338279944) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 675616915288408076) (lf 2105591) (lf 2105591))) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548459) (lf 1008906378532012062) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 792718756635082774) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 7305649325995941199894) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 1144031961552699459) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 139653010145376) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1153059505128341552) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 882795692287361060) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3440973) (lf 9076843009546522525732) (lf 286739)) (node (lf 88859811120685952352403462) (lf 810731499300306968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 9371810775139363586092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 1130531062973005892) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740205143286557491204) (lf 3441023) (lf 1108013059601662032) (lf 9740205143286557491204)) (node (lf 131404458762415) (lf 9371900836136794882072) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 7822320312737077985344) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315529777) (lf 7305586267904576503816) (lf 7315529777) (lf 7315529777))) (node (node (lf 1543675923) (lf 107213926793246) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 8265096193911231774748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761481) (lf 1130512367516958732) (lf 1761481) (lf 1761481)) (node (lf 1711438234930479164) (lf 738668409583337486) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 84122774184073) (lf 963865988708352046) (lf 84122774184073) (lf 84122774184073)) (node (lf 499765) (lf 1144031961552699422) (lf 499765) (lf 499765)) (node (lf 6510338129) (lf 90170356006948) (lf 6510338129) (lf 6510338129)) (node (lf 3211543) (lf 8781478923887937257494) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 1044931877553176624) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 116558433779736) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 9371756733043346669614) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1130538759688732742) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 810737553325326360) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 95667980976156) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978770662473870) (lf 9371900862525073948744) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007157) (lf 9445561702846107680776) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235091) (lf 112163272884254) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 810742494416699422) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 1130512367651176462) (lf 680011) (lf 680011)) (node (lf 9408965512754617893054) (lf 7305649324896429572116) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269899) (lf 900827140743299136) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 100067638165556) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 137999850012710) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 8707908120375079010326) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3260777) (lf 9076680890955053170744) (lf 10000375941)) (node (lf 103915728511141) (lf 7822203197156533583896) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 8265105211006091182126) (lf 15638012101) (lf 15638012101)) (node (lf 130307833036972) (lf 1130537662458789992) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 13758603405) (lf 85766403506204) (lf 13758603405) (lf 13758603405)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 1130494775062216712) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783987) (lf 1107960283043332104) (lf 17114783987) (lf 17114783987))) (node (node (lf 47830433718291) (lf 12215148598) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953526453) (lf 1144009971319816222) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 1130512368053829652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 8560181044298291658772) (lf 3162371) (lf 3162371))) (node (node (lf 6509813785) (lf 1008916274136809539) (lf 6509813785) (lf 6509813785)) (node (lf 8657575993) (lf 123158187999296) (lf 8657575993) (lf 8657575993)) (node (lf 7047258149) (lf 96767425773616) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 792723699739787300) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3277175) (lf 1062957271447371844) (lf 4764917767)) (node (lf 26941189349391) (lf 9371765728147973521432) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 8265105214304626065460) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 1153052356893474926) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171595) (lf 900805692213452828) (lf 1171595) (lf 1171595)) (node (lf 134702322458773) (lf 8264952078723155656732) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 1130538755527983112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023609) (lf 7231862344203410636812) (lf 2023609) (lf 2023609))) (node (node (lf 963853893275631750) (lf 810742501865848876) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564843) (lf 954868679756480542) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 891797948437413910) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 9002749780780306956310) (lf 3211529) (lf 3211529))) (node (node (lf 10773132750418740527108) (lf 702645106767003672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1130512370469748792) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 9076680879959936892964) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 8707655927592038826022) (lf 1138821)) (node (lf 819750800901554310) (lf 918817891967811608) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736542807803314182) (lf 8265060173910305767468) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 1130534361507938372) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004103) (lf 702645109250031640) (lf 1108015258624950352) (lf 13490004103)) (node (lf 131403384938639) (lf 774704900767727644) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 7822338327135587500096) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8657707057) (lf 8781325793804024987656) (lf 8657707057) (lf 8657707057))) (node (node (lf 12013723795) (lf 98960543219742) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 11543085086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745097) (lf 1130531059214909452) (lf 1745097) (lf 1745097)) (node (lf 2089087) (lf 891790796914212878) (lf 2089087) (lf 2089087))) (node (node (lf 10268893321) (lf 918833285130903604) (lf 10268893321) (lf 10268893321)) (node (lf 12953559221) (lf 105564659515436) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 1062939682415673380) (lf 17248821469) (lf 17248821469)) (node (lf 3490077) (lf 8560172038198548529174) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 8707908134668730171440) (lf 2483101701)) (node (lf 24741897609229) (lf 6420241640352802766872) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 8264961095818015064110) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 129752774836304) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 864774695835664408) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995961004) (lf 109961632350236) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223433) (lf 8265105227498765598796) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 8707745983091911983112) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525703317) (lf 117660831105054) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405158271937331252) (lf 954857684640038942) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810635) (lf 1130531059349127182) (lf 1810635) (lf 1810635)) (node (lf 8658083905) (lf 7231952420594004721684) (lf 8658083905) (lf 8658083905))) (node (node (lf 846763051944411276) (lf 954870336271843392) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341855) (lf 116560312827956) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1130533259983028262) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 9076861016248450646038) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 1062950674377605176) (lf 13221666949)) (node (lf 103915460010125) (lf 6715425574329711493144) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 9371765743541136310324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735147) (lf 1071986461069115419) (lf 8523735147) (lf 8523735147))) (node (node (lf 112711552835717) (lf 774708756574732316) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 6715398554930970476572) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916741) (lf 882790748243132424) (lf 14295916741) (lf 14295916741)) (node (lf 17114783927) (lf 8781713103371979554824) (lf 17114783927) (lf 17114783927))) (node (node (lf 30238650327059) (lf 13423370312) (lf 30238650327059) (lf 30238650327059)) (node (lf 499755) (lf 918833285130780702) (lf 499755) (lf 499755)) (node (lf 794717) (lf 1130531059751780372) (lf 794717) (lf 794717)) (node (lf 3227907) (lf 8707908119275567382548) (lf 3227907) (lf 3227907))) (node (node (lf 6510092317) (lf 963882476215304259) (lf 6510092317) (lf 6510092317)) (node (lf 141300197728433) (lf 117661166649416) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564517) (lf 1062946276330831899) (lf 7852564517) (lf 7852564517)) (node (lf 3211577) (lf 9002803831672416895012) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 8707908145663846449220) (lf 11208302727)) (node (lf 61026184060943) (lf 7896071238244798824472) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 8265006136212335362102) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976881) (lf 1153059509825962102) (lf 7449976881) (lf 7449976881))) (node (node (lf 11745222795) (lf 954870333855924252) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 7379562406379015110684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038151) (lf 698139315498287116) (lf 14967038151) (lf 14967038151)) (node (lf 16443580601) (lf 8707601870102859120652) (lf 16443580601) (lf 16443580601))) (node (node (lf 963870385950048390) (lf 878307491996762156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 918844280247222302) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1130531059885998102) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 9445480645749396258838) (lf 3326217) (lf 3326217))) (node (node (lf 125906229502117) (lf 6641530511643681980440) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1130531062167699512) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 9002902910864219226148) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 8707908129171172032550) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1143997876691779608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 8265105209906579554348) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 138001997496390) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490135177) (lf 10939990040) (lf 9003074085033454960744) (lf 13490135177)) (node (lf 8781505959783715651726) (lf 864776894657314844) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13624729743) (lf 7896161332227578953792) (lf 13624729743) (lf 13624729743)) (node (lf 13577380158383141290032) (lf 8707601867903835865096) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 46732801122323) (lf 105557411520542) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 12885426206) (lf 135801968320663) (lf 135801968320663)) (node (lf 1646745) (lf 1130534357749841932) (lf 1646745) (lf 1646745)) (node (lf 14093889002893308837950) (lf 9445795893325266255886) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 12416393365) (lf 1144013272338382900) (lf 12416393365) (lf 12416393365)) (node (lf 12685058205) (lf 98967723868206) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 1153059504323035172) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 9445615753738217619478) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 9003074054247129382960) (lf 4630618117)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101424440460528091144) (lf 7527172397661583638574) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 892973) (lf 138005084799056) (lf 892973) (lf 892973))) (node (node (lf 11610988683) (lf 954846689523949592) (lf 11610988683) (lf 11610988683)) (node (lf 7717969971) (lf 123155772080156) (lf 7717969971) (lf 7717969971)) (node (lf 16309199059) (lf 9371954912317672259668) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 891787498379329544) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 139648916504606) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937314840) (lf 810743593928343582) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827019) (lf 1130534357884059662) (lf 1827019) (lf 1827019)) (node (lf 1056865) (lf 9445561709443177447444) (lf 1056865) (lf 1056865))) (node (node (lf 8117414155484147122316) (lf 1008911876090257472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 109963377180726) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1107976778201088038) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 7231871364596804927524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 9445795916415010439224) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 7822230218754297856024) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 7527172400960118521908) (lf 15772262603) (lf 15772262603)) (node (lf 8523735087) (lf 1130537662727225452) (lf 8523735087) (lf 8523735087))) (node (node (lf 25840603750411) (lf 810737553593761820) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 7822203199355556839452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 85221278613512) (lf 16443416725) (lf 16443416725)) (node (lf 17249001717) (lf 6051198665889813790732) (lf 17249001717) (lf 17249001717))) (node (node (lf 84023517546404981246148614) (lf 14228414548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 1144013269854748702) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1130534358286712852) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 6125057705276382412822) (lf 3318163) (lf 3318163))) (node (node (lf 1297089473536032792) (lf 963886874261880899) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1153027620231151800) (lf 123158993305676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 1130534360165761072) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 7305739405685070168100) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 1044943972181082182) (lf 13355835527)) (node (lf 61026049777679) (lf 7822320290746845429784) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 9371846809433940754486) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8657952849) (lf 7231790284410349322248) (lf 8657952849) (lf 8657952849))) (node (node (lf 11879424137) (lf 1008913529384468508) (lf 11879424137) (lf 11879424137)) (node (lf 31339772796967) (lf 8265006121918684200988) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 738675560435449868) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105529) (lf 9076861010750892507148) (lf 2105529) (lf 2105529))) (node (node (lf 31337759301653) (lf 918841537910636588) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056347) (lf 954875276826345502) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 1130538756467507222) (lf 6376054815) (lf 6376054815)) (node (lf 3260685) (lf 8707655918795945803798) (lf 3260685) (lf 3260685))) (node (node (lf 1026919682161262724) (lf 7526974227183351070744) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 7084369473998944649260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 1130537659237564472) (lf 7986798663) (lf 7986798663)) (node (lf 3260743) (lf 1062939679261327396) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p31611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c3a916c6a10dea400a910c057244148ae80292298bfe45c2913c1e30c060832896c60b2259488e0188039006a488a912c091011a05f4018803924473cc47f384dd07de177c910c44f081d460e0f181850606460c048521f84e6082a90ec77724371f9c4019190a4330a344275217851a086a90ac6a10d95484e18182db22964742908c015004a17a4907c4db081d0bb626f82ed028d47360f18183060605748e6820ca41b20d43de520b8ea21fba904c5c90c39481e30e91591095481613a820aa2c30fc422391608d4f1a9c2f485c4a4070034072520187ce01bc21684e923db47ac8f6815ea3ff01dc0bc80a0a3fb060c7f051fb8bd2136c8b150c787de431a8fcc06102be001404751f78be61a8436584e709d23fc41f880850c2e109c214844323e2112c7f388511d3a20d403080390eea060404751f5861647428f9cd911b1e47d4204845d0a9e122c8f951f58bca47ce3448ffea3e310a4221861d0b9a3f9a8f7c03700663bca8f6d1cb0ffd47ae2ff84e9083147a68e0806510a2023c8f3c8350ee947960cb91e380ea0282194c61300f2109a193c32706da0ca28f0c0670146004a8a6c1e1229947460f191d0a3bf078c139820b01c647763dc91db90da1e128ecc5c10b6a475e27d8426a3ab006400a816ca3a700540b751d18bee01b410651cf82be47363dd91cb90ae1e4217dc6d50dae05c217bc2fb06ca0bda87ac08521e947262c185988d8b169c362884310f221aa881c3c3220505d63a1873717cd05c60ba802102e144ae36b912aa38f079402881f88ca71174253464f8ca616ac32751c5848a470e44187c590be1f128e0c5f50c3946fe1118284a37b13642a751bb877e0c828dcc11102dd46c62d485ab0cdd430686082848f8746c43e151b78bca43a28dac61d0ea2212a0f8c1e1007a08fc0f851b38222051a819c5870a9d40be81890330ce240ba8afc36122be21ea8d8c87f111946be0f3821f8c2a087a242c3bb090946b62998537094946ae1f785670ad2104244ac8950fcb0d843f687e4a3530c3c8d3c88f0fa721d43e951a5a2f2212a0dec1ab03791c9639291a3877619ba8d0c48f0c91467e25f86aca33b21e4431519b83d208ac017517180ca45c28ccc3050419465e1dd83daa32b019401b91708ea31d443fc918ea327008c2e251918c06463e1f48416851f0a3c392866ea31b150c253518b8f5e215c432518985820e028c3c1e70c2217128c2c1e303020c2c0449183841a4606861876c89eb046427a84c6a2ff160c253517d8c2201dc10d517b814201cc08351798ea21fe420b5177811a1eae3d5917590f21dba8b9d0c3109520568ac8814a2e30fa420b808d22df1fe443b876ca2db10f42188cdca2d737fc16b8d60a2d301cc2535167899e4596440881d90ea20728b1c3ef08a24586026840e8d53171438386a90a9d457e44587dca2bb0e9c1e9515b8aae1c321ffc3e707fd456643b87f8a2af14ec2a68492a2ab0c145df4af783c207c24fecaf7154207344fe515380fa454604284a6a29f0f9c2e6843707fd453616b85cf008207ca8a5c33b0f6a21dc3ea51498222050a201c56d0806124a8a3c3930c861c4a242c229055e0a7a23fc47f0a4a12128a2c5530b25450e2b0863d21790f961de872c82971d043998ca8828b051400c814a87c70f941b183e2a283015c205513f80261d563aa8752a27b42dc41b513b855e439289cc3c30e5d44de2ef8408a26b178431051338b9e07c2898c1e7043544b60f3912ca25f079c30b821aa25b0c5c10e512b87821ca2894c4f9084d4446305821c909f079c305821a8eb71f543ec87510eb621a4427859d8d96167430e400b8016000488851278ada125a892c2c10645448e02b8146a24344543eb511f90ee212a88ec11102e51cbe382872ea237215c3ec421783ce085a69fc3ef03ca016401748678ada153a3c5c8790f151d7e3af88669a7b34fc69e854ea23317b402c840ca22f20d43fa511590f21eaa3d9c11307011d8e3b187b2815b06bc056511385120a1c1c051118b9a18748758400a21f15a4886c45d0925442e30a821ca21304440b65107874206ee2b781baa20b15c40de50f3835643ca881c7050b1619b4396510183ce185c10f50ff87360f8287ec7f30efb21b43be50fb86a628d2878c1ab21e143e62b48492a1ef21e43f850f58c2e0872411c88b104520a643f87c2904f20fc41447658eca209a879c57121e30e6c0de50ef8fea20d43d847978ae21e5a394c7050e5143b600580010b9a0ffc30e90eb8fe221e442650e98c52192a42cc8590d3522263e7887511012176114829a90b3222444588588ecf1d9c42e50d587224352873d0b710f543961cc83daa1c70d3485950e183d207ac1c050df8452099286ed0cf07a5436e1f983f50a9d436625d84eea17742ec34f50d78c7e091286ac5650c7e1c4a869c2c121a308a41ce8380a19f21f43f450cd898e153a865c39f026a42c2864c1bd03720e7c0a350c78bd2103a862c7a9218721dc3da47eb912a0f4c3b5c76b0fd521063a888410b4d430639088910f9b217c3e647c991161f2285fc111005d42f634d87132177216c43ec87f10f91e6e445879aa173224c3cfc83f0f3d42de4458888a16b0d9419150b3872e0f6a3cbc1ab01b20e840de47698ed21e5a0ddc1ab026e06ea858c1ab037542be318837b0a9d) (ReplayFast.packedGroup 6 0x123437d86f50a22141c7b49003001e3a74950928d1fce3cc417b82db02fe133452f400f9ffa1b1c0429129200a12347b4830720061a848038609013210a41f8842709e6161c27381e724aa018420f90010bf21b2c00788731fce1f9c910879509b1003e8009003200a1a847fe83e70baa188c00785db1ffd107e7fe86c7010a122492a92191f9e0f3420f4623a00617541f390050d42401c7fe86c70c120fc46c890010e4e17e438c8a6f118e1b1431185c505921ab2007c5f90c4a1b2c435887310f21f9c42187950b4e003c0af441f8112107c19e46c79ffa48bc36388651d3a01dc7e180751ed20c0c7f8860300ba0fa47fe86eb0dea401480184e90d421b2c949886e90cb1b1c02e8015004a3fc404c84291ffa10bc7f387010dd61bd42ef9221081e3f8480290031e620bdc28c850703160b6c4308a611f8613a40408f6890c3062c16d92988d8f3ff438086c6908b11742a746c79fc23fc404c84291ffa1bac37a9005200617fc35092971d3a4a747e7928d1e620b6c9508fe7253e218443b88690d8e182c3028fc320020c1492b46c78dea400c16d8ff10dd640142ff83e925463f0c038830503c61bac80286f520061a842ea929f10ca218442b8877108a1eec43485a7041e495c363862304d6400438b866ea547494c256d219095312a429f84aca53b3ff437a90030df6401c3759005079a4a8c7e1860b25394a8e1e686a10bfe01c418280910f7e1ed43f3887710e61f543658337067a139c27482db02f23da48dc8f30a53b3ff437590050dea400c35080990852079c10e928d05fa3cc416d929d253e3f9c950c04d0bbe458c28c80a0a53f175426686b2a53b3ff437a9003013210a49468f3105b61bac80286a10bfe2184431887710f221a43eb86cb0672139c27481791ed24a6e050801902dd4a5e80190051fc202647fe8065085e3f9c2ef92211e62062c16d92991f86182c94b5299860a452c0485297813210a43108ffca52b215c3b98088a527215c3ff841aa523039c3c0c8770f01473e032817d021e0c2c27491cf244d4a3e3da88770faa48ca946c19d24ed48862ef9220a49701c4925528b8b0a16628efc1c101d500368ef800d02b94a262c590daa50b03d410d522189ba48823eec88b0fba0d8220fc41f0fb11d7e3c8841f90ae1dca04ccffd0ebe026438080851f86078c03c8e9d01063da402e8fe1030a0c0c942808300f202147e18e9d1fc201747b491830c02401437090030dca401c18185fd2002182413592890dae107c5df52898cde18a43858ffea50b00048c0820690e30c2c4385223a48a458c7f340999ffa1d7c3808098a43f078c90f4c61a4ce491a04ccff1244601d403b80991f863f847b4830308aa29a63758a68813301d47b4809918c1488e7f88e9d1fc2017494280811f86488c943c18d24394a167f083e900ba3da437586f5200a400c2ff84e9060e47ac3508870a507166c8c751ed89d20c1c8f65203a4060572940cf311fc2400c17b82db24eb13345db52258606489a90dc0712436489a3afd2251d3a3ff43af8701091a49d293fc1e721e949d67f08609089a3da493e80a100923cc40bf9274a4fb0fc42888426a4f7180404886a10d9648f43df5271831e0282534c327030629a23afd2251d3a3ff4380875ea223079c888475f88aa3fc493881971fc20fa437586f5200a400c350875f0141486e90d87be8ebf00c402680491fce3cc42ea82db099a10043af86b2a4e3115493852798732097a938cf691fc249c40bc817f1e6249de02480a0a4e349c4050804924eb1bd4939cf311fc2400c17b82db14b549c67b48ff118c33f8437586f50a220674802900305ee3cc427482db18c149be0bd8f30a4db0fbc207526b83123cc2925d22701220bf49259004a4d3463c933c0e724cb476c3fe52618ade06e2915cbbf24c22f1a3f8c7f110f201c4915526386ce0a62930c3b906420d941ed525f83822c823c6c8770f194976181820ca4b7123c208524d87de014c9264871900221c4365524589ba137c9228fe6a43b4874047525988ba12aa92bc6fb0dd61bd4803900520061c6435086c68123078c0484489891247ba916c305060648b48025255830a12347b444d99e62043c0af448d8c120fc492a44898c120fc46c88d8f006200e401a8fe71e62177c222840d081e1234244842709b240ca92ac44923ad494e145884ea4a316dc2dc802ea41b0fa418591eb244e4834400524f87e2176c0298445249b123c206524b89fa05ca894c3f10c0e11248945249a002491e2fd918ea48b1754801516fa2de0002921c6cf0b8949062c5872ea47f1114310523d8fce21ca91dc8791086169a438c83510e11fd60f3821c8ebf1d7c3fa52398d92022a91bc1871e6148ae3fd9190a44b3ff4912922aa3330f3c803409383c6018c048c601233100060488001012548d618c821ca23b0f9c01c84008323064488e522b9ffa3fc491186eb245548ce1e5833ca4430fbc91052318c0645c2916c4ff1ed145d611883808d9b128c08446c9a2ea1fc22cfc6cd0b3e1b22912c60907e2112421384fb09f23da48028061244a1ddc3ba876d0fce20d443b88730f7a1e349168fc303c61804185820ca45b079c91682fd21e948b6916922f8e023f82916c60907e2112421384fb1ed2018427c900509ce06140b0922d0d9617e480084a30382)) (q (ReplayFast.packedGroup 6 0x4a543c844e1800a003c74e8191086a3fc437790050b3a0214270459d801e3a740c884351fe20014214843b1fce1bbc80283ef084e185c270cfc30bf247d2002ce9d001e064421d8fe707de10d47f8842909c2137402b840f0b5200147b484fb24ed001674e800f032210ec7f383ef09c213742148057081e17a48019141086a3fc47f08d911b1e061400284e709ee13e427990050be60c1c35086cb10d221cc43b87e70faa1e5422e833b02be153c167810d0ae20522002ce9d1fc20614007819108763f9c1f784e109ba10a402b840f0b5210d47f8842700fe02147878fc30bee47bc3da88770eda07040448005239913860c884291d3a003c21d8fe7086a3fc47f083ef1e62062c27084fb0106109c8ec85a90c26185c8028fc325322184167900309b61af2270cfe11d3a3cc40c58191001e10d47f88f69021e138427384f9200a17cc183815f0f2a1e4c3f3883510e61f6c2cf86cb067a1a84801873b245d13860c88429001e3a7421a8ff11fc23cc40c5843b1fce3da489c83ef084e184c30b9005064e0c1c0d18a26863720e418cc87f1035087e27091bc83233a7400791990322139c27c84fb200a3da48c2821f0fce1ddc3ca818123f1087e2f9859c8323466474e821f1ffa087c8cc8e9d001e44047b48319063640142f9819114dd17c60f1827f04150646041800f03220bf418b8fc303c648cc106431b863246648808f690106087c74e831b246e17c218cd19922023da4041821f03320fc400787770eea0c643f388351f86214c3de81e30bee083417e8173003218748f885c70b961734801920f1fcd496e2f18648a48b0f9c20052338f7e1f9c429861d0b961be480151019d3a44040c085f0a203087c0078775106a1ef418c8fc323ea210e377900486331ddc3f38853043e46641f8800f03ce021430b842721ea0c64421421f9fc2087c74e818d0be3000474e421fa3320fc43118fcf1d3a003c3bb85f10fce0174031806100be214c7e18f691e1e185c1458427043e210a2f8d19907e2188c7e7800f0eee1dd43f3883510a61ef488080830be240142f9809123e23f0c30b84268be3003c309848923e217c42fb900124b63f0a904c1e3041944063ba88350f7a1ddc3f3885323320fc40078f6923de3f0c04286172202109c421c843200947be0f185f724b944068cc86130eee1f9c42983f10c463f3c0078085084e47c42f89001051a440436b86e70cde401c31486851ffd46667f892451d3a01949048801106a21448cc91ef0119482674e80652465466600791992382400c2e68fe709b6014c9045245a48a3fc28d2d1a52381496e146821ea46f064491b5257851a12a210fc08103ce0c7c10f5249851a4922904c3ef001e17d48e092090b8e496c7ff52459d3a01943bb87e7100648ce00792058bea463a2cec85310e616728f9d2910ed91f663ec92328c47003c31186ff0d26401a8c2c2fd061649fc7e1484983c64812311c62307e23a740078fe11092143c27b84fb09e614442838f69030a28ac21d91f31fcd21267f08e9d031a188c74e91851e624914214851708863f9c94086e3200a21240005245a48a0fc492b92778106109a922d245001d495e01a8fe107e2003c7b4806124ae10ec7f3913924a9495e1f8800f011e1dd441a87bd0cfa495c800860f084d46163118e9d230a49dc93d805d00c246e47b4527b88863f9c01c800f0852023c42490050d261b9c803527787e2003c6c88d8f145610ec7f384dd00ae450420785210b5a16a4866c569084e008422e85832199461631183f11d3a0a9428c851f03263da40309185021200c401c807f1fce109c2d4840ea30b0fc40448775106a1ef492b84270bde184c30b9005230a3f0a92bc00f010a01fc7e188c71e1d495621392458c1e48b633e9000a273003c04292111f86484c8014ffd80c63ff40f38fc290931ddc3f3885310913ff603180611f863da418b90f4918f17dc90f46239d3a003c7f8843500ca188c37c90032332214441a877514de01941f486ef200a003c21a86f92006466442588770ff247ac7b485f50832139c42888350eea44e43da8111245a231c7f38057028e0d147fe81731f8601ec90f8f0e8c473a747f0818d0c4548d6801922f8de6401a916c065001e10d426e92451fce231c8e046239d3a188c7f851998b9647028b7c615246944e60bc800f086a00027fec00f0be60fa421a8065083247ac2738f69010205cc0888a6f9e6200d40c3808e8c47019400784350bea0fa43118416918f00e4435c85110cb20d43ba808c90c743ac8e04849801e210e2f991f08d8f18a432446258cda44e2311c00f086a45ba007cffd0e02003a27fc19b24ed13663df85a70fce2122246c08309191286250854e89130fc404184ff084d02663859006801f3f840078fc30d8e3ff4304809908520fc42448079084e48b42739129200a180437a90030d421b2c435887910c64a849468fe71e620b6c94f4489801e3f0c7f086c71ffa3a7424480831ed20c0c0c284d9200a018c04887b510ee1f5419e86fb233113663758ffc89133a740078fc31fc23ff4363860907e20264214842709ce48b4244900309b244a480244899fc2003c7e186c71ffa3a74244925500c61b8480280910bf31ed443b876d01111366031927a883f0bf493f400f8d8e3ff4304809908520fc404284271fc2) (ReplayFast.packedGroup 6 0x79c942433d8132107c00642ed800a003403b81e71ed2003c88090050be60684176809907e2185c87a844b04360bf427f80a1084e09ac07a8f310062013402384e71e1e043c7f38ef301460f9c07387830f1221e43f3875310e616948f042ed800a003403b81e71ed201bc0338ff11e1e185c942400d9ed23f0c19e800500da026403c844b001a001427f926e801b001403680990802401418581a1001e17dc0068f0f01fa3f3c8e887bf0f761f9c42b88730f221b2c0af810d021e3cc402482ed242a400a365c00f000a112c03c83f109ce4952006c00500da026420090050616003c2fb81e30d963f3c8e887bb10ae1e440e0800c8d9700140d08099089601e427f80a101fe3cc4018804d1de6043c7f381c107ce05748f087550f1d0cf67b48fc31fc20c0c00791d10f6a21dc3ea806d01320014200832723fa0cf4365819d1e620f3c90992348d973f0c7f08303144d16962d286ca8b3f028c073440f9ed2167c207475b81ea041a2cfc005013210048029139001e167c2f98a6f23e9103e00780050132100480285f3089644e47b4807907e23f846c883071f86079c30b842709ce13dc2078fcf251a43d410d8f31051a0a24145817f021e12ac1928f0f02be1194163878f0f2a00bc43c87e700620134023875310e63f9c77986cb07ce16948f0440f800a112c03c83f10c2e109c2738401200a0c1c00785f3227218743ad884b10ee21a48fb9003000a112c2009005060e1bcc80383cd067a05fc798804923fd100622583f109f20ca2173c5330a6e129a106c5f5041a447c8e04099813205e47f88005001e363c2078401085210b47f383ef009a21c47e7910b014203fc7b4802102f63cc426e91230816050c173910490e3103c37f90070d26003a3bac5e5249910062079139001e3fc42fa83e9000a3ff479887751ed2442c7f380430df210048014775881e1dd44388ff0a1a70efc869440f81323fc40078fe122e610a42168fe724d6001402683ef1fc205e426e840f081616c42f29179237945ce3ba8fe101323fc48b9926a8eeb02640bc800f1fe200147e180770eea46628d2c04d014146668cc8f311ffb003c7f885f507d23ff48d251bd83063da28ccd1990b3f3f0c2cf81e7000a003c34986791f9e4004146917ca33302640c48fe0a273001400785cb0b9a400c8fd8fe6a20301dc0c84fff838228223fcc7e70f7d08360f183e90f6a1fe4106841905fa08762738172813308747f880052272003c2168fe709ba458c2f28fff23f6400c8808fe10dfe0262880c00f0bea44e4214842d1fce0fbc26e9141000a47ec80191630b6217948cc8fc3033a45e47b48fff00920c0c8f787b510ee1f5419d8685059e401c0a386e7021a44048025179809201d48bc5199800a46160ce80490fb145e60889149005e033c2b88461092d45ce7fe8005033a003c2fa861d109621dc3da91ef1ed201d4088924aa2df1ff4436878501c944e67fe800f0bea46d27fec005001e171c2e69222908706cc05c441788ba125a10ec005001e3fc47fe842d1fce47ec8018417043a3f0c79885f522163da40878843219b1a84274830b21993ff620b821d1f863fc47fe8f6910e3003c2fa83e90dde1be480290030d4213a443891ea9ffb3fc47988005001e17d41f48ffd2006172c8858fe7008610062668400a217013422891e49ffb1be420b4401880245e43f7421d800a105c03b8ff1001e068410e8775885210b4050804d1fcd087620b8f311fe2001403b8191200a079c00783e90eea3da408784e923d61ffc42b879102be0bf410e4775800a01dc0f3800f062e087610e86110ee9214e16d8a24882f3f84798800f1fe217d40028417085a3f9c8fd900305ee0b6c7fe81971ed2043c880900510a6484c7e14853800a079c03b86150436214c07e925690a73f847e783cb10a62ec2880c6a1060e13a4866c15f0d9648f43ca4ffd9e623f84002800f1fe210b47f391fb20060b6c17b8a248fb301dc0504417801e3fc42fa8005082e3da40cb87d91fce3a762e691b49b230244537d1730c3921be3ec8fe71fc23f3c1e58a2b1452145c1f186f32501206e0f3831f22151f6600291fb08a249ca20bcfe11e623fc4002810f10de401440d8fc300ee105c7f886150fb121be1f491ec8fb3079c10e821b05fa0a2c9248f0f0ffe070442b879102b9105e798810f1fc200140078fcf10363f0c0f3886f145611447f387db200a185420b821d10ae0bf43ec486f9fc2003c7e783cb14de401428f886e94df17d418384e90eb60cf2437cfe11f9e0f2c5e388538dce0f8a40dc00f241a484c80286e320051f6e1839200882f003c2fa83e90ffe105a3c9c0e701463bca311c45d09490c4e0f3821d04360c4c88944e18ff221dc3b6808a8323079c8b740059d3a003c0c88429087610d47f38ff107de001402e806300c23f0c7b4861723ad001674e800f032210ec7f383ef086a3fc421486231f9e36446c7800509c2067c26e80572282103c2d685b10b5217942f48fff20061e4c27384f909f640147b485f3230a1a84365886f10ae1eec8e88fc30ce2021490b90008f27433429044e1800a3a74007819108763f9c1f784351fe210a427084fb0106109c3078775a00219e42cfc6ff200d167617e817089c33a747988035001e064421a8ff11ed2043c0be84e109ce13e4802918502be))) (q (q (ReplayFast.packedGroup 6 0x1d5a493d141239a45ca3abc0e5124e1d5a8f8d1f11f7d3cbe7979001237a44b2797d1f723f2019c797842b1dde3cb4051803b0366070407287830f0e1dec3d380b90962076a797c0671fca3bc4797803f08ea028c0e080b90ef21e0407251f99ece10ac7b251f780f2215c42f90d71ffa028c0f1806923da47c41f38437007e3ccc8bc810f01ca1d5e8ed8756a3e301a47968fe91fba043c0e08846a3db3dac21b8f64a3d700fc7e785f5241547a67708f6b1ece3d942fa806b007e482c7e751e1851a174a87eceed1df243f477451cd86062efa7b8cf6b1ec63d947b88f5f0b9a01a441a50fd8b9a20d2437d0fd0171004e026801310de3b740ce81a123f63c047848f1505ee06cc16d8aeb0f2206e42b8840a90df004c88c91cd10dd3dbe7908f6305b63dba437c19d034247ec17381b924be0bdc7908f631ede47744374f2f9de206cc79751dd9dc206cc79051d990ea041a8ebc5e5082d431e27190c6a39b01348c8c079232146f603c885680270134009917d8bbe45f28ccc82b0951004e88c8005233201e403b8013200d46660bc9119000a041c8cc8f11200e3c0c0ce81a123f6217c7808f091e2a484c7825199a23200148cc887500250a260f3804d07de458c20585a922621fd41448287064a0b1c017919f88c202b27fbcf6b08623d9a009c1a1215e06740bc8ff707d210c40358f6b1dea3f147998303021e0704051803b03c605748e58012a33301348c8c4270b5245f628c926ca2f307047b54ff782f23d9c7f990af1f8206748fd8f2f24263fda8b9c1c11ebd45060e08f62a2770c0c1828f70a27311d41ff5137a5060ffa899c5db0c413fee17b8f2f1fbe3f347fd8ff7079a0b6c5d8512d9e1a10ac785511f97b212d45e95119a3ca006403a816f01364792882c7b9041d3f0e7e18ff3086e3f9287ac06901ca476c3dc92090f0a17dc7f950d79dea10dc77750c98bee082a85ac60f084d42be7f184311fbd401e78884311e194016801886d0d2a3cc421587751fd1400e7e684311fa1400678884371e153ff67e284371f7d3fc603482730416477407548778d2a21da7f3d0b507b93f868ee82069f9f11d48a74fc3886210ac7f4487f90fe1d527b4c5e508193cc634a868f2011151635685c48a7b14f42a284a69e1f02f40174ef38e960f8a6c8c88d10fa43523bfc0a3036600ec05c81df0f4e1dfa6c7c56b073e06f2537c56b0371281607391dd0415231e035888b8eaa180c139887f90061fe410548799fa221de341900a90eb12a4439c28d10e31844898486f85b62baa436cfcd0d2a3fca0a5c591029521a62c1865290c329e450e81c91409217e30b842690af1824213485581be44fa423c5f7239920fe21a91e8907b06ac86448358bee3642419c44f254120c638490ae905f0e4c86b482d80be231a415c6050c41206e03188608d4f0fbc353481787d247aa409c07124491fb60f0913283df07840f741f383c207ca0dac1a703690ff61f383fc838b06a40e2420f83c6083a103c1e3040d10661f484188417078c105420983c6082220dc3e908351e663f687988f7f20fc3df4811907e20f23f3c83f10251d863f387608eef1f9c3bb475d906a1d72400c8351001203642f8810901321d440447cf90ea1f3a3dac87f0f691d6643f87588fc721fc40646279116189a3eac88b0fa91f4644587d08f4f215c3d347e190da205a3d2c86d0f491dee43c877a8e9f21dc3a7462790aa189a2d3c8470b4d14c641785308fbf20c429847d5905614c23dfc8330a611ed6416853086c31f841b047958fc60d823acc7df06c1004e3ac80128eaf1d5c009474f8e9e004a3aec75d00251d863b080128f2716ec3254791835649823c7c06b248d1e2604191d88f0b01c4913432987e20ca22e9c1e722f913d6383919e83e3174c0f843f587ea13d23aac07123211d4e1f791408e5b0eec89d43e58e0a0f92395c3ef226d1c9e3059134823706b408d46ad8e0e1ab2119c1e9046518c638287268c4b1c1439545a58e0a1cb210cc1e7043106de0d581b6837306ac0dc41bf835606fa100c1e5040107fe0f281fe83f707940fd41fd83ca07f2205c3ef081510461f78410898f1c24318442787e2109a166c1eb059912261fa84c683f307940fc440d87de1032204c3ef08111056040881a881f162c31242698c26122210dc0812259058603e925281330fbc88c400f86ea0dbc191400d805e16dc10d4005801e143c002800f085209a40b08ff1013201c47e1806b1e1e003403a80fd237205c479883171fc20624437400f881e139c0b08ff1000a00340079139082a10b48858fe6882b17d41f492070829103e1348005001a0bb603a929a84d300340cb800482c309a400681610c2e001403a83f123ad058600684fb04d205847f08005081e00320b0c005001a09a403a83f1084e183c8008329200a3f0c1768f0f000a003c33e816085db003c034827f01221ee443687850cfa3f3c1768004881f01d40ca929a85db03fc3c94269889600120b0c0fd1f9d00367b482ed1fc2060c002800d1ed2003c0b0806f00ce3fc4787861704d23f3c251922c84d301dc0f3828b0435098e131836704d10cf629b84aa82c302640068617000a01dc207842907e2109c2738f69067a169478781c102c21e4442b87870d9701dc0f3821b04d603aa2d2c0050132003430b8077083f) (ReplayFast.packedGroup 6 0x43dc1ff859b0fb51d86009845501be004c002844b10d9083e239914e829f1d5440a84b8821b010c05184751085037e00984550026001477880df1e0a3c4478684511e1610a407f87f11db9037e77880130852001422880df1f8a3f047df806b0bea463c3fd90f7065203fc77440df88523be40a7842916f60fa43aa87fb10061ff48ed80df00d204348bc80e5014603fc77a410d885203fc3aa87fb21ee47a487e83290219037e0d087f900d2078c03a80ff0ec2037c07280a3021b1a4437f8efa81bf43dc03481e302de05c48dc810d05fa083c06f913f10de3bbc0218ede90df0ca401d8f2c829f053c3aa87ff23961ff48ed806910de3f8c7b5917903060c0c901486f8eaa200c3fc806916f621bc07f888a90df01a443791ef1ec9053e0cb814e9df32dec2148ff31fca21be2e6861d109a43dc19480ff10dd1d8603a80ff1dea028c0b791b9021a3ccc01d87609de3112c0094eed80da47ba3f8c7f106513a768ac875496f317d474e4a698b9a1872437cef11dd23bbc353c7550b9a456442591c08b3b18a4353414f8b3a486a009c14f00ee004c050804710dd222e7f18eed23d63f72437c85f23b114f62e5861c865300fc7e7414fa23214f40a7832900261c047828f031e120c0c534453d96f2004c88c83290a7a21bc4454ee18baa49125bcc14f237a44645bc8f668a7b053c1948013223214f47af8f0103061c047de453da232004c194814f237a3be4035800501fe180c3aa87fb0ffa200c87b91db0ff23b8478084a90c0a20ac2d5853d05fa083c135866f0b161b5c1e086250dfa0c9a770cee10146039c13f8f6d1056171c2ef8f65007e44e277cc86f1ecd053e0a791191e062de61948b7890a71374936414fa2320ca40a788531df22de6009886e90a7004c194886f002603fc0a7832922323d9c7af8ee100d61d5405187fd23b6039451581c7039a0b9c55b90f1178d053e19480132232001403c80a100620134023804910a6019c78081c116f224a40a78757014605ec76f4f0183822852437ca2b17ae054c59048539ed63d9477091dd014611d4437453d97ae12b60aa8bbe86530ca40098005095a1c0419480050026446478184ad237a44b49108f0123f63c5478482f702fe214a256d00702964002194c013065201dc42f853d00ee028402384ad020d14f6194807710be004c00291a51f850ca629e870106513c8602686cb8bbe1032194c53d0652001479086cb0bbe4662790c53d0652004c88c8f35000a47e48fd92211e423dbc17b8189144924ae7f080ea8a7b0ca4002892b2232004c7b190af000a44647fb8f2f01fe14f40518ff7038243d41858f7108621bbc8074f718dde3fe27b1cff71e6b060c7ff4f2f800a400c5bd81c11fe12dee2fb86031fe524ae7e084311f8914f677a84311de10ca60099119000a01e41948857216a109c2f7853d00ce028402680471ffa435c051892b04fe2dec073830b23b644125bdd00f086e3fba495d00b086e3faa3edc273140914f68d291ec8297013403c80a0802744640028013029606740d0853d1e023c2404a80ff1e0e0f2c3ed88471e22182c37a91310fea0bdc78a83bf05b62d5462c83e30e960f6c631839b03962baa423c6951e0d1f6e7848f0707963c0c7828303245514f60d0819d0fb6052c009804722320014423809501fe24ac5bd86f50a7a0bdc7b18f611ede0f2c62c8ef78df60f8a5bdd25f111524ae92f8f66908f06740238ef700ee03fc79780050a7b0704254853d1256211c060846516ee129c25a858316f53cbe0028f6b0d2a3d8277bc1a101fe3bdc5904f13873642c2445c06b11163d7a77ccef91ebd3bde8b98ef71df301a47b3888b91163d8277bd14122e60c0c8bc91730bee01a490487bd10021d540e08f6690f30c0c90d47db8296446400280790652215c42f90b503421f6c788867b1e251f6e5908327228245cc89d8bbe8d973f7c2158fdc8297001488c87db002606740d0887923f244b40e080671f8605e425486051dee01dc90c91310fea1b2c33682fd0f0e472c28e86fb02ba0f8c087814b1e693bde00287db2232004c0ce81a110f23f0c89691f900ce05e407f86f50dd63f0c37d83e31ff610ac7968fef1f7e3fb408785ff219921e603c885710be42d480091ed23e210dc07f8878924f079c01747db8fb6004c023917c8fb71f6c002801301fe4012423c1e70c221fd401782c702351f6e00980472321004e0bc9119000a004c0ce81a11e5e249c3ed8edd1e163c0423a81b305ce06e48868b028fb74464009819d034200140bc8f2f124e1f6c7b88005033a211c2548ef908e63bdc89bc5db10553dc60029119002606740bc81a11e5e249c42384751df300140ce91371ee1211e7b880671dde3cb47f280a3021e00ec0e083e90ead1f6e0029119002606740bc81a11e5e249c7b8806721fa45bc77a8ef11dbe3bb42fa810f0382463c3ed88470ffa1ffc77c8ee923b6472c03b80eb02ba09ac17e91aea2df0014009911902f206740d08f2f124e3dc487e8475226d21be4378fcea26f0b9c88681c116ed43f60338eef1fd23f9405185f5038245bc8c74f719dc23d9c7b291dd014600fc23a806b01721de43be91590fe644da493c0790652215c42f8327124e3c0c78491cd1e09249e1938f7100ce47c44938b7916c605648fb90fd1de947de1f380a3007e)) (q (ReplayFast.packedGroup 6 0x7f48e385a90b560b8c1899113003e086411983150701095e1728256807713fc01d908900f2011c19b905d034221da01dc4ff008e0cdc82e81a1007617d430190a1204211543ec403b89fe011c19b905d034200ec8208ee92142115407c80a123ca3c7403b8fb703823fc481044ffa12e00ec19b905d034213fc026845122f513fe01d90411dfe24ac7db907b07ce00fc23a8eef10ea3c74051806709fe01e403b9089204210ac3c144ff92563edc77f833720ba068401d904109fe02847ad804b021e404c0f082390e9e1de405d4875866e41740d0892b1f6e00ec03984ff01423d6c025817b10ea404a777c03b20821154777492b807641044958455212e3bbe34a90a092573bfc885907b007641048f2804b2026098c11c90970f5f11d424a8b9a89bf3a748104337807641043d790211dd2428419b86030bfa4224853848d09463edc78e806d060609cc0e0892a866f137c19b47bb807a08e457b44df8b8e137c80985d70bb23bc226fcee9214200ec82087af2042012c78081ff1f6e0b3c1818ef50f761bec77743379dd2428401d90410f5e408426f8fb706063bd43db87bb222a446c77c9013009617840ff86fb059e0cdc8564ef99dd2428477c907b23f648848558f5b05b63bea77ccee9214201140f982d90dea42aa26fcee9214200ec82087af2042065c246908900e23be478e921f0f6e4454885907b1e02404c78180451eb607cc0248111059e0b640a384df21553c0e02182d703e53c0622a804b23c93bee02081f29df33ba4850848d2112442c83d845501f23bfc24a909708ea10ac5e94ef580da0c0c9044ef1a0f647ec85547f1903a14c23d7c7af1dd242823d7c077007641047328e6308aa1fc4305928d1066404c37a87f51eb641ec2ec804521560bf416e81f30df61ebc777d0ad22360cde1e683369dd300ec423c8472081222e022842d111607ca76fc2c1077e0c923f8c04b00ee1fc276ec5e103f9222e88a884d238112f625e903290eb41ec0f690411dfe098c24a823908ea28f2423c695212d095e12b81f88fe3182c2f087f5226207fc86981fc8eaf17b40ff459187320f6c144c36f04c9043644a871c8077425c2c8902101fa3c7401d807710ea3d6c07f8eff051241ec21b842b021a42848448779109e12343c0826b0fe23eda144c03b08521644810807701fa0134419910b014242840d0843105124224284885e8077164481091e1214e01dc07e8f1d00764224035878f0ffa476c07f8eff0146425c073826b109e19ec850449b8bda07f201dc49b01fa3c742c8902110ea3d6c01d80a300ee112c42f84fb1f6e019c08781c112521d5a3fdc25103f916462c8888b08a2112c22a907b2112425c8508755108e1fea445c59110ea3d6c07f90971dfe222c82e81a1145605ec7db910b20f612545bdc47517a5222e43a8f5b0312164407e8f1d1456065c92f8fb68b23164484b477f8b0e49622c8c42910ea3d6c44590a10df642b443a8f5b01fa3c7407f8eff0b221c0482e8189079e1dfc23384751e4241ea445c429086210dc844907b00f201348fd910b014242ac7db81790342484c82e48758092067443a908900f221de22580a090eb012407e8f1d00d603fc84b8eff10ee222c81091e110ea1e3c853488ba12e21dc07e8f1d01fe3bfc035804910ea1d5243bc43108564284910907a90eb028c3fd87fd21ee476c07281c11f6e4794885845520f60ca48504871826a21be1cf886d8ae242c2431c5cf0c39211e87b8329093703fc77f4495892a14dc24d48158c0601c413a887e883f185c20f47ff8b9a218c19441dd8a6612920aec29710e1037e087817f02b9004e0ee80df0026001422a8f110ffe478442347ff9de212a23f0c34707b51f6e1dc83dc8f4f091c3e287948f0f01ac3c7827724cd105634a84148d4f0b0417845d38c2a44c2075c2310b8903a6075800901d112e608d802e83bb004c22a80df03ba4404353806b000a01dc0098429102a12e430885d30fea09ac18b87a70d2a403c3c38f6a8f4f01ac7ec8f610f0f1fc49328816897321dc7e884158cf63f5219cc5430a9a129a0eec01308aa077212ec5db0d8d0776353806b000a037c03b801308521f6c6ca8d931fc60ce440a8fd10796041c43b861122621fd413583bf0526077420a831d201e0e042ff918f0ffa1f8425c825d1e6107767b5917903061fc40ee87a70f0d0ce6353806b000a004c2148591202220547e88339231e17fc373900e86730f2c00285912022004c03580df00ee1ff43ff91db2236027c3fc861122621fd413582fd0fe203ac7b581cf23720ce479982db0de6403240ac6a7082621b406f47db8d4e01ac002841301be01dc00984290bea463c3fd87fd21ee476c34388150b9a1a5433d886d1fa63f54308862922621f6c1358f2b0fe206748dc8f6090db01dc43a481588a20014209807710ea3fa434a8fca8ff3104c25447618b661922353c0130ec21a9c34a8004815318bc054823284bb0974233864e8fe3019c8ef46a780261a9c3b0c44b08aa3fca353c01301be01dc002844b1f9a21cc33d8ff481bf1a9c002801301be3c1c22a86951e211a9e00280df00261a9c7dd869508aa3f12353c01308aa004c2148761118e004c214876101be11447e586a71fa11f6e02183ff248a119c266925b1fad1e0e1398069014600fc23a80e70f06) (ReplayFast.packedGroup 6 0x95c810803b1db63c7402f8e61017248848508003202600dc177814f8b9e00dc2fb805f0ede1db488a90c30fda07cc41690c924120aec1c5827904fa03963ee87c10489000e12b9021067e015c91090a10bee137401d8edb1e3a017c2f6862f10a649b423390890852425c3aa87fd100645c40a791db0eee000c07281cf000102e678390a1067e015c10090c72156172c01d8edb1e3a028c019805f09ba49b420585ed08ce404c05c876f05df3cd404640b980763b6c019877b222a02e477781f303624174167819f0289080612b902100763b6c78390a10bee3c742148f6d0eda430c02f920923ce21441008f5f20b9080612b90210bee0cfc02b83031f6e187408885c70b9e172c80990ab05de138c100862f0f2e05227afc257204200ec76d8f1d1e0e42842fb8f6d23ce21447b34f07a4420cfe12b902100763b6c78e805f1eb600d47af905d0316022406f8fb7067e180c3c6c5f721121234850433f9e3a00ec76d805f04ae40847ad80351ebe41740c5808901be3edc3b69159067e42843c6907b212e10e43aa8f069ec701440fe478d9ebe41747ad8f1d067e42842ef80e70c0a00ec76d803500be062c044876d22b23d8c310433f84ae40847af905d00763b6c78e805f1eb600d40c580890eda430c90f90410ee6446c3b79115229a404c3c6907b00b217b484b8fc3067e0b3c7e082009f8700ec76d8f1d1eb63d7c82e82572042017c01a818b01121db48619209212e10f417f820b04fa09e48f388511cc2187434885cb079221563ee887b0e1d1e367af905d00763b6c7ad80351e3a017c0c5808923ce21447e140df8eda1e34861876f03c63bd4181810f0b42081c42a80de9f8710ec5344fc180763b6c7ad803504ae40847af905d1e3a017c0c580890eda45643b7877b046a094477f80a30176119c23a907b013210a43aa8443211107be16b81ee9f7f177c91f4f5f9eb61c048508257204217dc01d8edb006a3c7402f8f5f011a479c4288a6920f63d9e30e85c70b9e172c80990ab00b23d9a7b2c5ed1ec93ef62eb82dd01121eac0f9484780aa3c2212bc8472142095c82086fb215a1a5c84b4f6380763b6c02f844508523d8a423c257108d3dbe02a85eb05de07fa774c82509d53996029840a90a7110c42947278b9e1eea317c5ed00b210422d5c3b921c50f66317823284af039c14686111e3a39948509219010a020410c90891f6e0bf477482570ede1db43b990f7222a456488d83d9211200ec76d8f1d00be463c2cd844f0e021bd483d905d215600e492281850d620cea1ecc0e70c220a3410c803b1db61c9c31090130b8e16ac2ee803715ee07cc33790ab046a162c1e082d9056e0f643124ee980763b6c214842f1dd21882732cf1d00763b6c7b78f3504af00ec76d805f1eda3bfc12b9013006e023212bc0e7051a184401d8edb1cca398c1288051226207f412b80810bda41747db907b030a3dc601c808e9edf00ec76d8f1d00be00ec76d876d22b2039c146861122620214844843524093db6019805f01193dae27d844310bd3d9e17581fe9ecb01649364f63a31e42227afc03b1e6a3b6a27bc4f709e6153a79ac43d212d3cce23383fe87b30f6482e4f318076061c76d4f2f84fe4322796c4430131039e85380e7214219ec84b4f1589ba1d4a788c18701113c3602b90c69e1720343ef44a1893e1282424c5fd10913c262f08f0585d207fa777c2d91e15039e0739041214e1a0c84b492b8bb20ffa125c5fd006624aa073c0e71e0a3c2477f803b1db6092c80980331dde48847ad870120ba0b5c0c580890dea1dbc85591151e17175c0f94f09a12e3bfc01d8edb20f6125421c8b7a9e0b092c8099097085200ec76d80e71dfe00cc77790a7011a1dbc87b845f1e0a41ea22fc5d92271092e84b845f20f6092c01d8edb01ce3bfc0198eef214e11d4046876f21ee0ffc33f85d5215a1bc4855445f849617840738eff214e00ec76d845f0c423c16222908909c317ec127445f8496039c77f803b1db617bc3049089049f00cc8b8424b89c2092c12785e103ca00ec76d84290e023c1483d83ef00b2488404c81ff24da136c17a82c508be17143048315862a422222fc45f098d21d6304862089c3178401d8edb01ce3bfc01990a703fa005402c907b09c2408478288749df30b0419244e18bc207f402a805909c21c0482e44e1a14e17f47ad907b01ce3bfc777803b1db6062c77c876d21863bd47db8f0509c23c1e24690889e0b00ec76d8efb8872425a77cc03b1db600cc0444ef1a2420cea777c03b1db6018c02f902102c23c723c1c03b031a3b6a073d0970e02417407390211dde00ec76d81611e3a017c8538ef120f600e4046876d22b21e3c84480850892215c3c1851114553bc601d8edb00a6177c227922124da3d6c28c818b14553bbe01d8edb085210e4219907b2112014c2ef926d010a3bba073d05d214e00ec76d80630bfa03ec78e827f04161ee43de91db23ce039c0018c61011210e40c5907b24423d6a777c50710ad3ba62ef907a98c317f4031892b84fe02348c0820a90ef17ec8b8487580763b6c0b0884f1e3a09ac02f80a318c242243c191f301151e0e01d8edb091a06047db477980763b6c0c2817d20ba0ba47ad44ff888a1032270c5fb00ca00cc270918e866f00ec76d83158866425a189c03b03023b6a12bc25704a2)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c1ef5033819e43ca810c4b50b25404e15990e2a023088c1548244a01f190c2b08714a01b15848a3500b88ba1242803c11d09a140162b590038e8a4a2a800c81d09a53fa62328fe89fff08448dd42df85be2c823f0c3b90fc13ff606885909de70d4c7794ffb877a0e6415a8fb69ff301cc0504ff7871e1ac43884ff5904e13ba7e1c65f22850b7e16f8fc3178d3fce1d080cd036e04ac09988130a6e0254017919b05c23fc607e80ac9fd703247f54fef84520ac407a866d07860a7a7f6c65f0e413fae05f802e9fd303bc0564fdf85820bd229fc53f092d3f0e0e48fc3156d3f762f2926c9f8b1efc4424fc38f9e32be0e88bd8995718f4620c3d3219e1c4a61fc82d08f530ce8d3871e91130e3c44487108f9f0e843e74c278982046a50ac21101e20a623e7c56b10250b7e1cc8a15056a0b7c1de835307b50b8606681b71fd2099216fcc27142a0b7c7e18cb085bf0ad41cc81cb0aae2c1c0dd80cd195e06dc08e8135026631941c786b118661cc438888810f9e0b7c1ed836f0772097c63f81ed05760b8216fc32d068e0b7c15d8c7e98670e641f0836f04ca3f8c12f470da1761c32613ca151f8a3f7c15a872d07320f8c1ed873106de0ee46558c331886072c2ab8adb03761e5c0668c41187e06dc12f863d023a04d40f68c2705760e3c3588fdd0e2532ae1f187310b020edc32f8721111a21f465581cb156e3fac31980cd0b213fae655839907b60dbc1b683e30e62456c3578fe1019a06dc2c88fe984be04cc7f1c5e703fd32ae1cc83db06da0f8c3988fe319561e5c0688b050b220e542b28fe58c661c4a7f1c5610c7a1c4c3868395071e1abc5828c631fc304d417a4fdf86a62852770c399055e3b827eec8810f9e0b827ecc35307c53f1650a8fc38e960d4c15a83e29ecf1ccc3904f5f82760bd27adc65f10b1285650a8a2a96072214408859295d721f48ad4a1582f207340e381cf142a3d6c5758797156d2bae5758b031ebe32aa575cf671f8616041db8aeb10262ada575c2b50aa215ac399863d1f8a1c84446887d0e260e3c5758fcf8e960d3c1f14fc58caa197c56d848581ea12127e1cb051026033429985370aa215bc0db8cad023a1ccc31e8fc30e6616041db82b502f20f6c396836f0772310c132825f18fa197c02a85e702a21c8432488930c521e7c0e280dd0202028403c84ae9f870cb41a4834f18fa318c15d838f0d6222243894f5b93fa3d6c2b58c929ecf0ad47b38cb11f830ef47dbc74707c13d9e15a8f0b160e3d7e066878c90b321643904f5b942a204c4fe4a1587320e844fec9fd1eb6074c0e48a149eb729c40e38b6a9e6b470c1204efb8d860aec77d4f3187720d241ef488991120b7a78ec36f04c13c2e1de874907c13c2609f90b09e0f1efc4494eff903a133a77dc8950e453bc61598ee187760f8276dc3bb053d39862b58f1296c71b0c38f4a699e1611ea508c60b043121e602580a0904f209c449482d8fce2212409c0cd0379200e12f87fd845a19223e6c3b9068242ca3ddc05503f11e562f081fa8f1b15ac87847838ad606f23bdc3b9068e0f7a3bcc5d90f75171e2f084e3809607f226fc44d23790cfe77782d91de10cde0c58f030f56000218ac07b217d0c4e301820a85df45dc3dd411382260b3201dc5cf006e1dbc3b6911521861fb40f990c90716088c01d4285806e45dc393403b8bee018c86482852411000e00180e7094600ea142c2bb075a09f614287cd0f2900ee01d908884031614312403b8402404c073800302ba4084301827d0076465476d427d8006039c25183372111080600180e700763b6c10084a30629080607380030402128c844420180763b6c1008f5b006a039c001815d2462408212bc4cd1dc1080613e90a101ce080401d8edb00060574810806300aa3c2482e825702220bbc3b687830626023a177c0e70006057426f427d80763b6c17784e3067e3d6c02a8f6f05d242ac0ff85cb04f90cfe17780e700060574810803b1db6018c19f44e385de039c001815d204200ec76d806304ae138c100800300763b6c7b781112156172c41f8313807200cc83d8eff014e34fa177c03b1db60bbc0c6905c85df00ec76d82ef05d2061c7ad42ef82f20c4c7db82ef1e623d6a177c20100763b6c073800302ba40840318055022207fc2e3820c840300ec76d800300f63edc0c0800300f601fc844803b1db60804850843504ae039c0ae902105de00ec76d843500c60ba4271cf5b067f00d490e42ef80763b6c001807f21120804850801503fe171c13ec5ed20f600e441f425781ce000c0ae90211f6e21e482e420181ce000c0ae902100fe422403d8fb7002a17840ff82cf0ef21c0482e88130606452a0aec07d02b902e62fb861c800702e401d8edb1e3a017c001907b007202348f3885104ae080453490a084031c0410042578402095c81085f70e024282100d05d00763b6c78e8257204208040c6827d05de3edc18181c114210bbe05c803b1db6000c83d803904ae4084177923121110bbe100827d067e044404184fb02e509f601d8edb01723c7402f800320f600e4046876d2186095c81082fd064e48243c2878c8403417405c803b1db63c7402f800320f600e4046876d2186095c81082011f6e0c9c409830323de422485081c108922d8a100c193067d02e601d8edb00063bec83d4003867e) (ReplayFast.packedGroup 6 0x13424c823d13f9083e0188cc3009a012c0248d09147633fc1078d150dea33dc67f8d0906d214ec1bb85491a420be42728a7c841f1fb43d89117041e344262cc43d09463882590c08702152ade1ff86c98d920232541c68f000929f626682dd17f529c618b91d493fb11e45cd496d89f20c92493c36906f6099459089fd06d20dec13281ad06e206bc5388c8d14762adc493829b03ce00bc1f78a831a3229f46cb492794762adc0d681af12da31644938e5904ea36d4006c1e70019249e4b68ab70a9a06b42a181af08ee38ec252827507e2249c6d64c5992da06b40d78d191a3a09d468081e7005e0fbc5414a3b98b228ec68c4c8d8a9a14ec24b4c59847208f46cb427798b209dc1398db898b315342a1853b0a9234a413a8d3c94e30da41bd82650a9a14ec6ec8d03092e31624fec36906f609942a681ad0a7606bc4fe8dd91a0629c46c2823f18b2323424c4c599b0a08fc0d681af156e11e46468dc694e30da41bd8265164127f61b4837b04ca2c841b8836906f609945388c59053227f42a681ad0a7606bc648823d191e25b401783ef09322adc23c8da504e634b2648cd0119ea33fc139823b12d9323e4fe823d06d20dec1328946964306b40d78b2098b327f41b4837b04ca29c42a6853b092e128c0d681af18b208f455b8a8308ee0fbc69f8dad1c3a00bc002860300e216c40f8840d0f521d46214875098b306b40d78c5919fe08ec55b8a83191b0fbc4a3802e98b306b40d781e51a7e00bc541895c964307f40f285af005d2ade0d681af12f625fc0174a83950611dc2398d089507344423c8e0893fb0da41bd8265035a06bc68c89fd005e07946cb8239128d27f61b4837b04ca34642a6853b07de126470889fd1b2e08e44bf84751c6d2a06217917094e306b40d781e7005e16bc5388d1914fa07f46cb4a7f8bea45c253ec239129129c629d854d07de1264538853b0a9a0fbc24c823b12fe29f468484731a2129f61f7847908ee3822538c5af07de29c411e897f08f207f46c44a7183fa33fa4b6c1ad035e25b44b5802e947708ec67f49fd8b5e07f21abc3ef07e61242124c0d5037d090e124835704851e0e2bc857b16e911be8368ec9085e41fa16fcb21156e32bc6498a830a2632bc5908ab713fa324c541856b239232bc5908a71039a2adc4fe846f19262a0c53780cf14fa0b7c51d838714fe15ac858839f14b61ac480788870ed6220c3e28643015e0ea4398864f055a0f4c12486f305ae3d62237cb2114e207346578a7f156e27f46498a83023a444c398846f14fa033c3c1839f0aba296c3588ff7110220742869105150111be5908a71039a32bc53f8c8d097615fc8898c590ab6119c398811d05be28ec1c38ab719262a0c0d485830e8a2a143278713055a301443d888108b242dc40e8b0509a2435c32a846f206212ac07d8efc991b2c8453881cd195e2adc6498a830a1a2a0262cccaf05be2c8453881cd0c8628ea602c7411f8929c655b8caf1642324c54189fd14e2323416f8c050a1a32440678783073e3164537811d070618fc61c8513191d30e62ae86b10e2a45948824a71956e2c846578c93150627f42b591c9156e32bc5908a7119262a0c16f8c0522321cc464a85810ac2451c43d90b710462c1432a865f187203d428684a90a2632442098c8f02a6447e25d84eca2332adc5908caf19262a0c3a2911396422adc6578c93150642844fe51058976134a880c2a90cbe40f2649c1cf03a229c2541cc93039a2a0a657cab7164214746578bc6a1fb1b5c1e090f58b161892879c13505ed42fe1c382a7217d435e297846909a1433e2c38423095d0a8636a85890c490a76150836f05391e4609b879098cb0e7c63250cd8daa103a863c5551606451a85fc223048942f605781029f8b3f1438950ab8e62472283dc56b2195400606781b89eb70ef43a48c7a99630eec14d4cad8986046a63fc4230ca531f61a990408e4716041db86c30e4531ee1cb834d07bd317e15482230c8202dc1224c4384d2217c1914c01a0022202583c65f160b0edc2c08720956f42ac59082df217e0d4c60087310e8e2adc63d8b0718be310c1c983bb0566304c1b38c7d111a21f45824c7d8b020edc83d8720960b18fc38990d50aae2c12232c465015931ee1a9839b174a304e1dd82b307b52ade6008747156e0e6c0dd903317322f6c1548c130aae15746564c0186a630041de83df07362ada621cc4303962b6a600c35307c60acc6008ba498cb04d40db4c01980215441a983e3054a2adc8198bdb18270ecc2c0865f18ca304c39a8c110c7a216625a885898cb197c31f83930e66447c85e4c638bce07f2600c35307c60acc1528ba518022ada62fcc1303962b22583cb07039632c255bcbd903962ada600c3b3073640cc858877b026a317c63e8c7f180231ec2bd87390c7e3d6a62fc1bd173202bc1d981a9044618fc62f838b0576039262fc3b318c6319462f857b0e723d6e25a8f5aa17f147485550138776404a85cc5610e253d6e1548f5a8d571aac089472382b61c8c85c81c4a1671d2494550ab964242ac3a590b2a1771f743e08240a16728ac0e78bd8a15742ac5908a2b039e42845ec50af869e0f7a856c58b07c942ae5908a2b038e2ada853c39b1e6142862b591c8a12f1d1c8814481890214ac2c95089873604740db507b8caa417607a829ea083)) (q (ReplayFast.packedGroup 6 0x2c84085805b001224243be8c6d191a32542188caf8856383264acc95013a0b7a64ac1ad035e32540174c8d835a06bc026802f191a325616f81ab013e324644f88d3038e2412646c36906ee10a42188fdd1b26136c26e82391c9a355417c82dd12dd31b6004862906d20dec46a825f0bb6192a484c4130a9a150c34a8d1514fa129246acb21035e06b469f854d0a76124c0f2810b009600bc636805b001206ac6468d0908560b7c04f88d51212071c4504c8d835e06b40f2804b005e34fc2f38c8d009606ac64881ff05d2352c0d988d499230da41b883db1bd20f2c4a94c8d835611d421588f3125e272c04f81c7117931b61f8810b06d206ac1b88d0d1c0a11d4479892f0366071c0e48d4d117a26cc0cd83da9643042c00481ad03560dc40d78b2103ca179c025802f03fe235448481c703922284871895296433444085805b06f60da412f800504722c844a4c1ad035e251c4a4802e964306ac0248c8d1aa12a06209877c94fb176c87448df9b3237f44238d5c8ef310e446f8778883f44bc20f829e8db71b6c1924a5b83160b5c52d4a3b8d061a5c37d8e6e93fb02348c08848927336b421c8da48bf3018c2fc8848924f38ec21c8e1491bf43bc22f47639a0236e46d487631a51210e2ed87610c41200601980391a111fce6068ac703962cca3d7c34505e91eb666d842d19ad1e563ca843b087a38223caccdf086e335a3c3c45705bd106e20d8d6a8efb15342a184a48ec7028c3c3406b80d649a23afc75f0c2218346df475f9cd618546dc45a580ca10621fec629230d07c620e82de80b7016c6e981f107fa1694668843d1b9d16960268dc7086e373a20dc1ad09f605ba1fec05b1ba607c439380311a0615340d5853b07fa013402580491b8e36146a38dcf09260ca423a87f70ec607cc8a68dc5034228b40908ab887fb016c6e981f10e4e00c46818cd107fa023420d85a51b891c9e2e685cf1b8e01646c245a58b4a1bbc6f145a5a3ce214429ec5f30c39106e3b7911521ee106c6e383291b9d106e02c80571b0a45346a343fd835a019403180611b9636846b38f6b09f605dc18f8dc71b9e378c23a85f321d907d604691e710a214f20f8c00900b6374c0d781ad062e00bc2d885bf06d20dec0f2825f03ea373c0f883fd085210c49368dcb0a0e109a1fecdcf1ba619ec0f28d8503ce3684681803d034a0ff46688063011a041406e803a87fb114416f41f58a9a14ec0fa43178012153429d83ef0b5e16f4249864880b7340c2a681ad0a7606bc02d8317005e0fbc1f88dc71b96373c24984750856272c22a810a862f0da41bd81e504be16fc02d80090bb6340c2a6853b03ea07946c2836903560ddc910844f1a8e49b426d8de105f20b740d988de841f24e40e489bc83e306b40d7925082bf181430484a480b7057c6e3803100b617bc30286091b962a04668804903e1016e0af8dc700620024681837b06d2016c024805519a2097c6c2820f1bba373c21c84e108be372c3fb848d0eee359c030808c841f176c2a6853b0c5207d6249864c80b7057c6e380310012176c68181ab1a8e083c31491330852112422a8dcb1b9e455c668805b00ca11d4326808d03ea1dbc5da8ab921ee049c1fe420f82be07c66ee8d471b8e0da42a183710a760ddc2a486f50df61bac3808de109ca37942d28de31b8a0bd4266871905b631b20afc03100b2013402b8d8519a2351c22781f11b9e057c6d086f50e0237843fa8dc505fa062c19f415f82be372c0fdc603086645c20afc063091a215c8948d6709ce378c0be810f047a0c2c3af815e83e3351c66885ef0c1618243038da11b96378c03191cf1ace02ec27381f10332475417e87850f7a200420d41f19bc636846a38d8506d20dc41bb8dc505e20c8c16b81ef860a2eba05dc1ad06e20ddc0b7817703320c8a004c92703de376468181fb1b8e01646c2823f009a334401881f10f5a1ec43be91e7041e374c6e78477087a02ec004808c841f376437a86fb1bc21c2c6f241fb83de340c6ec892706d20dec132854d0a760fdc2e884790932083c11f8d8500aa351c0258cd107ee00c40d5853b0a920c5c3ca83ff0fe61fdc3be877703f617ac6f084e5099a319c58481210e4d1e5621d87951ba50c5e0258cd100aa0da41bb83170876374c38086f505e90c5e02a8d470096334401883ff0fe61fdc3be8777062e1c9e045800910850c5e02a8d470096061c668420f8a7615341fb849903de340c6ec836906f609944fe41ef841e249c18b8ce700960da41bd826503de384468c8a3b0f5e38da18bc20f124e07bc7088d1900621c9c6cb8055062e391453e8b211c4a323e251867d1cb12c8621d8a7e94fb083c49381ef1c2200c468c87271b2e015418b8e45087634e47b6876f21ee0ca471b43179c220c5c7088d5914fa1dbc87b82570dea397253ec23d011a35e4032848d1c491c9e3bc87b1222e0c5c22f8e36862f10e471b41ef8062016402680571476365c6738d5903de08f46bc87271c8a1fb43d490c3062e0004044843500c638947b58db4862f06b40bc818b23aa05bc6fc82fd09f60c5c71287851b691c9e018823d1af2123471280651e2108f6030817d011107be68c876f222a2bdc39381ef0bae39146fc86f71cb9083e1b4837b04ca249c590810b041e08f40d5804d009229f46a58c8d83662ab253ec53b0a9a) (ReplayFast.packedGroup 6 0x6ac0d7815719ce10e402f808d01ce1dbc3b8823521ee44543d280db125649140f9804f08e211a41c58d5909960b4c0928127023e44fc0528109054a039412281c30f82076c2c787d482af0dec1b481ab035e011c07f826101b5039e2ec804522ee2bda058c0091a32081c01d8d97001234642a6837b035a0da40d5853b035e0a9413080b101f2339c01b80e700fe055c06d802f0922079c6da81590b42128c6bc85f91cb1056616f844503e1055e07380091a3203e467380531c2210e416f8449191e3912073c03b1b2e002468c837b06d20a9413080f919ce00dc05881ad035e389421982df02ae01940468db50eda079c03e9159005e014c0278e1108ae35642ec83371bf2086c6bc815d0322205c07341578076365c0048d1901f2339c01b81fa816306ac29d81af003a0d5c06d403b801234640d681af03ca014401d8db502b202c469f802f1c220fc4712815701f2339c01c923082af002468c81af00a215340d680b103ca00bc1f8918c8163002468c805102ae17b40588d7902c21fec6ec40b1816215342a184a700123464102820781f63762102c07319ce0564103820505bd081e0c08000840b00ec6da815902ae1db48ac875503e31a54722415780123464028854d035614ec0d7849101b609446ec816102ae35e20b0c0b11c4a056401d8db500f6231c69c4157801234640288e11016201740ac803b029a324469c80f919ce330c16f84570bc2055c0ff40b180ba056401d8db500123464028854d035614ec0d7807900fe020c6738d391af202c470884910072036c1288dd904e61a540468e450eda430c10582070c020c0c73186ed1bf102c603f8d3902b200ec6da80091a320dec1b880b104a2376414c827308862e920acc0091a320144214815902c2339c21e84391c8a384491092110bc20da41bb870105ea07fa0b0c1590852002468c805100f23894218842b1c8a384476e80d11e4105660048d1900a207940d681af1a7e00bc1f88e110856389201dc54d0a86454c01d41578072211c1758d591cba05f491c8256816301442a681ab0a7606bc06d849b092100ee0048d1900a207942a681ad0a8606bc01783f1094e002468c81af00a215340d681e5005e0fc42a1815d0949002605781571a7200ec05880091b6900ee01d84ff19ce153429d80af092e10a421c80991c2102c601d81e509fe339c0ab8d390a9a14ec0578497035a06ac0d780b11a7e384423a895d157200bc02a81f0816300cc031808d0eda4564861876f03c6153429d80af092e06ac03f807b1c4a35e41f486030f0a10640ad815916462a54058913e807713fc673803302ae06946cb81611c8a10f41028db500c619ec0468285007508160ab8d39015e002603e8009051601f44398d2c82c3055c69c80af040a36d40b0807d00b508166cb845f1c221de42ef83ef09fe339c2a6853b015e125c2a183770a9210a42198205081a1cac7128831002a006c304912909b615123bcc4ff19ce018c019808d0eda456416f8755888a1d54712445f89fe339c01981571a7210e43bc845f1bb21fdc0b087771b6a018c04644ff82ae34e40578d8282af13fc2a6815719ce150c06e844b094d13fe2a6853b015e125c0ab8ce70a86037425384ff1c2211d403c83f1095606b41b483770a9206bc431802f0092012c6ac8d971392391441585dd1cba0be427282dd099a319a4e4c475086e2f4a431c5b1139220ac21b8e4489ff01e40268909088e16c420641f1836635620abc0dd0a9a02bc2a1815703e2454402d41f182ae03742a68543095603742a68543051a33d425341579b6a017c05180af02ae39641028f6d230207c2102c54d0a76125c2148433087a10e47128e451c22177c27f872b002a141c85a41f18146017c6da81571cb207c46bc80330a9a14ec057849706e20ddc7b6876f0eda479c87b915901c621443aa8e250c1e081490491d10c02391400186ed06423efc5e084751c2108162a6853b015e125c1818205061637e400186ed1c8a0ca47088f2d10c6365a0f8cdb50066017c2d08f6d0ede1db487b91590eaa389450290c324120bf40f84a058b3617dc3008e451cc609a422291391c211686219843d1c4a123472241f18eda45640d687551c4a020c0f8817682af09fc2fe8a0481c7078c3c090c30416081c07185a102ae1d3a6c1c07301fa002262cc43318b135760e58b6c9a5b15342a18cf5094934a65e78d21957e34260e48b2899ff15941ca87128bf306042fc4cf5810a44ba66dc43309c1330e6da8d791c4a37e471b86030866460a646c05b191a03cc6624c9586062e82648c0dd0671323606e810098db23740e58912987316bc2d8802e964309cc4a5441f886210dc702405b80b6107c0ae8106883f016c1bd8371083e1df24a4c3f109490c5e1a5816b0db508e60928c3880b7042c1bd83710472016c14d877d07e206b40d78317129600ba18bc1ab01362c6455781c71445016e083805b16420c5c6368c8c91ab06ac6484239820e0c5c590805b198631b402d810b164223541b4837b04be32542a6853b19ea09d46c182391292124c66d8da499eb153429d8d99047225242498e1519b711d45cd4cc3991a330c6d8867d1b71330e13a86951c91325668082751a39323625186951c4125260268948921306b40d783ef009a00ba18bc31708260da41bd88d504be))) (q (q (ReplayFast.packedGroup 6 0x1db4861833900fa36a442486c71c5100ee02e80251c3a0394041807f0075028e02d808704ee028c177c07f0209081e314866f040e1712051c03501ae06640049137014509de8ab844f0331028e3418e28806b06640518033006a09dc400922119ed09de0048199014600dc01c82771b12113c3ba427783e20022051ca81014600240cc85db0c52092e324820b81a2192a087c0252325028e004819905be028c2ed86290c92113c8ab40a380ca02343b9911b0eda4564861876f00b60fa406b8031001206642ed854d06f6150c1b8853b0a92092c14f82770c1602048b8859b0b4617ec68e8d3d1afa0bbc051820b227e07fc0878219059e237c17e81850675092e02d807d049509de20982f904ee0c4a125d2310835081e2a1837106ee152436786250de21ab206bc24b03321bac06b8dcb040e06642278dc7007248a46f1424b81ae372c16f82078866373a06bc24b08520cac03f8d2b07e200c40728da100c6066400491371bba081c13f87b923b6035c2cf8d0281af493c06b8dc684970cac03f8d2b07e200c40728da100c606640048449226e377412582071a061ef4270886486570fc401880e5033200240d681af00b600bc9278dc701ae36841b88377225212342248de30656359c18589a081af10e46e740318062035c3be446983ae07444f7445f839627ea06bc00901ae066220dc8771b71035e00a80d700b51066301887e81af176c314864901ae192a12dc5d91e0500c6018823d8332112416f403184b6066400a805b00a2013c01884391aa2001424687010bb235c46f8823d0f563c0a12dc01500b6013c0298d4b0836005402d805100a636240278d4b033200c42468d6b00c23ef437a8e188333021c0048419033210a43ba879504b5106e0bc817d0835096e0cc8419001210a43ba8e0d087238ca0ccc45f033236c412d8e2108d2180c265446988be06646d880630832002423481f11b25096e20c819908be36c46e9806304b6383401c808d0eda430c4248e49010e1b320ccc45f0832096c706858f07e2039402780511aaa364c2ec833709fe37d40308d75033229c227fc45f0832096c706858f07e203940288d930bb2013c27f8d548b1f096c2ce44ff8072023419b876f1bea43dc12b86f91c9911a612d8e0d01cf176401c81ab035e0234073876f046a43dc79980da84b700240d681ab035e0fbc2f28053091e104406d823504b6364c01b84ff1b62079c072802f1c42017403e8081011a34d46ba876f0eda44548ac8af70f1e205c2eb8e491ca21d7c23444ff806e018c046876f222a2bdc2eb84db1c99117e22f84ff010e1b3471d867d1b9d13fe34a858f0e4e10640288d8500a6371c27f804f1a8e0cdc6e2818700021dbc87b82570df237822c7c41909fe168422f83f101ca163c2fc808c8b1f00243b790f70d2a163a2fcc0630d2a36822d0c45f07e213fc20c81ad035606bc06d82350b421fb43d891e7011a000402e817911aa00ba2d0c009035e06ac06d825b0d2a361227fc41900121a54270445f8832021c00484ff0b4200c401c8037006a117c0d581af01b6096c6c48d430bca137420845a18d2a29fc70e459d810e1e1a27fc009035606bc6e5806509c202343b791e721ee445442884ff0b1e036c39391c08b1f119c2478dcf229e371a27fc009046a096c3f68d8489c306ac0d78031007200dc6e38d85091e096c06d44cb806245c222fc2df091e115a20cc05b088a106403e84cb08be13fc6808da909c236e227fc05b083201f4265844508be13fc2c780331a0619f468e458f8bee016c02e808d0eda430c864858f04ea45c46e5458f8bee45c471444ff80b601746e98d151b62392401989fc8997016c20c807d088a132c27f8e211a2a36c42a2c033246113fe2228419099613fc2fa91710066340c34a8d1089ff11146e586951c39132e62c8e33086a3872238c5f5086a45c2234c59d1c99117e22f8435086638ca22fce21087a3872105cd270f1e3662103c5fd1092082c13f8d2a807734c46b88d111b5a081c01980a304e600ea103c0011eda081a222c05b00fe1066043810085f31d8c6d042d3868a0d440b841f180a207c2052c05901490a163d682de840f060467d415982b238ca102c60b226507ee14584ae832301cc0c841f18bce096c0fe41c3838607240e888fe838723b40e589c0834b249446881d71279064607c80fd00b5058607e84a682b332bc71041578bb621d20a7c14305f1047e0d681af1871038e0d681af0b7a16fc01740df80e60ce2058c5b30c9502961298c628013002471b405f8e020bd201dc0e30ed900262a685430162129c01d80091a32029402983ef016234e41bd81ad06e206bc07280791b6a00bc02f8dd905322c8202fc0091a3203fc01dc0091a32029402983ef016234e401d8d97034a339c01b805f023e03946da81571bf2037c046876f0eda053c88a90c31c8a3bbc0488e5d0dc2398a06fc1571bf202941f780091a32014c08f80e51b6a339c0588d3900be00ec6cb8037087a16847228d790bbe214c0c28d5901be02220abcce702ae10f43808e4482af02941f780091a32014c08f80e51b6a339c0588d3900be00ec6cb8037034a0234630814f1cb239143078fbe823f02c419c40e5835a06bc0f38085005d029601d8d971c22176402283e70a76153424880b11a7207840048d19034a) (ReplayFast.packedGroup 6 0xb561c78714802f005c0138146848321f438788290eb20b541204cfba1d218a466b4cf784460e4c414875905a21b32368c63d0da133c612f862919d7179c3244ce78dae1cba671c7471e610cf6299833c8d5b131435648898d621574092888899bf0e3c2a14c8d86920f721afc35f0572323266bc5a90cdd33460aa8c62999b0b1c1924ccb8afe3302664c6090b8933161b283249117222c61b83b118a1330e1e086d7195f1d1c3124c9187721d1c36b8fe6852b0f0436b874721e902ae14a80aa991f0eb432f857d1df5323619182030505318e1d886c32352086a62cc25f1873179c5bc4ba584220a6235ac5e103fd13d635a84f4850f0a1c0074b79809607fa5b1c7330cbe41822d1c60b0b451d5e02c87569643014402782f08cc70e1c120459b8cc6166a57bc5cf03e509161c38244952300540a14a81873e29c253fc9c900960bc2538c13512723192416c47f105a40323ffc7ff179d031611780c5233d28ee2f085dd05ed28160aa815117191196117846493fb1d9c34c49c985e224ac0fe49c18bce192a109c2c10d721adc10949a18e1245d21ecc6650cd61712055c0ab07b109262b8839f04912526261854e927b15f4361821b097605547fa493992563d8c178492b85e217ac17a4927872609148e1871484430bcc1c081ed0442090247fc3f9099e14be297847a91bf01240a148d58bce43a2072c3b50f920392463c3ad0fb9222e1d683b5191521fe1d983b5172105de0d1851102ed21d60b38ffe90cb184433748638cda0a8a42fc42d1d7d214e160832090a30e7409e80d3036d212643d883fa16e086a257c5330a6e12ba418c07502d9043617f810c905710742c384a486eb0dd412f410d875a0c1413c810c902f0b0436b832282e701d40b947f580ee1fd2409c57d091d04fe2b7813e9003158423b871288c715c420b41f7858207dc869870708c51ffe519833317891fee8c586b28fdb0b0c08882f08f830e2438844638582434c1df8709042508c611884628f73107425447b187f211fa367c1eb0d9d1ebe43e8fe48a7f14cc29f47ad8e1208b41c041f7873a07dc35c82f28f57195425540e581ca0a0a366c63f0446090206cc0d90d991e5643e87128f1f19549204787835a0b0c8684249827a09223bec73120191de60f682f08ee704c409e802e8ec70e9c1d48b4c8ebf18443aac08122611c9e1ba836706f603aa38eca9102b6287236cca6d1912054c5b346d385e60bd402a81fc8da318fc60b44c78ac21594585446388c6131a367c2c3005d1b362b881be8cd30a6c2d1829e81d7438407583808bf30ea41d28b668bcb014476e45a1874e16822d1c07d0fe916861d28c368b3f0fcc4a442e385c60e0209fc13f037d167617482628b3719a42e2458f8dae103a2a6c7c5217d152602887fa85f30e7c17c45438c7a42e2109c5c50a86084c19145438da21b642e2453d873e42c2292c1931fe513fe29290d689c3176444544cb88621ffa24dc42d16f108d635d8234891f0ed47f6419988ba0662245c57721b1121e2e5853c80cf175c0334239871e08e2222c39f1fc1107e0318f2e883705fc909421f8b02087a10dc3b1043510662c19258882315a420b431380e20c4a19bc55d1fed095e021825686570e4c80743098742204a17cc56f1e110a1602b885283770e6c0dd427780b2126a125c4531e4108f6042885e846b0b0409f87ae843f0edc38f421b8afa2d8a103c585078218920ccd1d70925064e0668c6482b3033c3c840e78dae0c92072d0b70e421c7429683090fb9038e15a83e081bf015c10f8fdc81af15c40de40c98da6490a05dc4870916153a051c0370b9e20fa046c56d08ba12f2033c2dd03e5016e04184fb017500ce0e48c9a806300c40198079011a016c00480e3023e092a01ac0d10c9100c60188035006611246718cd10d2a337a01ac031191a002401a81f1199500d60198031006a338c6688cdf00ce128c51d406780620024019803519c63344646854d0a8633140338a7d0955019e2468cc900ce00243ba8cd7008a17641f8823501922bdc07287a9199a430c424913719d500d616f8031191a00243ba8794806700c400480350066028c64687750509028e01980350012037c02d877505be107c70e842d1c1100ce019803119c600d4004854d0a8645a402d877502b20b7a046c015008e016a01dc071083100d601880350066323400484570bca014c2478517082100d601a809700b500d62a6854301f2129a019c03100661154668845519be1bec34b8cf0806700242ed882b0ef900c60048199006610a42ed882b0efa00c40cc80090a9a0dec2a1837107e2039401a805b00fe0a6401d84aa806b00cc21480090eea0fc401880e501ae0dec0d68371035e00d403f84a31272249c017829b04ea252a01ac00907e200c407281990c120dec2a18371053200d4314803b0cde1bec8948624806b15342a184aa806715342a1823d094a08f401a8009033200cc04681f11b16035c01885db0c52028c0f381ad06d20dc40d785d901ce0174030802f1ade086c1ed8ded0796063419b88b903263532046c033001207c411e80351b52018c06b8033006200240cc85db1b1600dc046876d21862124714862901ce028e8d08e048077008c30483f10bb6081a019c4450062035c01a805b0076028c02e80090332176c6868033011a)) (q (ReplayFast.packedGroup 6 0x371c3078e3d03ca17b46ba84130ce219f433c8dd1014a172473386ff1bf5184e2128cd91b8e183c6768ddf19ca19ec670442587e21c2438381e50d52171421286a90c2610dc21d842919c207941f8837d06f2151c02581fd23ca4a3408d802f1fd63fa2618d28d03420bd2354c613086e10ec214837306f217ac6708e3f009601e405091e5251a06846b98d5312da37cc20d8dae8c27377c3098ce500961aa42f385eb1c9e391c214807901420fdc2a5836b06e614e41bc8e35092211cc8f2928d034210046bb83251aae24ac6fb8e53060e0b6c62946a99bbe184c672842900f2012c05083f10e120df42a5870706fe15041b9853906f2151c0f28d750d5217140fe8e530c1e479494681a11aee0c9408d8df7060e00bc7f58ff11861377e0f285e11035184e21c8e3489f31c1c382861309f125b693f896d0479018603081851bc5095e87582569aeb1c2438383f11ae90c7e27e831e8c2b1a5433d8dde863f1c1c3828615063e1b726f6c69519c137ae21d8e0a999343ac05c49c19b8e183c7258dd50d0638d240dc7090e0e0fc466445c99b8e27046f58dab1c4e018c2e486711c561834717883508523d9426e84db1a9e206c7164deb9b8e17b41f787090a960dfc2a0853903ca1aa43078deb1cda19c40014deb9b8e183c6f58e5b1b761724031883508523d946e984db1abe206c7344deb8ce219ec71c403b8e121c14337826b007537a623c83fe93831c2412989c09bc710ec7b844f989f21b726f0c4350876381a6eece1b085e33ca6b4c305061635a26ecc3031afd35b66b68da71bd63724776830303064a3a6e9c5ed0509218617288611ba607340e38afe9ba72dcc0e98aa89b9f373c21884371c0d373e70f842d1c1530c66ea8db306fa0dcc14d8e4b04ea37546fb836b06e60f6c1e58c309b9713ec0cb81709b8f1c2438381e507de17b42e24dc59c46383c2178ce48293050c63d81489b7f173421691c09b730e6c0db4caf877a32ba433c45d10cd36d603a804924e136c616b82d91eb936b646689629b53094413b4da5911a21f467f4da1873634526ccc0772261365e07f8494952300845484cd187720d241ed4c018576334244ac2ad07a5213e1118895091d205e19b86b1180101f603e884e8d5b0edc0e244c7868a205a1f2c3af07c911962ab84c6846b0e7c11a40678082019a07bc0f708c9199616586ac84631994118437b86f600c4319836904c90836038820c980b0e2460242e187420b82621c0831885364e6c988d103aa22726c9c1cb039e2262474c8e91412075454a4d8b89f635e26c4c1d903a22822474c1cb039e27c2388c3930e21233646688e89b0b20e41c487949b07147c93e401f803e005406d4b8f8af215ec2bb8b8e9afb15042a584aa9af3020c2134d758c2e17123f4c71310fa0eac3f483d29ae316a42134d6f86da0d8c1794d6783ca359a6b5c5410a9612924a9c397232d04fe1cf813e914322840ec89529acf07a41304d5d8aaa154c6224d598bce19422f4c09908121d4c2f482f6986717742f082f2827b04f420543b18bbe49b2188c3b118660c424eac5550aa6275209ec39f027a014c0db4d55828627226a8c39f0d9e0bd417981e50ee5353659c86431701032e065802e924305c408d445f88be07440eb8a9491d324840e588e8919b07440eb88cc9a970d8c397445f88be2c7a6a3c577167111a62348d5d15f111a60e881d71545117e0e58ab485cb117c172845f1426075454f445f83b211a2172c1cf08bd0a9e1538b1e85c70b9417142c3858604b408d485380f601f44294d438962431a06bc0cf01ad34fe497900d121d2c66066810a854f2c641538b169a7b15dc8634d318aee13aa696ca39201a29ca67bc56f061127f6010801502910f962bf815b03890eb622e80d1224d0d8680887c3091d0c3e1d583a9172109f61b1862481c72eec1b083bd13fa038c81990ff056a193c36883bd07360f7c2c58625054231f437681710db23ebc7dc86911f51038e1b083bd01c60d84881858b07ca0ef44fe86250d7e195442a835307c60a946818b29157e2f145ce8bab05760eb4111830f04f9038e1cc80e293fb43f41b0c3611775222e4fe889086c32f9c1b0839b1a5a34c41b0839b1de2222c67b4d398e66123a67bcb29178a2e745d581a919ed34d615a90fe9a63429c1b04d2d819a0ad40db90ff06de097c3e9c26500aa3f8a1b0cbbb157e0d847ec87d286c32f9c1b082b50566222c6818b29173a2eac5e28cf78b02197c15d8715111a3d9a1b0cbbb1a060d8419688550ef60f8c1cc82a505662f9c5948b9d17560edc2c08cf70e6622342474d2b9676071c521436186c2349e1a483e286c32f9c15a82b310aa0d1c1b04855957e1f4e51981c716510d865ce8bab0c7e2152187c38d0aca18fc3ee90bb10f60b6416a427d8552088c1c681a9075a0aec1b0827d0fa607041874d1d891e439c2a14d19a1ce1c4a108c16704220c9a38ec63f04711b6638e86d89a2b15bc0de4a05a12619e4845471d940a1c72688cbc517760cbc5e74d0d81a604cc0db42cd859a0e02681c1a703522aa2104c571026608223f5c7eb0435323635d8f5e96c7056c63148558e662d8c67d905e81b30e8406c4237871608dc16c82d110a913661dc8c8c841303540dc41e383c613641044d0187121c4a354c6130d511c56111838b0eb1) (q (ReplayFast.packedGroup 6 0x3562028c00b1c3e377c71a805103fa17ac71f81f11c72382c2e683e71b52009c3858e43033e1b9c720419f890e1a842f9884b033e2e6c4a286391081067e31d864312b22102037c0f5094d017e302866f0522129a01dc7090bce094c328400b801636a4384803b19d6384a01dc00b1c1600ec3438e0e808718146b5403b8016382c01386750d1e385c6e486050c3e00ec6d3400b9b52009c384870703ca067c00585e1008611cc02f8bd28087002c0cf86f519b638fa005c19f001604746d485390a8e010c2f584e500de1a1c71f84cd0c7a2f72037ce351c9e11cc2668bdc8087067c2e8800b008636a41f480270e121c1c38281e500de38d4239895d12b22f841ff86350b8a1fbc33a85ef2186392c42091870c1a36cc72986c10f0901be0cf8687033e174401382e90a92344c037803e85d3067c3448dd084af0f740ba8e42833f36a4384819f037f33ac71c419f801636a424d82e904ae06fc0cf85d5099a0f3472387bb0d9106fe08e836b0a7202bc23a81bf17ba2ae426681270246393c5da8a2d06a2181a12bc00b1b520ba401384cb1b7e095c0cf42e9804e0dac1b987050bd61be437986f5095a132c35a8dfb1a36399c2a482e91bb51ad6013870906d60dcc38281f10ca2341c692825305d23412256c0270e120dac1b987051c8e37dc72a865104a60ba46ea449b9b52009c43b80270a2e144c25a8bd88277461c6b5406fa1ee21346df400b9b52009c037886b001611d443b400b90d624ac0378da9004e2e6409d84c9004e12b40f88d170bea002c24d44ad97a2391a0cfce5f03e2348a09dc4c91ede015420986b502762f1c256819f0d9207c42ea8e5e895b211c013854106e61c141bc854708aa3c045ed8a2b0dd614041928bd7177e12b43618d7e8d93009c0cf81f10d9233a25e3c027173311cc43b486b92563dbc03784c91b52009c71f85d510d638d42f08cdd1c7221dc23c8d130a9237445e38ce10d93019401c86c9223921ae0378da9004e0f3471c886b1ba22f5468980ff17312f5623c88778a2e2f4a435c3cd10ed01be4958da9004e01bc5ea8ce100ca00e467c8e3510d636fa67ccf6f1c7e337466d8e3899bb1784384864880bf257402f4cdb8e161bec7214b999b52104c013854904a2178422b8bd30c862e625eac06f17aa374466d80ff1a25336e0378da912560f3471c8f6f1c7e17540138479007e2f4c87b884d08aa36fc71a4bd59b522f1e1e6802710ee38d422a82de90ef1a2471c403f807e37a21e6c70919d50ba61ee83cd02ea146c5e3406f925636a43848bd508e611d403785e105d219243ddc5e1004e1c2438381e51a3615246ed87bb0b8a182c3028db7102a396a3ddc45512ad0ba602a8edd0bc2009c384870703ca067c0f88ce9007221dc72d86050b8a00b44ab80cd0a3e050a0cfc5e10e12192468d406f80de009c16f406f88e611d40cf80550826115c0ce82e90f76452466d8cfd00de126a66dc1f101fe391c663c6951bb5126e24d8d168f773dbc02a853919b616bc18481fc85d314e4663419f884a0ba42f387bb1a36067c066814497ab24ac6d4853917ba2f54174819f198f1eec184814497ab24ac6d4895d004e2f4c7b7805508261c2438381e5198e1ac45da851b0a3e2f7c51681d5157233745ea845699bb257466dc36b0a72025c6a880bd0379331e4958da91ede1c243038e4f0d0e33ac72f46079bfe2574384870706e60de40f285e10b8a182c30383231b7a39cc1828bc097ab178402f492b9b52354c6638bd512562f740138bd30e0a1be46b086b1176a1bfc28d834f02ea358a5eacd531b5214e42a384e50bd61bd45ea8d56998f11cc23a8d5b03e233e25eac7090d0e19246ad492b9b52354c4958bd50de61bd46b186911aad2f566a98413004e1c24383836b06f207946b082f517aa07fc00e804b00a21714663845719f2336c3028d5e92570dac29c83790a8e179c2f5892b1ab63584272847317ba1ac45da4bd18bea002c24d417582ea2f425eacbd50d622eca5e8ccdd17a1378627483071785337639a8bce98630c8c8aa486580e220d230fc7090e0a0a34432442580aa3c1202fc61f0b89009e214802700be02642128c31086610bc7054c3199c210ac66c4425804e10a402f8099084a337470384391c3d017e6188da90eae10a47b2922100bd36a62a58539092607c4248405f86d60de435d805e986330c401384251adb339471184331c69314e6f08cdd085a3362618c425004e184e8b68ce1086a387a013c02700e61504212854b094d17263548098804f012c21284290142009c1f785af03fe10a41b583791b9e30c437a81f99c46383c2158e34804f10a402580a106d60de46d484290096172401380a106d60de40f2928d0342184c7f5893903f1184e02584290142152c1be85c903424a34384836b0a720de4056849301fa35b453f892b0c9209922e4c04b08520de42a381e518a51096214837d0a960de42a381e507e21724309804b00f2109407f80fd015a314e629802e9adb0df41b581f903fe179c1324c53a3ca4a3408d4425885210942e4861318a6012c03c80a106e60de46f191e5034225b46b64de388521724309804b00f202841b583791b531d5c8fd8c3098a7377c62945c9884a377c21485c918a7383c04c86a91383377c4e046a98a9614e40528da9092d1726212843d1c16) (ReplayFast.packedGroup 6 0x14602885b70b7a19bc2d783f107e60fbc07a82e70926082c24840518b6e16f433783f107e601442c1806e84af002c130405180a2259c2db85bd0cde03d412b827707760acc87f82df1b26175604f810884ef259c16f851f1141095e2de85b70cde01444b3874d0dfe0eec15982df059a147c6c940518516259c25b82770c2a1d342ea84290b7a16bc32483f1004a00741f786e70dfe0144837906320e602848f2851104ae3e52028c5d5085216f42db866f0c3e0fc482885af004a007405091e5251a03d480985111f423d3478b81ff00260704028461f8baa10a42de85af0c92009400e842d211e422c05091e50a223e9c12bc4e904ad18561f883ef20ea421421690908b83314c6e245738af215ec4a142cd87360f6a14ac96702ef05dc4508177005a1d1c1de82950e0a16f42e080292206364c0d5839b21fe0f7c15a834f04660b320bbc1770a3e146428882df0ae617ac2f784b70aaa1cfc31e8607126e24cc49285771b0a4512303c5550af607442c990c7136e20e44bb887d03260cdc4ca45ef9366074449745eb877a17aa2b9c1770a321c142c6803b077a1d1c1a983df06d215cc94441778a3e14642c685bd0b6e16bc0168025003a17041f7849900760ef43a38fd906a631ec0a48621056a1af4381864b0dae365c0bb45d587e20fbc2ea846f085a17b621a8eb28bd71d1c63e45d587e20fbc83181c320fd1746406883a8b9b1d0c3e045cb8d623d522cec59d0b2112662de85af07e60fbc2b880cf09320c2432545c9819e04fa2cfccff21ce2c122a4c3410fb5129e1cb84a68a8b15c480044cb8a8618f4441880d08fd039e16083c101cd131e1cb834d18f60f8c1b682b5139112b61c790dd066d129e160834105e9126e1ee892503a62272243c4b5139511e62de85af07e60fbc248849304aa192a221c3c1098d0ffe89e859287bb0f7445c81c711d90f760e681c911310f3648188d111f61c8c4734357835615ac052431f8f2e192a175c63d0c7e25fa174c36f07b50a464d983f9136d0a2e39f873313d909de21485af0b6e188212bc63d13b1094e2b48356849f160c2cf41f58b06153a0e1c43b10bd06962b28c3f19fd067e406847a8277165c2ca90da81730e5c1f040a58e0a161486d4061824a048455d405f976e2ac40918a2480b30e4c31f85570e25014616b8b1a8083010419f403f88be34a201dc1c30349009e3148cd70c91002e028803b1c6a00ec0058e3f0b96009a005c03f0076002c1b583730e0a136c7b2862f0de6146c3548256804f00fc01d800b1b8e17bc3ab85ed004e0dac1bc86af05ea374c26e8e1f22c6338403291b4807f00ec00585ed07de1c24383803f230e016471e86711c7219f40528dd080b3002c6e3803f0c16016201fc03b0016371c02f803f1c69017e377803b001639043ab82eb1c7e1a846d782cf004e172c05c884d1096467435984c91eca110c74e8e1e80b338d401dc00b0eae09dc02c836b06f200ec02f845123f6137404c85c905ea0684050807301a2041a02fc00b0bda458c01d40438d86000a01dc03b0086002c6e3805f1382388c6e686050d0638aa02fc03b0086017c34a8dcc80bf002c6e3860f0c2900ee021803b0016172405284431c4d010e005804308261c2400583ef0e0e17b409d800b1b8e017c6698ded0d0633943028cec80bf00ec01380610d2a1a0c0cf8e5b1b7607c42a2805e833f002c6e380270c0a391c6d981f10a8a345a030c03b0016371c2f780271bb607c41278d0480bf341440a8d1e80a3002c01f8dc680871aa431785170b9100fe6ef80428077002c01d803f0d52145c317403f8d0e002c01d844f00c100ee005854b0c66026413b853901a2125a005c00b00be33d40428253001600ec6ef803f00a201863478dd480bf00ec0058ddf00be00fc01380511c1e36cc01c85d108e6018c55b405180761a1c01f403b8016377c1f8805f004e1c2438381e5033e384c72380390076396c30785c50bd6397c0288db70bee018c0fa4051833e002c01d8e5b1bbe391c01f808510e6331a01dc19f00160df41b98655007636dc67a905d033e002c01d8db719ea1954128403b833e00fc01d8e1308ea346c0058ddf1c8e017c01c802718c219f469d80fb1bb500ee0058da906fa0dcc0f280511c260a442f3803b0caa35d46e4829b0516369a028c00b1bbe36a402883cd1c8d014602f8039007e36a48a787f721ee1ddc42683cd0b9a009c02880b91b6d0146005805f004e07946ba85eb1cbe121c00186ef063e01446fd400b80be021c01f8da90016009c703806108ae0ba471381f116f6343a174c00b1c0e018401f805f010e115c6d4802708e62f4a030c00b007e067c713868b0df638c202fc00b00c2377c02f8dcd007e36a434783cd1c4d017e030800b1bbe00fc6d487090a961504382803b1c4e19d402f8e2a80c300fc00580611c46067c3438e26833f36a41e640619b5201840cf83cd19d10a461f887090e0e07947098e170bce183c2e2428b84ea2e9a030c061033f009c0cf425390e609461458d7c837f0684050419f88960b7a030c03f0d0e3392028c0611af500fe3848da9037e002c70f8ddf1c6a067c0058e1f1bbe38d40288e0b0b9a009c38487050c1e1a243378dd104a20a346898daf199200fa0cfc6711c7901467058da900a2344c0cf8e3908f218fc5cd419f8e12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39d4370820d15ee3952042c05d0016367c0ab8cf3006e1c243838085042a38c4087831308e23952189ce030016367c0ab836b06f217742ef8c331cea377416c8bb281130dcc1bc832301020c9202ece0302ae33cc2a0854700ba02140408e311b0206140448e770a023782044c0851c6233cc0058d9f0dd6028c72a405d80ba39dc044818f89f238c2044cdc30c06017473b8e030016367c0ab8cf3006e1c1c38286e31cea3bbc3d490c306263bd46c0807b09fa350436e827f0c1a39c202ecdc300ba380c0058d9f02ae33cc01b830501221edc88a8eef1cea02240418e31031e486a044ce030016367c0ab8cf3006e370c02e80910f7a479c6c081850111063e9088ddc82af380c1be837306f2055c6f3818f00e601dc03a8d410532370c6c0832104e632520c7ce03031e0fbc0058d9f05b21bd473a43ef831e002c1b5853906f2151c37a8e7505e64a344198d631c36139493a420d8016367c16c86e31ce9063e72a8157031d081630b8d8a831f379c34a8e4282af380c0058d9f06e60de40ab82051caa173c0c78e770be61874426884b222a430c8a68d63230a370c191886523ea38c46e58d80831f390c0c78dc323c219ec738418f8016367c2e785f70c3a21344259115218645347768d631b02044403a8269031e0834718420582ae08146e18e0305220a7e3758e7685230dcc1bc86bf1861081607f82050521055e7218e030a960dcc29c8379053e0fbc70d842b1c62123420081571b020c9473b8e6709220c1c2398bc087df390c14f8e030016367c1b5837306f248848fd910b0dd60bc46d88d81064a39dc1838bae853f395421884371c62386c20091fb0e050a467338e430016367c1be854b06d614e424b8d2504ce11dc11f8c1081bf125c06f910c849f00341df82290582434c3c381af06f62c840178853174900ee01d87f315a2072459d40cb801a03040654061801a031c787405f80c2017a0d9ca09145205de0e489f0827700342f383fc814b00648e9403388d22e0c0198b0a807700ec0e581d1158d00ee54b81d71665007600e8a9703aa282a00ec1cb039e27ca006c24f12ce02940e8800d126e144400e400d814a259c0e8803b027624cc00e849913aa00342bb817712861cf41488593036620e40c9887d066e2462148c00d0076007424c83570bdd029600e851f001a26bc052801d0a3a14644b3803b124a12644d984b10c0d00ee006801d0a3a00ea13bc81d101d04ee28c801c814b007400680a5138e05dc23c40a5801a1c5c00e851d014a259a037c22905620a7a016c4b7004b0ffc247401d803a259c00688a0803b003413b800d027622e4037850d137624940a9802d004a05bc28984290b7a16bc00e83ef0ad61f3c41e8977019e26cc14886510c863e6209dc06f0a2600342de85af005a00741f78277035615ac3e7883d019e19441f883f3039a24cc497813b121d0fce1f788bd1182229409dc3f90c86384c09d907c87e3003413b856b215507762c2863080df003431c88a112cd014629c85410b310036127896702ee003412789670ae60772006c06f049e0144326800d0d69077603782b50d8207743988fd883bb0fc436081dd049e259c33486b30b6e20dc85b86a9091e072c48141dd849e259c334806f07320ad43f0805107e612dc16f809f1056042c0ee80d1039618522dbc24f12ce16dc2c946c1849e1ad64b38d9300de0ad42de85af019a40cc6dc86490b22109413143f181ba01441f884a88cd301bc2de85af0cd11ace489806f049e259c2de85af039e31b44568669819a40cc32486688d53250c24789128cd301bc15a85af003a1644131834d03fd16de127855712cd13861dc84e087bb0d0489240298af2123a006c06f00a216dc00683bb055e08a41ee8668801b00b4012801d00520032326c3bb055e217231ac0cd04bd187e39a900c89c30d0477c4487876a213a1e6c3bd0e510bae07a829c83fb2c0c02c41dd9206237432f83cc80df07f42de85af07e60fbc0ee806e85170e6c3f041fd849e259c0fe828b096e121a145c1fd0b6e16bc31085bd0b5e194417581fd21160fc484083ef20de10b44ab41fd8b5e007430f81fd07de0fc431a85bd0b5e193430f824f05d60a2c840906f21161bfc379905709c24252145c5bd0b5e193414546358df616f42d7864d0c3e093c145c96705d642640bb828a8c3f093c4b38615049e259c0e7851f096a22f230ac4b5125d138616c84e0849f0144127425786fa095a0eec05107e60fc40ee4549886210f4758431f863e192224dc55d0976049440b44798a3a259a148c291135d0f761a3872c86af12c414ac51f05bd094e1cb854883fb07f4002420b8726036e68c8b04814b1cd43a189c680a3036c028820b014a094c1ab851d052a0524479429584a60a540a4892e852b094c0e388bd029312cc31c40a58b7a16bc31986490ad211e401880a481b7014406d8149052906ce2ab8593107221f42f78d3f218e07444bb414986ae0f7206dc051052a18d430f861500a20ef424d85bd0b5e00b400e83ef0052052432591c90ad2036c1758efd1ea641bc0d988f311ee18ee1fc86398a360b7a31ac74700a1187e02881770a26259a30ac61500a1126e028849b0c2b0d5c14a449b80a20a54028826107bb147413bc3dd09362342130c2b507323c2a105c96702ee0142037c64b0921) (ReplayFast.packedGroup 6 0x23fa128c55b07f2120a09dc2290532437c09d825e849b16143a483bd0c490876333866100b9085612682590701084e18383032031029e7c083051ee5013e324864b04aa4432006c0a7009e0032106c73f0e822f3a103c397182507ee36b820681ab101406a849283f312ec2bb84ec83ef0de41b5800b05e21af20cec5690b31063e0b1816701950036006831482c300343674111801a1dca087c00d042503ae00683d8819300342cd40a5801a03aa051c00d0e4d024e00681f6810b0034064406d801a3faa031c00d0a49017600685c4805f00340174041809a01e4223842722c20234206403780ba021401b806305be002c1b583730e0a0de4020809304d2362c27d83230b52372c106828505e21bcc0888baf00da2ef45dc843d0d863902049c6f300820dcc1bc832109f2024c6d18dc11b5e359421e8307199e01e4051409380820dcc1bc832109f2024c1068079014635a46ec8e008147002c1bc836b05e60dcc1908baf251a0442049c00b06f20dac1798373064213e405180931ad22ebc08884dd0ea6035c0a2409380160de41b582f31c0235fc04982148147002c1bc836b05e602240d184dd0ea60a142d48d8301ae27f2049c00b1c02367416c8e72811301e428c8d830b524582020c61900160dcc1bc80930c2607e402691fb0dce0c8c04491e5014605e40ce8161086237bc7178d4f1c5a36346b4804081471b9c309861903f247ec005837906d60bcc309861903f2013429c80a101fe00840de814102c204442188baf1ad238ba044c6130c3207e48fd804d01260df41b5837307b6043c04480a5014201cc051829904e60a9c5d181cd14450296005837906d60bcc29c851d033a42c4088845f177501de37982f280c70b7c0fd8077014a021401b80630c320dcc1bc81f92216063a0fdc085006e018c30940a5810a018c2a58541014a0a340fd4217801a442c02684b8814b021401b8063014a184c16f4205897607be2ae8816814b0dcc042836b07b60de402e870503de1b9c30887f5064a065c8f280a50a1a1d320f7c08500c635aa0dfc04d0815063e2e98325042d05ce873821e82c338fc6f98d730836354a0abc63f0c7a2fe2036ccef19aa0dcc1bc806d199d00de01b86fb00b9044600581111b0e366c16d8d44822345ac16c82dd1a91024630587f4811f05fc52b8a0f02b6298201bc08500ba00dc0058d951bee37541b5837306f20f6c1e586f305e6393c16c8bb080db0c8c0f7406386e60de411e84fb12d900de0058d95010a37dc02e806d19ca00dc0478db300c604440c781611ca602440ab87b682c336cc0058d95006e37dc1348d77030a0c0c36f833f1c9d044602e808500da023c6d98df706e60de41488e53022209a46bb8321239904460428df700ba01b40478db3001636546728063006e4a1c711408f85be023c1b9837912da063a047c2050016365467280371bee388c032818f022205e4047876f02af445477786f31c9d04460c78ce502ae002c1b583790222058478682f300ae13740a34161801636546fb836b06f20bc40b04111801636546fb836b0fda04440b0ca5b1aad055e2e082de80db02140b0806d02e647843ec8157009a07e416f4173801636546fb8db323c60064024804d1aae383c12d87a9218606fc0b984fd1ca602440388dcb1c4506fe6d9837306f20bf4191878504d2388a036c161001636540428df700ba0dac1bc8d77037e0b3c17982f11e1a012470787d90bb201146d9806d03e61ea486180910dbe394a0dfcd7702c2002c6ca80851bee152c1b9853906f206fc16c82d71c9e355c78680491c1e1f641908db3060603f407f8e351a6e345c24981c108ea2d920dfc161010a08748f081be843b35dc6fb837306f20c846d982158606060c52b4161832e02142a082df042a38d40058d951bee152c1b5853906f206741788d5721620b5c0b08d77010e37dc1b9870506f2104c20084411ca60c944028807060e42dc43e8b5118ae2b9c582867519fd08566bb800b1b2a37dc1b5837306f20fdc0fc8401033a394c19282f11aae0c1c16b8b51038203f469b401d803a34ac568420d841a10f421b8cd8841b37ac67041f99b9e07e20dfc1571ad5063e3098d6c82af094467a410f9baa37442188dcc814734cc2188d2e812736cc6d584311b5d0226005837d06d6097c3ba8256810b1bfc02ec08505be017471884311c85017602e80890e023952044c08900ba0b7c721843d19e601e402681be810b021472a408985be386c0428e55086e390a042c70100bb380c0ab8cf3010a022472a805d031e002c6cf85cf006e10d48e0884d222a043a02ec00b1b3e022472a85cf010a0174701815719e639dc2f98093041a38c421a80a3238205e40c2818b109636046b19159022208742d24093811239dc3818e551c06002c6cf815719e6370c04982910f6e10ec88a8e1b229a3c346b1420d810a49fa044c29f010a0174701800b1b3e055c67980370dea39d477787a92186024c8888dc2810b02140448e31047a185c1b983791b161b6a044c00d010a079c38487070112395430583130b89043e10681f28113002c6cf815719e6380c0c680a2810b0bf4701800b1b3e055c679803706e60de46e18323064209a4087405d9c06002c6cf815719e600dc1b9837900ba0bf404480851b860c84041810f9c621e143db91151dde)) (q (ReplayFast.packedGroup 6 0x6c017403587860f0410c402b876a4302011c0cf0215006e03b801b12a224140e6802b113d006e00d8023073200d203bc01b051e0c0c01180cd003607a40f29279004501061cf80d680570a9c83d8212803716fc2d8802b0036192c15a81428037006c015873103d601041338274808300ac00d81eb0e6201da00dc04100561cc42d8801b23564722020c04100561cc41ae83132016050c12a853b0522099e1cb826686bb01040158731028609d41cb82a704cf1cfc07141438e62099c0f590a1028509d601582b506ba0024148827484ab1cfc39989e883d71cfc3a089bc8083010415a802b04ce1d0412a40418b7e16c4325402b83d600ac02090a1051d0f563e288831a010a3e4a8890503a2258a020c04103d700ac15282b3056a251c4a589050726088c03b895b0a8621ec44190b70f8a2c1c4178969016e0fbc4694077862640cc181402b80ee00aa0f3c0cf08c501de03b82a50b7e16c415982b507ae0f5481989471296192c1fe88d30c7e0e4c111841719fe02bc8e24077851e00ac15982b507ae256c4a3835d120a252c1c98543001221ec14890b7160e25a2015c04100ee1c140f3802b0809079e020807703ce0ada03bc1eb03ca106c1cf86ff00ed079e07a81e688370a9c3a6440d872640343218f3483cf079c0f483c310c510160d583a121c10ff629c853b21c10fce2ab8b03066d0fbe0d5839b05210f762af812709a50f6625f886686fb190c41641a58c7a0fe40d241b383660df454a81d3163d0df60e381cd1569043e1a2810e85c3064c170414382860a9a0fbc70703ed0856005821486bf14dc8e440d58ae203520e1c43703850d6e1988c0085e30aa417840298e7200a219cc3b907b90c8622a918481cf0d14073427f8b021ab2051c36f014507ee3a281fa847f17845bc40598e7e016211bc23f046d043613f810c86170d6c1af410f877e043a178c3930d99024e1a28092827b0be409e42e380160b8a16ec35119190b661a48c9081470df405141af811a0ce40d781ad0846032c017840722ad0a861de874705410a460f481eb0e0a0ef41c0428f8b7e16c4324427d874218d213ac73312d109c61de91a284cf1d0416e40358b7e16c40f481e504be00d46b342558e7e26f415387cf0285083e15d8b62809f42d4329402b87aa0d8c0f481e50056099c06680419b5a084c4a8402b84aa00ac2df85b9051e0dcc1b885b109520cf40818041009d00ae2df85b9051e0f541b9837106c603ec0f481e504ce083c01588d2841f16fc2d887970c9102ee4458b04805706c42df85b10c922334107845d0056170c88785830176129426b84f30911053e39a821a82871d142c2851d028609f40a74143803600ac0f2851d0a26050c138414f8522006c01581eb03ca144c37c814e84e31bbc37182f68427147446981d3113d05b615d8888814f155c2e640318af21c82011c02300620eec4a382a91295008e01883b904e20d8c0f581e5069e0bcc178802304ea079c05386df07c5008e011802b02da3bcc09a8302814f0b6410980a71ef1084e185821320290b6681282131f0109c64a38031077a25a401883bb129609d44828271129909d601883b9129d09c613881a9071e00c41d182bb04461f9444383210aae1cd43884271864200c41de82d907b209c47ec81cf119109c61ec82d9064200c41388fd90776073c454427186421cd41ec857b05b2155c01883b90746008c01583ef0e3e2c141f98fd902da09c40e788b284e30e3c0f382bb04e2406c1858f8284e306a40f381e504ea09c47e38f770fca054444388a304761c4a1f9c3d905b20fcc19043ef87b20b6419083ef07e73f640e788ae87df223443e803107720fbc4b8861f1fb2268c459903303aa238a1f7c88d035200c41d182bb0e2a3f640e788a287b30c8401883bb07720ef448a893f123615e439a8911127e242c2df85b90b62192c33783d90cbe18fc72b42d980620eec1de85bf0b7216c4392864b05b2242c49f83f312210b6601887310642155c1dd83bd0af60fbc4c2896f12d60e3c247888d10fa1c4c2a1897b2066072c16c43ef8b7e16c432585b900621c9419083bb077a0fbc4cf898907e718fc88043ef872615ec0d4873100620eec1dc83bd07461ac41f983ef131a269c15d848687e70e4c4d58991057601641f8c22322bd0fbe2df85b10c9616e4018872507760ee41f7863f2202262a1f7c57b035200c439883bb07b2016443d90b70436141c4c743d985760de61c9848686430a9c4b1403180620d4c19082a712c6227c0e78904806300c41b583da86bb18fc31e897a864300c41b58315869e0f6a181c30311a500c6018863f128d00c601890e1072e0e6c46982a70607258c0e58904854f16c400d802b0b86147428986bd028e0c0c28d926d113e0c54153894c862b144c4af42a7824a0c544aa82a70872172a153c5b9004607942868427054d0c563588f48862715a48e443038036008c28d80a0848b220c44387c50ed609141ae83d285bb1ccc4e142d98c7e235a153ce811cfe39ec2168e850e021bd473e82d91d110a7e14f82a71e9a10e47a042a7885e10cc7a1429f9d0239fc2158e828523006c01581eb03ca0bcc17886bb02850a3603d808305cd09ce1398e911f12062c791427384e63a0c0c28f3884e705fc0be8ea684b7161c20e865284b315743da42578ab6) (ReplayFast.packedGroup 6 0xe7c1a28469029a07e4412831909a2133c08e86af1fbd11a613b88c509c20df645b81d1113508d613b88c5046a22c41c7857707da0fac44d81a9076e1efc27e8893110a20dc39087130cea164a147c47302a6233c2348473051e054c23e81530e7e40cc498892d0ade33dc878890d015e0f9c25a837c88fb07644914473851e11a423e847307d20fb42bb84ed104a1f8c0ec83e707d624c4491856f0aae40cc67b90f1125a243405784878c86120a23ec8cf08e715dc0d4855707dd11a613b88fd127606a40e6857f02a626fc1cd827701ae12fc4ed443f8ac2276a20dc0791ae24582202c07921690c6e2a983e707da36e408e873509a20c6c2c9428f851e09dc1f383eb1276233c2bb81d90aa6248c819892d080a106c31e847a883709dc25a893a880b0f9c1f683e91016203c411881d09da05ec2684277880a143426e847308fa09dc4f388f9049a0ef421f427788fa11cc26e8469080a121c20d89010ad61e3478980af023a12441f383ed07d609da20dc4dd080a09341de841b087f1bbc820441b880a11a412686bf08fa1374243851b07ce0fb41f483eb11de157418988f10c7a11ec20d880b101e1ac44118809103a2384278843f09a23d6c0be889688fb11f4286896088fb11cc23e857f092e126425381531195129e202847308fa125c2bf849902b626b41dc814d090e157c0d384dd068e1dec1b284e506491266243855f034e0fba24bc57f090e157c0d3840509ca093223ec4870abe11cc26e8469080a0f9c1f683e907d611f44a0824d0d7e0c4c496863d08f6106c40586b11046245c2788f5b02aa226a23ec473080a250448e8585198511ce202848707ce0fb424b857d08e6069c2af84fd103211f413384d1099e1b0c08e81270d5e2474253891688fb146c16f8473092e15f4243855f034e071c27e8819100a06c4234840507ce0fb41f4843f08f2099c2688087029a056c35f811d0a4a0d4c0d1447389ba0c4c24c84970afa1374243847311e215ac275892d051e22ea239c499080a121c1f383ed08e606a423e880f103a233c2b590071e2511f6234840507ce0fac23e80af0f1a233a239c4970afa11a4239449989ba126224bc4dd090e143424b88f9097215042ad853a8a831434202893503521e3405784dd08d20f9c1f683eb0fbe203423e853b8626275a24bc497034e1374234850d062611cc4eb44978a1a125a26ec74b080911a6202874b08d212662a891c888d310143a5850d0a3611a44e6853b13a21374286851b139a15f42b588ef0a3a126229dc50d0a3611a44e68405049a42cc35f856b11de069c133857f125111a623491c889d7101424383e707da0fa4789839b023a1dec27544dd8b3215d4202848707ce0fb41f4851d09321374789839b023a3cc4275c4d11032208c27e84eb03521b0c48e44dd919e225c0d484dc8933101424381a70932099c1f783b906923cc435f814d198912661f383ed07d6069c2988267103a1b0c2688123116911a624c84688a4b10142438897116a049c27088b089cb1afc13344698ad213942b58469080a12cc4ee824d0d7e099c2bf892c89cb143425989d6893315ac234850d0932121c28683e707da0fac298881d09a2139429288f9119e14740a988968a4b121c1f683e707d614c440e84cf0d5e134408e84050246049c29282670d86147445884a711691496286851d11851396243850d08f223e428e81231185101620284e50a3a22da27ec3ed07d615f43ea44f98aba1342272c4051246121c2868405051e26e226ec15307dd124618989dc84cf0fb41f48266890f1014243849109ba144c47a44dd8e96428225fc56107dd12e628684998afa125e2c089348923147428988bf038e24c2243c513136911e62be83ee84ef156c23e827709a111ce1f383ed07d61584239447793a606ec45d44738c7a29a2234c1a70352233a1f7c3ed07d20fba231c7310625108e3988036880b1474202847308c611a2202c423117615a480188cb08e6225c28988bf0abe108c45d85690a1a230c0d383e707da0fa41f5857d0e7614c43df8405103a1d9444988b509a213b427588132392049c0a686bf11561bfc76f88b088e7108c1f684731176151406b811d073e22c428988bf0e8207ba239c51308e607344984473884611cc0e6892c88e7035c1cf855d039a245c3a0847187ce0fb419b86b122cd099e1338ee888d3074c46744638392073444b440b8816102400a8d7088831fc4268442382920ff220dc3e707da0fac2ad847b04ee133a1fec3e707d60ff2202c3ed07d615f4783821a87fb0e242b0863d0e8230fc2a143ef84ce209427643d7a01a190c1e6c883101a120a147c57f03520fb41f58259104a0a3a1aec3e707da0fac2b087d5101618f42414303813e040a153c63d19fd0a4677f8530851f0fb41f4815309d909d61cb918884cf0fac1f687b484ab01fc42b424f8e662c0210ec387112905062bc857b1715030e0178141028e030c68a421987860ac442e42178e8e0f320eec74503b9084e2c18622835f1fec0f9401b803606ba006c01b0019063e00d818e83d7006c10e41e98036085a0f2c01b049d018600d80608197006c06541438036206a088c01b0221043e00d810e81d7006c07540c980360322049c01b0125021600d808480ef006c484406d803601b2031c01b00c5017600d805c805f))) (q (q (ReplayFast.packedGroup 6 0x1c91d43e9800e1d721f3c0070d890f5e26b8866879b10447ee910e85ab157435882d486fb0cf48e4435d8ea629ba164c39b1f8108561de8747215d04ee86f825f02760b2410a43598ad642ca1a3c39b1f6d0c6e3a38fd885230d3c166428f8032122213bc74b0625099e3a2910284b70abc0efc34f12a504de1c487410556450a003c007026e072c483416788ba100a0a6c0b7202103562b881ab08ba161c12d80d50a9e03bc07984c3005d04de13b89648253027c0854011844600aa003c14d02ce099c00380110252077c2a285570e6a15e41f683eb026e06a40e887d510f60a3c1c183a107361c4c4ba864313610a3e39a81370aae0fac1f6857903521ed44468b050caa1f5441b859310f6151485881b70a6e0334147805912f90a3e30f84b1105625e209bc5450aae1cd414781b7015e033409b83d6851f15141cd839f068e245c234893083bf15e40ef811d05220a3c284837c852311e40d4851111350a3e4da81d11261077e08e85570e6a15e41f683eb206604dc0d487d508f220dc81084768253004409481cf026f155c1f383eb206604dc0ef8db8826f40cc2ab83e707d604dc0efc0af019a24b44868643079a187a09bd033125a43c42b7811d0e6a15e41f48931063611c423c84b1103a0d6416f8881083a20046854129839e11f2008c7350022266c23489df126a07440e789b90376230a008c5790e6a00444eb855707da0fac49a81a9039e1f54461887b0326187c4c040118022230c81981d913710046438899b08d214644ef400784ce059c13b8473118a001c4df82770e6e0fbc4ed843f002204a425c879113c104a613b80af019a0ff4148401184ee04d409b835c800f09dc0b3826708e623140088007078a06ec49d89e1035216040ef90330f4611043c5828f025111ce13b8487137e11cc4c1893b04ee0f9c1f683eb0352160481989db087e190c3ea880b090602bc8788db90ade0474220447384ee121c4df8797127606a42c08cf7019a4224220c27707ce0fb41f589e108e61102243c277039a24ea23cc3ed07d615743f8847187ce0fb427c43fd8c86260a1a3c56f0aae33dc0dc80af07ad099e0b3814d04ee099c1a383fd13ca0a844df43fd87fa26e42f588c3039e24d21fec2a10aae0fb41f5873f124606a42bd87d5106e21ec2c98059096a25d43cb89b0868f09dc1a389e508e2276c1fe84b30a1e273a238c27712761d041f781cd11890fbe13b815910e20d764f0846913390d1e1a384b507f90d1e0e887430aae24d44968507126211c4020891684cf05340b389e704ce277413b89eb0aae0f9c1f683eb068e27144a081a90af61f7c298880d103a0d748788db90ade047426889e286bb09dc4f5855707ce0fac05780cd0906190c4c3434784ee27ac28881d91195099e13b89eb02ce40cc4e281d11281067e0cf881e82cf059c13b873f11f9059e13b88fd0aae059a11ac65501ea1dfa0b3c27711fa08d42bc83ed07d6059c47588cf03520edc3df87d5112622140e788370e42225c2c9826711b6404c470838f0cea1c4a133c277005223f211ac14d11f224040b382a111d5059e467827703a223f20a6c167119e059c24388eb06ba09dc47e8577046a06a41a3890109fa11e4133835310f605340ad86bf11ca0ee4192836504ee23f43f082b500b223621a3c167090e23ac1de81a906ba09dc47e8577046a0fbc0a6815b11ca0d1c13386bf064a0d943a3877a87df059c1ae827711fa15dc1f7448782ce09dc47e81d102ce233a1aec16704ee155c47e429187ce0fac1e68d0082cf0a4411a835d0376441c3c88167087f09dc2ab843e82cf02bc13b83e707da0fac0b389db1276260c0d4857f0c861f54405848282cf02bc1f683eb0aee129c0d481d10faa202c24c406182c6059c030435d846a0a441ae848688e709dc23989e10ab6276a243c4870aa2148c293855721961242243c48704ee24ec09a811d092e1d0c39a89230bd62502243c93104ee121c49d44b984ee0f9c1f68c65036e26741d086b11306133c8b2832a890f121c2538c651246245c3a18468894f02bc06683d787ce0fac491890d125a1d0c1eb448787ce0fb41f483eb1e2636e429980af019a243449686430906202c4068823110634c430f86bf195e25021aec23505220d72239c5530aaa274a1aec57f035209dc1f383ed07d60d74865813518ca064c2a880af018e1f5413383ef101621ec35f814d02b611cc24c81d11306121c4ed449987ce0fac4ba8487136111ce27084c7134a1df44b9435d8afe06a41f383ed07d612442ab84730faa0fbc1cd881910f6056c24c84d1051e04744cb81b7015e0d7224cc39b02f2266423b838f13521dec3988542892309dc4f0828f13390a4611a82770ae2056481990cb0a8a124449d829113c226740d4828e8923047424889230e86125e1f6893103de245a248c57708e706a40e889b5051e264a234c55d08e10a4613b857f12750a3e1f383ed07d615743588290846b09dc14788c5112e155c13b88c50aee0fb41f483eb046a1afc2398d30846b09dc46283e907da08d469888250aee0fac234423584ee231439f8235116a09dc462857707da0fa424884ed02b6226a11ac235119609dc462889b03a222dc1cd8ce289230fb41f58473904a11a63da81a9113508d613b88c507ce0fb41f486c3116a08d445f84711162) (ReplayFast.packedGroup 6 0x2d9410d835b02aa1b0c4478b570eca0be486c8b7e8a6f0e6c2968b3500b221ec85b80290a6e2d1a037c73f00dd16fe1cd8ef08b7b44ac221875f01cd14be1cb8f30868f05540a98b6080df076403740c386821a9a037c025039e030c0378b710aee12d42e1406f80de0854012806f068e15dc0e7852f0b6712d469e452f8aaa16f45974347842a073c59c852f0c8212d48068881110a207440885550b26120429480af1b72368408e8b8708e2134a061c0c300de009410a83470b6516f625a8b0319bd16ce0e785550a5e15dc25a8b030b65169e1cc8fc0868f0ef415a834689b30e6415a874709b101be0ec806e8aeb0e6c668433989c20ce4040816e8ae70d24396406f8b7a00942b9806f0af2155425a8575039e164c5b081d5907e20da037c57303aa15e42aa84b5039e164c41b90b700522d0c07a806f0b8515d60e78b708ae707540e785730af2155425a85750b2620dc85b802904362d0415790c7166115d60128b268ae7073c0ea852d073615e42aa84b50b2620dc85b80290a6e12d42ba42af855e169a296c39b0ae507960f2883883ab075429641e590fa0a9a0eac025171e14bc1728555039e075425a8593106e20e485b887d03ca00a454c82b30f9a16ce2b785428a6f0acc668452f83aa073c553410581e6025c082452781e617320f2c1cf04362a72049c09306fe079202ac3ab07522e12012c025145a073c5918025804a149c50440258e7e009486681d10a4e00942c6853705ca14bc3a6863d00aa193c84c4055856203341d080550b96437c2d9862901ea0a743fa81008a6f00941dd82b30b7e15ec2c685368b9b025c08445cb8742033415890df0c9217161d08229019a13f22a8c22904f9149e0ec85510187073c58f4055877e06ac1d08229019a0ac4049827d00de06dc005805501e2149c061425184a20b7a09dc0f500df0efc0d583a104520334158813b00dd07961a281e48b87431c59945c1808e02822a8c02507760acc2a885bfa1fe1bfc16645a7856608a42d342af819a0aba2cec65505d5154639f82a1004a16340ea81cf155615e429bc4b50a6e431c00e45379dc21bfc396452d83aa073c5554027896a431a012c0250542009a24bc497142e072c4ff449783aa073c55143a3857614b44634027804e125c1d18a4d039e2d1a24bc0270aa10e8e1d1802714590e8e39a8025004e07540e78aa30af200a4446889310fa20442ab8059166a164c29b84f0804f0e8c0138a55039e2d3a013c3a3092e1ce425a8579004e431c51b4027892e0e8c0128a0d039627d439c84b50af233dc527802707e6291a24bc3a3039e1ce425a8579092e15d68638b2c892f073c1d1802503aa2a641cd8739056a33dc6688b49168205b40138b3e87471cfc24b83a3096a287c2bd8575218e29122bac497074612d450f857b004a23a467b8a8f004e0fcc53243a38e6a125c25a80290cbe22443b383a3144215e401488931022125c474802519ee14dc16f84670972009c1c78a5e8a6f10741cd82b5061203340858547235a36e404b804901de46c408881ff0a49009e0668db9061214dc15a8851069e167409882cd004e0dbc7f48575005d125e24b85bc8903155440887e7090116f60e78b2a892f1cd42bc8555092d16e61ca84668b6f0e3c23345b183aa073c54c45af8af20ffc38d45a78736033413e87d31b7116961cc8573856a33422b7c395071e2a6a298ca8507f22a3a012c0250ade07640e88a1689e312dc5bb44678e663472012c4670049121e3a08486888f1a3c2984275877209d21ecc70707b1106e1d484f085c7111c20d4215872e0852157c72d04520eec157837b07320b8a122c3870489017e0bc805e83cb0e740f2456f804a15bc5394025804a143c25882de8a5f12d453944878c7a340209fc0cd027d0fee8068bfe87cf048c62d43a38c8215ca012cd890049067e2439144804b0b9451481cf16862db42aa873f033e1e0c0128b74833f2db42aa858709ce1b542838b6f0c7a14bc29585290a5a0e8c1d080cd036e04742878b6b07f2067c26843a396da18f438b891f1666193c111900d07260aa42d2800310f6220c32a8659101a1d9c397847b07460fec3ee86a507cd14be2aa90c70b262ccc41c83a1019a1f8c18c81b7023a143c5b583f90a5e13422d2c3930552450a2cdc65508b212aa2bac0f3219d15ce154869a8adf073c5b6448389063e422a9c6290c0a19ba171c2e304bd1546545854b839e2e122a3c41d05cd15062d487608a7740bc298908b0cfa424a298c6770d124232293c1ad0f65149640182628a471cd45a745019fba443227ec2650bce097a27cc6e70a0113c61d583a516d113ae8488671213113960d6894889bb01ec88444cf88ba037a263c6470c8a0172237c6f30dfe0bd20b4c46f038617b4831416582d20592261c5530aaa2dfa25fc6b116fd12e6258914482cb059401744a78e6a287a24cc25f04c6176c3fe41ef8a5207ba0b6c33102d9125e0148491896a0ffa243d13d0051120e0be8f3e88fb008421344798caa084a23bc5ad0f25039632f822301ca21ea239c3a11a1911c65ad86b1170d0f9e1f3865d0be61a72234c3530e5911068e1882e887f00a4873833681a704cc0698db8822b045489143fd8aba3402147c11b005d013e027841883c70a3c9364007800e078a1f7c0070e9d0fb600385a687d7)) (q (ReplayFast.packedGroup 6 0x18f407442879706073464d428380020adc36881790bcd08de11b8bce813b020c0b74097813a025c01740e9841a2f3c5dd8bdf17560e9c1c4833501d10a065e781cd1651089e1138bce81d703d4075829c84cf0ad43f04257858e04bc613425189ca032a11bc33517750846108818d03063a5a108cead03023e3a015c223055200ac06e90bd06c107ce1c88c5e83c31cc407141c1804200546aa41b9880e124a0b5c1cd16b904ce2c08cca81bf162c07a8132811710a404540d58b0e033c0d5845d01aa037a099c66d24b103de19981f281c312cc12b400180022f7a030c343016500065e78b29000201b411b806104520ac4170803e80c31c5c3a681750c9e1b4401f81e120860eac1c48561090e036c620887b0caa42dc10f86bf00c2319407090ca80c30cb46888211050e0efc07a8f1f054607047dc806102d6058c18e80f70606310c01784af026606e211bc0010b020e242338baa845703cc01741f387561faa0f0c2ad173900060008bce81c303ec19e400180da000431e8be71fde2ca43a083a9044e0e242b08c41039203846888193157d03861c48227157e0c2429980e10caa076e8a184b3052903a62b08c4081c30f04673400180022f9a05bc0e12085000600080b7220503861e5905e816f0004373840e816b025401740b385822a02000c0010c9e1b443a0825080032eac398822b0b4201b432786d1046e02cc59d82ab07121cc42b08d01110e1dac8ae88830f8a404417880b7016a076c3d187a5222a1dc40f98eef0b9e1c34259800101c2027c5ec40e19db21bc476940b3973a0aac3988561039206a41c48d01110e1dac8ae88830f8a21ec07487c90446404417887dd015e02d405981e104ce0c0415e82bf05fe000c14182810dca1b7c32e80e107de0fa43d483ed1dde173c84f426798aa31945794237855616841c285611a02220c44387c50ed645741978c0320220bc411b81a916cd08ae87e86d10e6208ac0d885630076072405b8b4d07aa42fa115c7310da2193c03686d700060d2c15b822720460f241e382d10ac2340443d82d7044e099c5fe858b0455099e3e48dd70782088c13387dc85a30f045ce8bab16521e3c16842d795c630b409a839f058211ba168c2ab075206a41c2822305a21f2c42d91bf05060c2c34d869901c242ec25985cf10690b461c288290eb20b4433142678f1e0c2a128c2b7044e410a115c3c1224a3be43af872e827312cc3d8412d825a04e4017422785562eaa08dc22b1fd103a622d86590c6e089c313408f981a02dc57f407382b6193c7dc406d80da1434519406d81d228cc04782b50f9e0e643a5851b0b4a3f3c28983e107c647240b8814506da0dbc29a811b00e601b4079825105cd09861c7839513ed023e04780e914661d2c28d82df0c9e28b431e84b30e664262047c0e91466023c1308a34811f03a4519851b05be1d2c2c190a10a26193c5168a35049a085466182fb0dc61bbc0a284b30c7a415c7d490951ea60b6c0474251867a1014084421d8c86087480642459092403210ec54d110503a6519814d01d1082e1ca857d08cd05363e781b2829328340e489f481d328cc0748a73147a285c1c4863f0e8207244ff856b029229340d487410b06099c07a85130a1a2a2c5438a890b02157425d80db0b3630120a4c63f0a26400c5438a8b0aba04de32f80da81d328cc09b863d01d228e4525814913f602dc1c98a130ac2160c13380f50a2629ec2e98a7501b6403432a88830956203428d845904a1052609b8a4b147218f4327856b21560e4c8068883101a284c2b0858306ba03d428d851301b60b7c53a865509660fe4255845908f503a631e8a33026e15841c48741090e220c44287c50ed203a40a48a0b141a27bc15680b7036a0914121811d065a07b416b80f5141e0bdc35b86b901d60cf437991c88293158431e81c913ea06a43a083890b06099c07a8513140e28042c080db0caa12ac28684590416280a074c63d146604dc32781b10292053450681db01ea1e8428d878105be03a42598f18829b15843a083890c7a06a42c080db0caa053451b80f50b0612ac289850d08b228fc520820b897630120a6c3ab0ac2121c443876b0e820874156838901b6195c32d865510f642dc10f858111061d9c41190a10a36143428986f305be12cc34f90950c36053407a84a91e3228c451784130382447a0a6c6a1114e177452783eb05fa1ac43eb833a82931d041c4863d0c9e0d7209bc1490e66158431e865f026e28e41058a12826f197c31e8561071204dc23380db096615f416f850b143505262fb864f0ac218f40a48a3914f60e4c111900513f602dc80889270f8e1da43f381b50a2629d428d84cd05be12cc23f41498c7a15841c48741090e220c3e28531029a0724503874502924262298c63d06bb15ac28d90030a260b7c29884b3099641bc057835c829b282c0a689ee8bef0aac1548a388be705c47c145ef8e8e16fa2f6c74701c5179e88190cd081e1ba417d86d70c9e1b643ff8f8c8bc3160423345dd94921b0c528407384be042c08384fd1fd2012c0398879084a00bc28589208bb327ec53a812714b1174e399874114f517362b084868b8701bc0e78b228a97152c57681251611152e090812318cd125e037854b00de07640e7849716d914de8738058892f073c03787350af2009424b8b810a6e) (q (ReplayFast.packedGroup 6 0x91c0e281f909de12e411285ff00d504e622f80c1859e0e5c1a783c706760be42bd82cf026a21c46dc90130a3e02cc16f802d015e030410e8c1c818302bc10e80c1183212e42e8813886770e5c167834f06760f1e60982c68677072c2bd833b059e404c059857b069b34e444988110b2612dc14a433b83aa2b4a147c2df00b2087443d80af0f360c0c06e83e4845f06b426081a281e3056c14740ed8e8e16f2060c63d183102b611780ed08c203040564097812e042408580f10195002e00582f2840f0d3c10342e18dea0bda16dc2e105b50c3e54882f685cb30cc36942c780de0364172830f03960b1c4f882e5058e155c10a873f0aee0cec810873f106e42dc409821514690cee81985570e7e0e5c2bb8a8b10262234449887d102201642c98a3d096e0ad406682df0236149c18bc111036d0c3e1638215143e129c409888d112621f4408830f13de0c5c1538a16862f27bc1a7833b19fe0ad406886330b210c3e10a84a70aee40cc2ab9021142d0b9616385770b1a0b9418082f90aae0c3c0e88a7314ea12ec0e882f914ea0e7c39f84b5004e164c51c8839019a0c640db811d0262134408d83f90222324c079809702050c3e1638a0883c31d0c25a81e0858f23a418782152066125a14dc5ad0b521b720dcc5771516009c52240ef8ada117407980ef019606e401741a38e0a162c42240c7877a02e2037c29b00de036459381cf0396031c51881931579031e59381cf03960b1c39f80c7159e155c10a83c6818f0d341cb831718ca031c05e90cb026a0d341cb81a2858f0ecc5208a0320662a2439f82c7042a2a4a1e3c13716250f060b584aa874f088c123438b8af2119a1c2c7c503e5091e80683930c86091a1a1c109020e0254065429b8a220a6a0cfc4b715562a942bc819e86570ad4068810b023602d604d80b4853701bc012903311d1087611182a908820162037c0d906860a6c195838503a201bc0eb8aa70326319459c80af0e860872037c06f14350e1606c834305360cac0e88b8086572dc464c836103520ecc1a881cb15fa0e7c09a819318ca302c05782230726190c123832b0d5e43cc22281ed05721e9a123c87b11061f743e282b90ef2091a1b0c06f14ed0a6e1a1829a86bb15c40f380cf0a010d0e020845e867727bc86a8a0a826f18fc1c98136857b034413141bb8b0e31fa06cc0b3167e074461280d903962b540dd82bd185640cc6148d5d073615ec25a85eb185e1ce42c98837216e086c6118267004e2fa215ec51101b107f606881288167036405981930676072c55740b38e7e0cec0e5857b01662b0c0eac28d052902ce15e82150e7e0cec2bd855706a221c428880b30a3e0b7c1a181fd0aae12dc146859303aa2faa0fec73f189612d40fe4343851a2fca19dc2bd042a0d442918b4f0676064c2d282b515322d042888b4b0436223443e8cff054e18cc7fe8b4686770af410a8b4f0af2148c596828d0a3e2d1215ec2bd0af607440e58ad9032621c45f6802718750c5e1b68a70804f1cfc01342bd9686075c3a18a99032621c42888b2d168e16cc5a5428d8aae016425b8b0283470b3407f8a7103460a340b040d9857a2cfc0e78a4681ab035406c42bd862e0af419d873506b90af618b833b141a15ec1a18025149a29442aa84b5039608544fa8a55218e164c51b88370a5a42dc15e435d842a29521a1c33b141a072c81989f48677170c02085b0863b073c5a14317861e292c0e88a0c861f170c185c58d0603010443042ff855a28da0fec57703fa2fda170c4830316061479442db9d323abc0bf8e8a858f0aa416342d7906e20e485b887d04360fec63942d18d8616ba046c08d0a0a00da163c5790cbe190442c42bd8436292214dc51100490a3e361821b104e122a104c61f21ce053a0f0cb03090d0316104854501ae04ac1b288750189066e2c0815b0d860c42051c0a3053503a604d819b051d00065dd82c703c203a4159800120660ad415e8bf516763084583888d10fa0cdc60d851900390af616381e101d20acc0009033054a0af486a887b216e0b445948b0717cd0b4607482b317550af631f8d0315c62aa458a887f0446160432f82bd0e410b1e2f680e883c3078407442bd84822232140c3ad07b2131a074c0e9179d09061c78240846f1f1444190d482d711742b69127236e44320acc163199903a6074800116ba05640e4879715dd05660b580e916ba00040e48aef019e15c415b823714c6056410480f503ce44341818fdc82d703a4000816b17fa1e5c07482bd16b905ae15280e916ba0ea410683890c7e31042ae816b18d503a61068001007e033c2b880d70a8a0d941b1811d0502344411b80e914660cdc358855d062e22045f2881d097613541fb910c850300fc163830f050103a60748000818b00bc07680c485030004152820d095a0a02074c237007e03a45f142c780020b1c3cb803e858f000406f82b685032f8c0ac828114650afe2b880d482d700041528c410aca2bbc0ac816b14c50af60e48aee853b00fc141c0cf0ae20564104910d0332147c93640e982b228ca000c28300020ad41598b9d17762f7c5d58be70716119c2c08b2880032eec141817500020a9407482b10da22e745e78bdf17ce08dc1c5829c81d303a4000429d8ac21fa2143ceab030e3cf2141c2830e8e038c141c00105060ac4074c2a5050e) (ReplayFast.packedGroup 6 0x15dc2c9402d8a3e00a40e58027005e0ad418d82df02561464016852b0af205040d28b84805b009c01782b507320c6c0608519025600a409c802d10f6221485b88111a7245145a4402d8ab200b40e24139971604e45c240858b1603442b683ad045e066432280ef010a496433381eb05020ddc27a413983ca12e2096c39d05b904ae25a84f081a70ad40fe406380c62c62014c02f004e0e6415a802900c603340db80d3020204ac02cc0bf045500a6014812d059e009c01782b50636016409c857b071e119c5604139955615bc1c54059804e00bc15a831b096a1554096805915ca04e466f4029804e00bc09682cf06a60ad418d814f0052155c1c78ac10cbe036c319859101a22ae20cdc65f057606a4647819b04f21c8a014c2b50aae2a8c555856f01a200a42c887af1119053e013802f056a0e641a983db06e20c6c0968059048e2b5c5728add0aae0e3c2bc80d10252164456d8633051a1c4c56f887b216e02340a78ae0825b2ac4013802f048e2acc013802f056a0d4c1cc83db06da0b7402c806f063604b425a855501b2067c56080f11575067e555865f05a104b602c80d9004e00bc12382b5063604b457a8af101a2155c094802c825b00bc02c80d9033e00bc0138399056a0d4c18d83db06da04b45868aed00de0b740788b08825b009c01782b507320d4c1ed836f06da02fc068832b04ca097c0858107004218cc61c80dd025a01bc1f282f50f3a1abc575419f804e0e6415a8a9b1546438c10a80d106da04a416e819f154101660138469005f0a2c22f802f00b215ec01380cd0326441c1d081b7176204740fc84b507e62f2a0fccc97040a144464c40598516009c22f80cd0326441c1d081b7005e2ec408e8b6d16de12d402c402f88be0a2c0138473019a064c88383a1036e04ac08e81d1005e07e425a8059164907e65bf82050a222e02017c1d1004e2d5c5ac863d0b9a220c442880d102202fc0fc802f05be03cc181426f8f360ecc0d482bb07ca1f74137827b0d350a3e1c48caa851b12dc1f9428b804e1e5c22f41378e6604da133c8e910a908be2b6822e80c3064c03042578736304a0ddc0f30375091e1cc8266826715ec099422585621712110c2b10aa108762ab806c841303646164207859e0b1a037c2cf00dd046e0bc85c2817f02fc08d41ef8e663f0a0d7c5d7035d04e62bc8b02824f03bc1a140a788ba15b411780ef0781009e28c8027024e2cdc2bd806b17f6029c1c78139206630541cd83530bd6304c60e846717e104e60138127166e072c5664127804e049c2bd8139014e0d4c1cd8c13206607bc1048207087e2fba104c027024e15ec09c80a7206607bc2f58c19040f12d41f941ef80d62e5209cc1270396009c09381390af60fcc25b851f159100c60188c1283ab0d9c76d413980d6072c5624127804e049c0539033166a0e6c0358b2f06a617ac6098b3d165a15e42db4127804e01ac5978a97024e08142888b3880b307bc1f9403186ce00c2013c511004d00c607a8eda805b15e401682de804f016401880a70bd62e3c01340c186a6304a018c0a700b2155c09c8031073640cc2f583531972304c09b8c46806301ac05381d52066155c1cd80310bd60d4c65a8c13026e3112018c0a70bd612ec2bd81a9014e40cc060828b17c20edc19b820510f6047485b87d51e2636e401884590a6603ec3d540c1814e0e6c81983531826030461a81371905030607880c1189507562ab839b206617ac1a98c69182604dc06c4139814e0164819806b16ae2dfc5c08577040e0fca015c65f0055016602c851f0af604e202cc06b0a3e075416f80591102207414685290aee2a9c5c3847107b907565ad81e116a9029e0ea80a7172d07560ea8509014e08245e541d583aa029c28f821d1a860b7a10ec5770af62dc2104c1d5201a22144088883101a190c0fc829483ab029c0ea8bc8814f074458b8511014d07e6258855507f212e4295847a814f14640e881d504122e041ab806b03aa082426180a7110620346a68b81170e07e4295847b07f20a520fcc06b03aa0824053888510222e040fc8b86841308242bb8357218d08260ea8b22840f147c27840a7a01a029c25f8b5683f312e414a41d58506117a0e2cb49066e03620b1c16304ad04d631e8c0680d7155c09a81c5004a170c0358a0b143616cc50b41c5826a02cc185413580d604d463288710166147c28882df038a07545c081e18aee0a320eac0af096240343218481110907166a38b3303c22cd209ac45f01670b3c0598207058d025e05680968017002c11040b3842a0b3c809806f016601ac09a857700b221ec85b8d39165504d62bb834d167901ae2bd81cb039e07440358135147227ec020802714e504d62bd81d5026904e614682de826b01ac0e88b9680d7085403540c18af60a34147406b83a2073c2bd81a9059e030409c839f00820be403582c7147229cc53d8a75004a34b41b0887b110212ec07890c70faa207453384ff05820d1407a811d127229fc081406b82720be4060804103a201ac0308511026a302464b8c750412327a09ac139018201ac28880610082074409a857b038a0b5c0788593096a31ca0e2c027193104d65ff80f1181501ae63280af06a204d417c8041073e07442bd81a9181e327465180610a22403463c8ca710f622141d7815b09761e6c4118811074e))))) (q (q (q (ReplayFast.packedGroup 6 0x131404a82cb0b5a026c299910d24da04bc0f44129825a0eb40688129098e14fc0fe419586ca0dd2074c19501d104a6140809b01a20eb409485a903fe0a0c078839904be0d4c1744281875a04520fec0d106f60a0426380d107961252096c3ad03f904a61d680d1021602fc06883ad08ba027c04d80b5025204b47ee82c2825b02fc06883ad020e03cc04d816102590b0e2498535032e0b0a1eac38918810eb614182b5007d04a60688495075a04a41e5cf6505790f1e04a9130878b114c026926c87830dbc62c8124802f005c3b14227802e089a000c017000101b600b806c811f005c04743b3802e1b621d7c0171a210e9e00b8d028717005c3684381802e1ffa1bfc01710fd0dde00b85f886e3005c6444361802e28721abc01714850d3600b8bf48687005c5a6433b802e294a19bc01719790cae00b8c36863b005c5794319802e3152185c01719010c0e00b8c768603005c64542f5802e32ca16ec01717110b5e00b8a8c85ab005c64242d1802e3282167c01718990b1e00b8cbe857f005c60f42b1802e2e32157c01716210a8e00b8cb6852b005c652428d802e3302145c01715510a2600b8b8284f7005c5b34279802e2d72137c01716e5099600b8a7884c3005c64d425b802e2ff212cc01714c5094600b8c6a8467005c637422f802e3172115c01718e108a600b8a6c843b005c601420f802e2cea103c017182d081600b8c0c8403005c60d41f9802e28ca0f5c01717c9079600b8baa83c3005c5ce41d9802e2bfa0ebc0171629075600b8aee83a3005c58741cf802e2f9a0e5c01717c5071600b8bde8373005c62441ad802e2b8a0d2c017189d068e00b8c3c833f005c654419b802e2e420b3c0171975055e00b8c50829f005c6104141955607345034139845233c486f41358ea6015c1e6405d8e0e1c2402e412b87860802092c3630511048603c8426823715ac29e411581a2042a078c0a7002e147469040ef802e2e345c888131699035606a80e3802e2afa06cc0171775035600b8d0881a7005c5fe83371835030631f8b30814f005c5e7408d802e2ca2042c017178a2f9c1228bde80d7005c5e2402f8aba1ac418c887d04b2135423682d4805b18fc09a4029802e32fc2338cb2804b038c00bc01703ae07440ec802913de1cfc01280d706d615140168029002e07640e880a6805b1cfc0128029002e07640e883c50b1a218402085450f2e283c08e802f0059005e01488e900d61cfc0128797002e073c599804116a6151408e80d706d6033c04282bf16e1021639f8029004a08140f080d302ce0b7a00bc73f005200943cb802d1426010452c8545023a035c1b5836707060d8c2b880cf010a005c2ab863f01b6195407a82bf08ba443408182a30182100c20387d8802f01ac39f80250f2e00a406a8085002e1e0c2ab808d039e2ccc29b8d3881ab0c7452540d394ea073c5b7408d9496284c09b8a38810b005c5ba81cf14f500a639f8028804f03d42c381bb08ba0944083401b811a06b41bf80ef0035005e01380170e7e163401483010049009e39f8029004e02140e881d9141d021639f8029004e005c5a981cf14b1009e013801708bd009e04281d103b21cfc0128797004e00a400b8545023a1c1401780a7857e286a017c73f005208140f0802f0a2e0b7a042c0850a0e029a054c2bf0a89029e04286d50b121cfc0128029059e029c2b880cf0356079c054910d10da46dc6a540a7810a1cfc01285710e0a0352042c73f004a033c069858b010a029a069c73f004a00a400b8545023a03040e78b71040a2dba060c73f005e081453b40a9a21a04540d140278e7e009c5054017a12e3fec3a3801680d71cfc06040178e7e009c03583bd0e0a162c85690fd195e198405481ab0736005c1c086ab10da0092054c73f004e23a200bc39b015208cc6d08017036d03068198024816719543fc407580ea05ba039c0d710c101be2ec83e7008704840928afa805f28640e88a74805b282c0e88a38804b00a4012811b1462010c017802d0bde00a4474402d805a072c0178043077a00a4012811b040e01bc52e89f70c7a0e6c3a38f311a6a05c40398a5680df046c0148a2d005e00a4016804300de0ef43a38d350c9e12d431e909880df072c08d89f513fe12d431e8cdf071e21ec44187470ece09bc06940438052009408d8a31005e046c01480b30736030415985bf04ae3344374834f055e193c0378a6514ae055c021406f805e0cb4016811b005243ec08d806e818300a408d821d005a15ec10380c114ba299406c84b507fe2c1a060c02902360874017802d01822934545838f026e066c51e85a514d5030608d8029018206e4014802d071e15ec233811b14450306059802f005a046c01485a519ee03340608db9023a03c41028a8e81e3046c10e857b0922204a059c02d039600a408d821d005e15ec50389ff01e204ac4fb825b016504ae159863d19be0e3c43d80db216e195410d89f901ea075466840f1840e27d4130846681a743f44fc40c194aa29240788a4e80df083c513402f8052046c01681d1145100b6014811b141100a601481cb004e00bc15a839906a60f6c1b7802d01a2099431980d306360304014806f16fa2d142bc8da5091d01be25b8029004e00bc15a839906a60f6c1b7802d01a2099431980c119fe2214408825f0ab20cac00c8fe300de) (ReplayFast.packedGroup 6 0xbcc08e81310d5e441414682a105fd0a3619c86d705190bde3078d78856b0bdc05382f7029a08dc1c2814f018e00041c384c9056a0e0401f81c518ca147c05783cb01c2132a1c2c14d03c10bde11b814f018e00040a68247025e0bdc0f083790aba04dc0b343798ab604dc0e742dd8f8a220c806412f815604bc144828b041e0e1444142b983920d0a059c88d104a1c8405984ec846f053411b863f03c1007631f801c846f0ae4063814f029a08dc13b800105ba1574389887b216e085417fc08d160e073a16ec26b056d0ae6123803f046f0104000414f829a053c1508237048e080428c800105f2099a13bc39507262ab211bc14f0a220fc428883ee829f0fcc0a783f107dd053e0008215048e00041a78397018e05341bf820105f21aec28c83a7046e07b417982b905ba053c13b81d685bb02341d3813306f20072100c20105ba0b1c1c985e1026e0bd481982fe846f08dc556828b03ae0bc43e18b06846f08dc00e43f38a32072a1f7c3ef05ad0fc600082f910c10fbe16881cd05b90fb62a0803087d710a48c742df88760b7a1f4c43905bd0f7621b82de87b710d416f43d988660b7a1e9c43105bd0f1621782de878710b416f437788560b7a1bac43d05bd01be1ec806e84e31d0413840438086176218bc39f062d09262e4824880d301a41ed42bd829a0af213ec14d04f90da62ef83c486cb05ec0c48f88865f15ac537804910790a8628682a0864b0d840e9828a856b04641bb82b5110e1dac07483d2837b0dd40de42ff8aba15940e842a18a220a8215ac5cd018e0e2c1fe82f485430a840ea4277872a0fc486a41d583aa07e20b2c27700d902862fb82fe8063059429d80a1006108de11b82f0814314ec33d86872079008600c802101410a7e2508108841b0b7c15a8857053d031e063820c852300a443040c785221cc419280c700490c9614882f7842a0002148c733039d010e0bc804284eb0d1408782f684b30a5c0fc41bd84520cbc12c416988ae05a416f40e187f20b7a055c0ab0686091c1dd82908157083c055827b05520be416e83930aba039410a819a815714bc39882c10682083c11182a905f20b741cd81ab20660a241c5855d081a40340f688811106030c179881d0f8a203408e86af01c220bc88282df015e0ac420e81bd0a7246b42a380ab04e902a606b836b01510c8e189806c859b147403642b5856a0b347a1843d1e890b3621d84391ea105be0a981511785045e67a83270646020c08b816e852f029c19a80d885272dc40e38afc83ab029c0c7c1cd0119030e1cb80c2811f023c13041739fa61c2c7eb411987120e4c10240b580d2430c1ed40a38786032405140a583023a1a007c2b3016a003a02ec05d014902d63a58d26801f0acc2ba8573016a003c35f80e303c2073c1ca85650c7e1ccc3898173011902d636b800e806340dc33a9038801f0d24159800f006102b63988702801f0acc1f182b3001e0a4c1df82cd18260d941b4836b06460c9414b83dd015a046405a826682b309e40e381d4816b063c0ac80b50201046608380cb023207d62b4845d03e90f763a583dc87cf18fc31e8b9a87bb0efc1598c1307320e0c3988655059a0e2c232808d0cda036c0e74293877e2852007c293001d0ade0a682b687b717f42f843d9830e0604794406f9d1605ec74c404380de010c574437b8ace12f2174c2e909d619d433d90a286eb0ccc19a831886bb05b418e433d8676064c16740e58c7e1ccc0728712862b053487242cb8b0234e2124c24906b9070e1bd8aa303a62db20b4c31502d2070c2a4415f8a36160c37d862106be057a15ace7f1d0610dc742414d85960ad40a68861029a0004173c851073a03340db813100b20dd20a6c2cb056a053207ec0fd05ce101419e43cb89660b7a1dec183031a3a521bdc1cd06f50eb60e68b22874b0734144437586ea040a1bdc1c715f10dd61ce80bf061206dc088807905cd0c560b48315087210ac76043159d6a10cc83242e9a1524294343909a8597147401442c3a0f6010403642a385460814155834c855f0e5c18a42a385520ab40d1428785520782140c6f11add09c631f8393074a0ab41998c4084bf1ccc24d42478566079210fc747039d082e2f182f284130d3c01240b18b5202c20ffc569201507f67d3905502fe3d420c5c1fd1e4e3e340c58e9483fb07f479e817d1d5507f60c2817f1d0d07a631f8aca835b18f431f8b3483270cac0b68208825b01240238db882530a1c0c681891d0d02160f5808503c103a605382ad03c100a6014806383d200040c9803f0053144415a839902520f6c1de8063182603a4014828b06860ac40cd820b051100a615a839902520f6c1de80631826091c074813300520c2c180831d0b720caa014c2b5073204a41ed83bd02660f8c3988063182603a40d681cf03fa087c446887d025a0ad41f18731043e223c3b2815b21b20ad4014839501c500a61cc83db077a146401441fd8d860abc2dc82a2835b055c0d286c3035a06e40ab8173054d04a6094835303d3018c0784165888e14ec3418695213904be14582a7051104b615782a7054504a61a8800081d302fc0968281012a026c05a8129059603a40b2928d195903a622e80bf050202d409484c50e0e03441d6837b025a04bc2a78095059603a42dd85b50506109c8d680f1073209c41ed412f816a)) (q (ReplayFast.packedGroup 6 0x2ad40e3817680ab030410a8177029a000402a8aad153618fc11c80f680ab03040bb814d054a04ac09a81ad02821c5c1d5873700aa15841ea833516350506060812b02ee05343a08141165e126c0f78b2482831d040bb800103de2c942ae849b04e22d7c0fd8b50826b000428d8545019e07bc0008135221d04ae000821101ef144c59240c1803e2c7c10a80c101ee0b043a08a95029a0004152804105f2046c1cf8d8f035a2c9408e80af097615746808881110620743e284d309a21abc17981ed048618ec59a40f789ce05dc0bc81710182053400082a501ee15ac02082f91b1e06b43278b2501fe1574801841b0e820ef41ea40f78712139c0bc8171153a1d04199815501ee3e443a28aaa8183007c15b8345065a05dc0bc814d00020a9428986ff0dde2c94095855d08361d041ea81ad0182010449e8140842b08540e98176842b007c58f4213878a3e82108c177003e0534599871d16a507be289800082ef000428e821102ee007c000851314ea08544fd855f029a28e41c88103142607bc2c1845d026e18fc52580db01ea1eaa055c5690156104410983cc82ef28240bb82158002146c0818733006e07bc2b481ab0a8a033c02b8595099d015e2a280cf00ad084e0588015084e084a108c1ef08c60002102c20506ee0f6475e42059d8e0fa483540398072420c76683c520e107e684583e91da507ce1ee82df1d9507be166800083d307a482b41df829a077a0f4ceab07d2413201cc03920d20f6475c403987d200e20efc1d1035a07240eb41d982f2007c0a680010c9e076405280ff14de06ca0ecc14d03a207340d641d7955a19040f441d1803e053401640a5814a061c0bd8e94814b029479341c1a102362c7d441bd964a071c0e68afa836339940df810a835f007c2d54199818e0e2c32782a32085063e15388830f8a00a40f98204831703c438b810301c6074c13781c704c905ce327838b20850596135824703bd057e82a9049078641420a5c1b1029505760d882668297052c0acc1c70119039615480e4829f40cc066849882970c740a8828a825f07e40ac812f03a2071c592412f818e0d7406381c702da09ea089c5bb02261eb2094d02b205a0f14751410f9da20f14842408f82ca07e202bc5690b320d7c29f90f900ae023a050c5f70142292a081ca3501fb07e43a2832281db44340cc91630215035601b84e481170d8c9314089837a0c0c198822e810f2bec0708af880e30b1435b82e480733b141bb8ecc80271004043400d8072146c03880131f9a00347e8800509461052038c03900263f342258108802702247e58005001a104c0b4808b002601c407c8eea80e300347e8807102ba1052038c00d1fa20ca43f791590bea00e47dd807107d5022e2878038811300e42288e9b0112022c7e4818d03f1022e0068fd1000a1bfc3488fda8113147c01cc00d1fa200e40458fcb000a0f4c1ba8fcd01123a6a045c00d1fa20f740024087847a0c9a032c511081500e60068fd100723a6c1ba8004807300347e8800507ba0f4c7e5814b1f9900360768fcd001a3a6c22a80d5000a0ddc7e58369009a14542818ff90025003600280ed1f9a0f642278fcb007201940438109001a03f404587510ed903f62fd86031faa05747dd40ed8892182437a91330df605cc7ed40d58df6031c7ed400d9d360424085818703023cac0068f6080df0e94036405580aa01bc00082a5176a0354256851317b9035619a82cc80df00041d682c2807b088c32f8b05111a21f441481a9076a0e4c09b824105e220bc3ac870f0aba00f435181ae803f000428d874b029a01bc18991c90a1a193c0d6801f06fa46b412a82e901aa281200fc001029a146c3a5851321420c4c8e4850d01fa03b415991b102be10240b4860f0946109c00f810281db1474036824d042a1bbc0a2812880df00043a5831300dd035633f86910d164272037c0ed025e043c32f814d0002146c3a5851321424724286851d01fa01b403783970a5e0d3c2f483df02e20db40e080d502d242d4108406f80da0514094834902e21ccc03741298c9e0f9c094412f829a193c000851b0e96093415083590a2608548e480fd0a3a01b417d81450dde09cc0c5868b05b5043e000874b2142147403681c7158103b6000850d056603b4000810f14a22d2c3a581c721422b82087c51d000103b6000851d00021d2c1918001056603b408785131751043e159814d17261c745cf40ed80021d2c159814d072e14bc1a7821501da0f7c1b6810f0d762ea45d68ba10e6624f2087c70305361b4a076c001072e05343a5834f07be0db406ac6f505c902ae67d8416811f144c28d8fdc80c30f2c0f7400b8392282a000c001056a023c03080d50015023e11b806d031e002e0a681e1029a08dc1c58001056a053c063855d07261c4c44187c500160184055826b2022023c097813701da059c0f981d68157000415a800b00c2053411b838b018e053c2ae83930e2622143b488830f8a193c15282470346023c0ec81b5048604740f6823104e9002e0a682370716031c0a7855d07261c4c44187c50c9e002400082b505820a940558247034621841df839f13420d14087800a8157099c000814d051a02ac137428d80020e7c0a682370716031c0a7855d07261c4c44187c505e207b41358881103a21ec85b82b5058204dc15b83410186) (ReplayFast.packedGroup 6 0x182c0008033078e0422019c00d06960034001800f0c16031c00080290b1e1754074874d02e644cc821863f018a00ea011c20f043a056c15f400d800602442d182028007000c011800d047e00041a78ef68007000c011800d047e00cc1738860806700a4001400d801a011401986fd004900ce0228033000600341cc802300021cb418a83c101f603e40688553108611342544045801a0004157834f05020f8a019c0031ff60036001829100020e8406687970931001e0c5874c80071bec0008007018e000c3809026800f008c2e3800d0066000404a8fd9018e1bac022800705b20a8410b83b302e229f47dc4007850e001c0714095850e011407180330046171c3a3800d000f031c046809f03c9000e02280e30066031c0018287000e1d1c04a81e1011a07940e783950aca08ec04b80da812b038c04d80c7012a023404fc1cf012e167a04dc0230b8e2a0a006c6330261001e0008fd902b9000e02280030bb602c43108023013e099a001c0230b8e04c401185c70002003402280e30066031c82190170de21b943a3903f0006078404681cf0bae1a843008305072a159406d81370cae001a022c033000240cc1cd838b0c9e3344022832d07c6095c3728003012a405c182806a812b0a1c0f24045806640cc327838b008a0a1c04a86fd0b7e079204ac25703c90116063800120861bf481140338046031c00080e9006605d4150803f008a02540ef83b302e21bf47bc4095818e008c019803f008a03a400081a100c71bec813404587020ebc04d809518ca02f40b04033807e008c01981e70ae2033c2ed80b10c9618843158453092500ce17e80230b8e0004074800d018e0e2c32781730496410c22190290dfa1bc40229023207e0a5c19f402b818e1bec0ef40238056008c37e82088047018c01580010dfa00cc0cc803f0002008a019c02b00c600cc14885db0742033405180b68067000401983a1019a098c051c847036d00ce1968001022a038c05180170066061c15581d88147038c06381a304c2063c430406380020bac336808d0056018c1968619018e073c04b8b05111a21f437e80a3017633fc07185bf03d9028e31e813104220712031c32d0c32031c00086330bb6023403181cf012e02ec582888d10fa33fc0718181063e07b453e862d1961025e000859c80c7176c376800100c6086489b86c701921bdc332809680c700040588477014500ae0318001005607c4085402b80c6176c000802b01ee193c011803e81ef00fc05bc31f045a09f2015c00100560e64014814f04cd00ae00083e300c618cc01540638002018c0468131016e0f8c07b802b83c200ac10f40f7857a0852015c08d0b02031c00083930056079407b8c12816f018c09880a70df6031c00080b6826318f431f81c5057a0782031c001040a000477b86fb00c60e2c06380010261018e046821500c6075210ac0010052164403680cd038e038a108c001040b042c06885e484070004084415982b2038a0b1c1cd00e601b209ac265026a0a52093c163024d07be000875a82c30d440b08a8083db00043a680e9074203343cb8181027241820bac17503a9077e00083b30be507662b080c7051d074642b80150d9505d62888029053a05d4042419d87620136000804d0339072e1bb8e8e821b03741c681a70576318c361821b06222234101810d10fa0a6486a834c83770cd413c40d59b7236848d940cb8ad24724398845d0b0606ec28580d5019505ce063874d01d205ca07fc20501fd06360c68e8c833b014c08541878572068a0c0c0cd074208841128425036d05de00083e2829b072c07081c4828306e407082ce826b0b4424d822e818307341e88b250562126c13c404180820302098c0e92085046e000810a821f043c08d908706ee422a08dc3dd07864202087d07720ce0f4c83740ff821e41d207dc3631e390306060906e81ef03d404540c1a1020f1476540b39f520604765404180820ddc1ec8eb68083419c1f48ec2803f0e4c2f040018082000400f8bcd016600040208b26816707340bb40ab852607340e98aa6813b3a141e98e80810f027404383e907ba3aa204ed0491d4e0b7c82a40879d4a0dd482540018a1a000202bc18703023d4479283d909f63d3a02acfa707d23e5a020c17700aa010405580870002146c289814d00ae010432780f702ee01540a9857f09ce05e400f81cd0182046c6c7813d026203ec04e83cb192e327460384bb0aba0edc39983930f2a02ca04ed06f1d963ea41e2809d2101021e000851b0a26053402b80410c9e05dc02a801f01fe06fc6c78135039a071c0e18087079641ba09ac04103bd02ae0e681d0808307bc02b84e7026a02ac00080410ad205dc0bc814d0626402c28d910f0df61bfc37988d501fe06740b441358002015c02084e702ee05e409a81410626146c37f86f31eca067618790b48283139c055c0010ad2053420c80fb01ea02aa09ac00100ae010407b817700aa007c0a681cd038e06f413b8b01049e2ab431f855d08f2036a095c70105c103de00085850e8a067407b84e702ee05e400081fb02e207bc02a8153003e0534327812b03a2146c0e381d9010e1d4c7cc412b82ee073402a40f7a00a0002055d0030a36144c055405782ee01540e681ef003e2ec4060801f179605dc000849b04721cc402b81d08183007c0bb8055039a))) (q (q (ReplayFast.packedGroup 6 0x72450d40298292292a012c06d01a20282011c023004a3b3c1ee8ed4804b0b7c1f4908e804741e475d837520e5007e2898002803b1044001401b8a36000a00bc003006e1cc4028400fa392000a003cf951f420f0c7d34003800600740148399000e0eec00780250356033481980351b71001e00e8029002e0d0c001800702f2031c0e385a501c633dc19e4017800600a400e800702f2005c819801b0b4a04ba00dc01f018e006a00bc029002e000c00380c70056008c071852d19ee00bc1c780330bc20c040b682c68067001c063830b02da0bd2017c01d01b1008e011802b802e0dfc00180290732007c00e800702f2031c000819b04f20a241c7854308ce21ec3e8802b01c6334413d814b025e0aec19883a30a0a0c341368060805700740148279003e000c00380c70a5a141c13d816d1649007e003801f039a007c00e8003000e05e406381c701c606ac1d080cd19ee035c0db8135023a14b4019802b005e064c1dd80358226172a019c01d000e031c119837102da0cda017c017003e04cc0d4801d000e031c01584bb00662c1c49e888d063200bc1854033802e007400380c7093608aa015c017003a001c06382c704a20d6c16a401f802e00740018007018e066c158827904be0d6c592827b003e1694137401f8006001c0bc8cf70649005e00e8003000e05e4063801f09b2062c15083a100e633dc09d8135002e03040b1806f0376076200fc0030002169c0018fef0542001c0bc801d011205c41d98001044e0d547bc401d800e05e4000801d007600cc113802b003e0e0401f82a107663de200fc02b003e039c04084428057007c001803d027e00ac01980cd006a18bc01d801d044e031c000874d205604140a6401f800600f4066801f062d00fe01d800702f205d4150817080671bfc1a2803b003a089c0198174807b00fc01dc34f000200f400f8003000e05e41f1803b011a071c071813f062e0c2429a8533008a13e42938520808b000403c82ee807b0d3c0018001055e00ec092802b06de0e7427e86490c561b1c1b687cd000e05e41f1803d02021374237403d800e05e48ea81711056478a01dc003019a009201ac02b00060e740008263032a082c29240338542001c0bc80c721fa077a015c02b0006034400f800702f20004430886f04920414088402ba0660096071808d0047071c003401f817e000a00ec165008a000a006c17b1ea5000e0038179000618cc1c581e70039000e0038003001a033c0ac400d83de007a001c01f0006000432780310cd600ac00683bb004603d401286ff003e304c0064025803e003c000808b0fea0422011c00101720092006c64f0046000c063800104de09843a6819f02321584821800d214500ae00f8003000219b406f8032803f007c014c023014d007e003815903c20004819839b0716193c668801f00520b240ab4029818e06e4806887b0f36001c1a1832b02a215841c981790006000406d824504fe19540d280dd0f72141c0a0833d027a40a433e9076803f0004819864f0716078406382a920861d1c046801f007a059a00fc08d000240cc1c580c70c9e078415490430e8e0e6c6688029003e0c02014c00120660e2c063864f03c20aa4821874707363344003817905ba05447bf91d500520be41bc820080530aa4111800702f20354057882e804702340e680078006031c000802300520994015800706ae0ab408187170e9a411481d867b2069001e014806d0f2e001a015c02900da001c3cb86550052008c1328389000e01b40678361018e0d5c31f810301b615740b582d68053001c1418003000200ac01480338c9e00c2015c0290c9e0e2c32a8023000200ac01990230046031c05381c50792076a019c32d014e02340e283a903b100ae0748023800e40cc0368001063614441cd9033005200043f080c70109001e0038023007e038c00085110636073c01480010636003c063802b01de3644107402b8aca00043f08383035e00a400781e5018e000409b82cb0bc22234103887d024e034a011c00701c60d84081856510c20ee40078349067604dc18a8356801b19f406d4007800e0034081808f0e2e05d2006c0e300020034015803f063600a41dd901318260d9c0f5806b039e031c000821b0afa2234449887d0f3e4354107802304b604341f2402b86a603c2006c02901c6000401f831b0019001e2888006801b07840f2806b039e0e542b280e4800f038c0818229001a001c1ab400d8aca0e540368361018e18fc07280db046a0cea003c565072a040c1b082a102ea031c003863301b6195432f84850675001e03680d1054205d41cc8001024a0f8437f83148007000c3058001000e0034007875500561bec012402b84a61b942704007805600cc00382590e02000c30580c700021bac01d902701d221841d080cd00ba1e5c09c80350e510176003802b006609640008701018e409c0748861027605d201dc6eb0056103c3a6402b8066001c12c8701018e00041138062800f000c3058001000e28446cc913119ea1d54073874d0a4e00ea003c033008a03a402e86f10e9a0a8401587010582001c1cf82e480bb011407487010066000c30580c7000221846f29027073e0e0403882c1077e30cc02e40458002024c7f781748077000c30580c70002089c31085df025100ce01980f5006601f400140338006) (ReplayFast.packedGroup 6 0xa403680050076006c00f802f02a60d1c5928a9f16da01bc25d8123034e158c0708b7509a215f440c8821072a1f543cc8183036a11ac824402f805201b401d80450155001e003805f00b23e4a012c0050052000c00d802500da060c003803b005e0064087802d805a017404d402f807e05a40368081006a022c01780f90126027c0e14003800600a400d804505d9000e001800502d21bec040825d00a5000e00d800502d21bec07f86f500721c2c001403180aa3a3a00ac0491f460dd47d040058002006c00f81b1005601cc0268fdd007a067400a803123620014038401580f601a4022801f0036102c01b801524220ec47ee87030846019201bc069008a007c00d840b0056215c21390b50b6a16a403081e3050a128401b81f7015901ee01481ab007606ca034c045003e006c20586e700d5013e0278f9504263a42027c04f07b20fa47c94023810e0144193802302de0c1c58e406781463e9202fc3dd06ee3e8a01dc03b02ed016e37d807680b3025c003404b8e0204ac51d804b09c6016425486052269015674983d31d21011e04e80471e9e0f647a84053807e1292023c09d015e0dd47a64017803a442c00f811b00a649b42d683f51cca0004084801700f6047c042401d803e0004023816909f609a46bc878905ee020c11e803f00b616a41fa80eb00aa00a48dc820d00ce0b4c37f801d00be002a033c001022e0dcc042806700660a7a033c0010a82029a02ac04702d213ec02a4047832e019c8f1804b1b6a008400f82ed106213ec034802123c6011c04681b280d3015c03680630186017a033c19723c6011c015910c80af02c404a4055805205c2028c07f00aa0b7c1ba8f94809f072c746404987b20f6c7d34025804a057a020c0010212041c03c85c0804b00941bb83dd20a500f6026926c804b412c1e99046803b00bc01a400581e60092001c0050006010400f872b0762014c00e4005800600147618ecb07a63b4a002c00506ea0f648434005a1160f6c8404003800600140f981f88007000c0548e79008a0952001c00507ee000c1f4848d01660122004c6fb001d00160048005009e00f4001845d007e00ac1eb84f700c900f6002803d009f391c70985df02850126014806c807b00f4024800520ee12347cc802900da061438081e8807b00fc02480050012014401e80890ea61cac02b804e807b0024205803d09ae153a028c099000a127c24e8051047a102c0e884db1e2a402478d909d203e427c7ab8069218a019a028c049000a10846c580511e2a013c3958f5702fa3eba002c00500933adc02484fb016a3c54052804e816b01242798ce900120212024cce9001202e411e8ea119d2002404c8f1508163a7c743803d09b6135c01f84a11db2153c73c8067093a1ea405a8ed6800b0dd402480bd017e08f405d80991e2a102c01e84db09ae3d4c0be83750826002471c901d000a42540e084a100ce183c78c87a92126430c20f40bb801202ea05fc0bd06ea13ec05940bd86ea00240278e39017a13cc04240bd8012013c05dce390173019426b808480cb0074042805324da16b42d4847d0911013e036804f00c901261ba906e801b01b40a2800d014a02e4793804908aa3ebc34a80011efd02e6036817b03063cf43808f57016e3d1c00d83dc816f11440df400d801a3ea2008c079002102c605883d307ba3d02058cf4f06ee3d1204ec09d1d0502be1ed83d31d0502a606e8202814f02bc05380a8815f02bc0539036815f029c8518681213902a605490a90cfa410a054c6930cf240f2053c0a7015219c434490448153029c85286772075029e339868d0d0a40e2051cf9f06ee3eb2050c1ad038e075a04ac0951ea1027e00384751f26025e1e98f9681273b8c77383771dc901fe7488e8d07ba3a4a03ac1bd0136070c0708f4302f63e52024c3cb0a950066000854100320114213807900fe042200cc0930c9e017401d804500521bfc37d806d02d2027c00c804900ea026c04b409f81261b9c37f801f00520114327805d007601b40e180ab037a026c070907320c6412427481891f2a45247a1409b8796070a04bc1fd06ca02567a683c31e85024e0268f688123000426f8255021100b60d681cd0059000e0ff8002811f0c8c001408d865e000a045d17f000502261bd8002810b07d4001408186be000a03ec1dd000501de850800280e7400c001407190d2000a037c1fb000501ae189800280c7398400140618832000a02ec7cf000501462818002809f145400140458a1a000a01fc583000500f62b3800280771d2c00140358b32000a019c597000500be2b58002805715a400140298a3a000a013c01100f200d2008c003002e00cc887803501f20042012c003002e160c2b4800101ea009c0274011a16a1062005c00300da15a4000800b01ae033c1b5810b002200cc8864011815201b2005c00300da0004017810b0196000c047806d000200bc08580d10212037418980f500561cc4014802501fa28d432f8a350afa004451c800b155900be017806d08a2112c01ac0030ad2443407c8868805f000c0368569000200bc28180cb01d900be036802f002e00ce00185690002160c019886901f206441eb80ec8067000c2c1807905c601dc1eb402f800601b42b4802f0b06443422e80f909561014329402f80da000c2b480cb221900ae0478a0314ee)) (q (ReplayFast.packedGroup 4 0x240198019004601e4946818300da008c0bd802d1e760f7479b402d80f242d482c905b0cf24152011c183010d002600486e7001d0026004802500360114001823d005201b40028023003601140018009000201e485a83ed0241009600d8003091a005a009c0130033006c02280910005004e002801b00a2006c001804500f242d40098401004a08f401d80191f120f747c5401980fa006c00f8019005a00bc1ee8f751f663ec41828719190e0384641402f9f4e19e47d5402d9f5a0f747da4019805201b400d8019005a3e9c7d586711f5100b61ee802d1f5d009600d8045000600a403680051f0a00947cb818d00f242d47cd867b1f290096022802900da137c0c6400380360014001802f006a009437a8f9d0df6019c421870b1f3100d600d802500060014017804f00021bec0338035079e00ec01b86970052006c01086fb003e01dc46f8f230096010a01bcf7d06ee3dea01acf891f0e0ddc7c2402f804a000c014806d007601140178037007200d4055403d95224a3201ac6fb0dd6001400d815302aa00d40e98a9d00de0c9c55583210e6e03fa01cc03b008a00e401b8029015601b201cc02900da054c01b802f005201b400d801f164a03840e98aa2806f016c0124035806a13a4823817f1e8100d6827817f1e9500be01286fb00ee) (q (ReplayFast.packedGroup 3 0x1420587530016011c0bd8008800f000400186ff003e01ac05b400180061bfc014808f001a002c000800f00061c0400d80450052007c01e8007002201d2006c0030dfe01da000c00f00061c0400d80450052007c1a78021000204b40a38062800300740a2800700220002003c00702f6015a000c00100f20484020854110f203e413180a10019003e00186ff0e02006c02281690002042403580f309460fb4213400b80061c0400d80168013005401840058056000c37f800e8007000c00286fb00d5001600d8005001200a400e800b00460142004c003000a006c02280268007001400d8045005201b400180250026) (ReplayFast.packedGroup 0 0x1480030dfe023c00080030e02006c022801f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31611 : (runProg 6 (evenMask 217) (s31611,get4 s31611 0) p31611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h56 h62 h72 h79 h80 h84 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s31611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z7542 u104 104),(R u1 Z3 1)⟩,⟨Z934,Z4914,Z934,Z934⟩,⟨Z1736,Z5444,Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z6528,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3876,(R Z7771 u104 104),(R u65 Z128 65)⟩,⟨Z1169,Z5015,Z1169,Z1169⟩,⟨Z1948,Z5675,Z1948,Z1948⟩,⟨(R u56 Z2849 56),Z6755,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4187,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1364,Z5147,Z1364,Z1364⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7039,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4347,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1499 93),(R Z5279 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z6292,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3382,Z7341,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3715,Z7625,(R u65 Z25 65)⟩,⟨Z1042,(R (R Z4937 u20 20) u84 84),Z1042,Z1042⟩,⟨(R u103 Z1808 103),Z5502,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6578,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4060 u20 20) u84 84),Z7835,(R Z191 u84 84)⟩,⟨Z1199,(R Z5063 u79 79),Z1199,Z1199⟩,⟨(R u103 Z2021 103),Z5733,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2895 49),Z6813,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z471,(R Z4210 u79 79),Z471,Z471⟩,⟨Z1407,(R (R (R Z5198 u20 20) u79 79) u84 84),Z1407,Z1407⟩,⟨(R u108 Z2290 108),Z6090,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R Z3235 u61 61),Z7174,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u108 Z611 108),Z4474,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1534 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),Z6402,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3469,(R Z7362 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,Z7680,(R u1 Z43 1)⟩,⟨Z1117,Z4960,Z1117,Z1117⟩,⟨(R Z1842 u44 44),Z5544,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u56 Z2750 56),(R Z6624 u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4096,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1281 93),(R (R Z5087 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),Z5856,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3012,Z6850,Z3012,Z3012⟩⟩,⟨⟨Z506,(R Z4251 u79 79),Z506,Z506⟩,⟨Z1440,(R Z5223 u79 79),Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6168,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R u56 Z3279 56) 62),Z7248,(R u62 (R u56 Z3279 56) 62),(R u62 (R u56 Z3279 56) 62)⟩⟩,⟨⟨(R u16 Z729 16),Z4536,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1592 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3527,Z7492,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3842,Z7729,(R u1 Z90 1)⟩,⟨Z1143,Z4985,Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z5611,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2827 103),Z6681,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z317,Z4139,Z317,Z317⟩,⟨Z1332,Z5109,Z1332,Z1332⟩,⟨Z2180,(R Z6000 u104 104),Z2180,Z2180⟩,⟨(R u124 Z3080 124),Z6918,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z537,(R (R Z4291 u20 20) u84 84),Z537,Z537⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5247 u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6224,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3327,Z7308,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4655,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1656 u80 80),(R (R Z5389 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2552 113),Z6482,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3593,(R Z7514 u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3654,Z7552,(R u1 Z8 1)⟩,⟨(R Z958 u20 20),(R (R (R Z4921 u20 20) u79 79) u84 84),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1759,Z5457,Z1759,Z1759⟩,⟨(R u113 Z2604 113),(R Z6538 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3880,Z7789,(R (R Z162 u8 8) u20 20)⟩,⟨Z1179,Z5023,Z1179,Z1179⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨(R u56 Z2853 56),Z6761,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R Z4192 u20 20) u79 79) u84 84),(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1375,Z5158,Z1375,Z1375⟩,⟨(R u108 Z2272 108),Z6062,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7084,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z577 16),Z4370,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5293 u79 79),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2420 109),Z6362,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3390,(R Z7345 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7647,(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z4941 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5512,Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z6586,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4066,Z7845,(R u65 Z226 65)⟩,⟨(R u56 Z1205 56),(R Z5068 u79 79),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5746,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2933 113),Z6833,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z480,(R Z4215 u79 79),Z480,Z480⟩,⟨Z1411,(R (R (R Z5203 u20 20) u79 79) u84 84),Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6118,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3259,Z7187,Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4487,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5333 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6414,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R Z7372 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R Z7689 u104 104),(R u65 Z63 65)⟩,⟨Z1121,Z4967,Z1121,Z1121⟩,⟨(R u108 Z1852 108),Z5554,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6658,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z285 72),Z4118,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1293 93),Z5092,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z5966,Z2136,Z2136⟩,⟨(R Z3022 u60 60),(R Z6857 u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z510,(R (R Z4256 u20 20) u84 84),Z510,Z510⟩,⟨(R u124 Z1446 124),(R Z5228 u79 79),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2324 109),Z6192,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3300,Z7254,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z780 16),Z4554,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1618 16),(R (R Z5364 u20 20) u84 84),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2523 49),Z6456,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,Z7501,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3850,Z7738,(R u1 Z100 1)⟩,⟨Z1147,Z4992,Z1147,Z1147⟩,⟨Z1925,Z5624,Z1925,Z1925⟩,⟨Z2831,Z6692,Z2831,Z2831⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4146,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1347,Z5116,Z1347,Z1347⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨(R u124 Z3085 124),Z6946,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z547,(R (R Z4310 u20 20) u84 84),Z547,Z547⟩,⟨(R u93 Z1487 93),(R Z5257 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6252,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,(R Z7312 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4706,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5418,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6494,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,Z7525,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,Z7556,(R u1 Z16 1)⟩,⟨Z979,(R Z4925 u79 79),Z979,Z979⟩,⟨Z1763,Z5464,Z1763,Z1763⟩,⟨(R u113 Z2614 113),Z6550,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3884,(R Z7807 u104 104),(R (R Z166 u8 8) u20 20)⟩,⟨Z1184,Z5042,Z1184,Z1184⟩,⟨(R Z1971 u104 104),Z5711,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 Z2857 56),(R Z6771 u104 104),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4198 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,Z5178,Z1386,Z1386⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6070 u104 104),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7089,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z594,Z4418,Z594,Z594⟩,⟨(R u29 Z1508 29),(R Z5306 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u16 Z2455 16),(R Z6372 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3427,Z7352,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R Z7662 u104 104),Z35⟩,⟨(R u93 Z1083 93),(R (R Z4946 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z5521,Z1824,Z1824⟩,⟨Z2731,Z6600,Z2731,Z2731⟩⟩,⟨⟨Z256,Z4071,Z256,Z256⟩,⟨(R u72 Z1230 72),(R (R Z5075 u20 20) u84 84),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2041,Z5782,Z2041,Z2041⟩,⟨(R u62 Z2965 62),Z6839,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z491,(R Z4227 u79 79),Z491,Z491⟩,⟨Z1416,(R Z5210 u79 79),Z1416,Z1416⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6138 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3264,(R Z7207 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z671,Z4519,Z671,Z671⟩,⟨(R u29 Z1566 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,Z7384,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R Z7697 u104 104),(R u65 Z67 65)⟩,⟨Z1133,Z4973,Z1133,Z1133⟩,⟨(R u108 Z1859 108),Z5580,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2785 u126 126),Z6666,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4124 u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1309,Z5097,Z1309,Z1309⟩,⟨(R Z2158 u44 44),Z5982,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3029 124),(R Z6862 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z518,(R (R Z4270 u20 20) u84 84),Z518,Z518⟩,⟨(R u124 Z1455 124),(R Z5235 u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2329,(R Z6202 u104 104),Z2329,Z2329⟩,⟨Z3318,(R Z7266 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z787 16),Z4587,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1626 16),(R (R Z5372 u20 20) u84 84),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2528 49),(R Z6464 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3572,Z7506,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3856,(R Z7745 u104 104),(R u1 Z104 1)⟩,⟨Z1152,Z5002,Z1152,Z1152⟩,⟨Z1935,Z5646,Z1935,Z1935⟩,⟨(R u56 Z2841 56),Z6700,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4155,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1354,Z5129,Z1354,Z1354⟩,⟨(R Z2213 u44 44),Z6026,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 Z3089 124),Z6950,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4322,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1491 93),(R Z5262 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R Z6262 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3353,Z7318,Z3353,Z3353⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4905 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5424,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6502 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,(R Z7531 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7576,(R u65 Z21 65)⟩,⟨(R Z984 u84 84),(R Z4930 u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1789,Z5480,Z1789,Z1789⟩,⟨Z2628,Z6558,Z2628,Z2628⟩⟩,⟨⟨Z176,Z4052,(R Z7811 u104 104),Z176⟩,⟨Z1195,(R Z5059 u79 79),Z1195,Z1195⟩,⟨Z1975,Z5719,Z1975,Z1975⟩,⟨(R u56 Z2862 56),Z6778,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4204 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R (R (R Z5194 u20 20) u79 79) u84 84),Z1395,Z1395⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6082,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3216,(R Z7147 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u108 Z601 108),Z4443,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1528 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6386,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3458,Z7357,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7674,(R u1 Z39 1)⟩,⟨Z1107,Z4955,Z1107,Z1107⟩,⟨Z1831,Z5532,Z1831,Z1831⟩,⟨(R u62 Z2742 62),(R Z6612 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z269 u8 8),Z4080,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1254,(R (R Z5079 u20 20) u84 84),Z1254,Z1254⟩,⟨(R (R Z2052 u8 8) u39 39),Z5806,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z2987 124),Z6845,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z499,(R Z4234 u79 79),Z499,Z499⟩,⟨(R Z1436 u60 60),(R Z5216 u79 79),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2316 109),Z6150,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u56 Z3272 56),(R Z7240 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R Z719 u80 80),Z4531,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5346 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,Z7391,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R Z7708 u104 104),(R u65 Z71 65)⟩,⟨Z1139,Z4980,Z1139,Z1139⟩,⟨Z1871,Z5598,Z1871,Z1871⟩,⟨(R u56 Z2791 56),Z6674,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z293,Z4131,Z293,Z293⟩,⟨Z1322,Z5104,Z1322,Z1322⟩,⟨Z2171,Z5992,Z2171,Z2171⟩,⟨(R u124 Z3034 124),Z6875,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z528,(R (R Z4277 u20 20) u84 84),Z528,Z528⟩,⟨(R u29 Z1471 29),(R Z5240 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),Z6214,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3323,Z7284,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z796 16),Z4600,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1650,(R (R Z5377 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u49 Z2532 49),Z6474,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3585,Z7510,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,Z7757,(R u65 Z118 65)⟩,⟨Z1160,Z5007,Z1160,Z1160⟩,⟨Z1943,Z5662,Z1943,Z1943⟩,⟨(R u56 Z2845 56),Z6743,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u72 Z380 72),Z4167,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1358,Z5139,Z1358,Z1358⟩,⟨(R u108 Z2223 108),Z6036,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6957,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z565,Z4331,Z565,Z565⟩,⟨(R u93 Z1495 93),(R Z5271 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z6274,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3372,Z7332,Z3372,Z3372⟩⟩,⟨⟨(R Z930 u84 84),Z4909,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,Z5434,Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z6514,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3642,Z7537,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7543 u104 104),(R u1 Z4 1)⟩,⟨Z936,Z4915,Z936,Z936⟩,⟨Z1749,Z5449,Z1749,Z1749⟩,⟨(R u49 Z2591 49),Z6532,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3877,(R Z7773 u104 104),(R u65 Z129 65)⟩,⟨Z1170,Z5016,Z1170,Z1170⟩,⟨Z1949,Z5679,Z1949,Z1949⟩,⟨(R u56 Z2850 56),(R Z6756 u104 104),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4188,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1368,Z5148,Z1368,Z1368⟩,⟨(R u108 Z2269 108),Z6054,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3100 124),Z7054,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4351,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1500,(R Z5280 u79 79),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6350,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3384,Z7342,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,Z7638,(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R (R Z4938 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z5509,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2681,Z6580,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),Z4062,Z7836,(R u1 Z195 1)⟩,⟨Z1200,(R Z5064 u79 79),Z1200,Z1200⟩,⟨(R u103 Z2022 103),Z5737,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2902 49),Z6828,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z472,(R Z4211 u79 79),Z472,Z472⟩,⟨Z1408,(R (R (R Z5199 u20 20) u79 79) u84 84),Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z6092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3237 u61 61),(R Z7180 u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z612 u80 80),Z4478,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,(R (R Z5329 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2498 49),Z6408,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3470,Z7364,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,Z7681,(R u1 Z44 1)⟩,⟨Z1118,Z4961,Z1118,Z1118⟩,⟨(R u108 Z1846 108),Z5546,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2754 62),(R Z6628 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z281,Z4099,Z281,Z281⟩,⟨(R u93 Z1286 93),Z5088,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5954,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,Z6851,Z3018,Z3018⟩⟩,⟨⟨Z507,(R Z4252 u79 79),Z507,Z507⟩,⟨Z1442,(R Z5224 u79 79),Z1442,Z1442⟩,⟨(R u109 Z2321 109),Z6178,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 Z3280 62),(R Z7249 u104 104),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u16 Z732 16),Z4550,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1594 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z6448,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3528,(R Z7493 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R Z7733 u104 104),(R u1 Z91 1)⟩,⟨Z1144,Z4986,Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5612,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2828,Z6682,Z2828,Z2828⟩⟩,⟨⟨(R Z321 u8 8),Z4142,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1335,Z5110,Z1335,Z1335⟩,⟨Z2182,Z6006,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6922,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z541,(R (R Z4294 u20 20) u84 84),Z541,Z541⟩,⟨(R u93 Z1484 93),(R Z5248 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z6232,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,Z7309,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4671,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1657 u80 80),(R (R Z5398 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2553 113),Z6486,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3594,Z7516,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3671,Z7553,(R u1 Z11 1)⟩,⟨(R Z959 u20 20),(R Z4922 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1760,Z5458,Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R Z6540 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3881,(R Z7803 u104 104),(R Z163 u8 8)⟩,⟨Z1180,Z5028,Z1180,Z1180⟩,⟨Z1967,Z5701,Z1967,Z1967⟩,⟨(R u56 Z2854 56),Z6763,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R Z4194 u79 79),(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1380,Z5160,Z1380,Z1380⟩,⟨(R u108 Z2273 108),Z6065,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u62 Z3169 62),Z7085,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z579,Z4374,Z579,Z579⟩,⟨(R u29 Z1505 29),(R Z5297 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6366,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3413,Z7347,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7651,(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R Z4942 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5515,Z1819,Z1819⟩,⟨(R u113 Z2713 113),Z6588,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4067,Z7846,(R u65 Z232 65)⟩,⟨(R u56 Z1210 56),(R Z5072 u79 79),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5756,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2934 113),Z6834,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z486,(R Z4216 u79 79),Z486,Z486⟩,⟨Z1412,(R (R (R Z5207 u20 20) u79 79) u84 84),Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6122,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3260,Z7203,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4510,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z5335 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z6416,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,(R Z7373 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,Z7691,(R u65 Z64 65)⟩,⟨Z1122,Z4968,Z1122,Z1122⟩,⟨(R u108 Z1853 108),Z5558,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6660,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z286 72),Z4119,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1299 93),Z5093,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2145,Z5974,Z2145,Z2145⟩,⟨(R Z3023 u60 60),(R Z6858 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z511,(R (R Z4258 u20 20) u84 84),Z511,Z511⟩,⟨(R u124 Z1449 124),(R Z5229 u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2325 109),Z6194,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3309 124),Z7255,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4556,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1623 16),(R (R Z5366 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2524 49),Z6458,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3538,Z7502,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3852,Z7740,(R u1 Z101 1)⟩,⟨Z1148,Z4993,Z1148,Z1148⟩,⟨Z1928,Z5633,Z1928,Z1928⟩,⟨(R u103 Z2832 103),Z6694,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4147,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1348,Z5117,Z1348,Z1348⟩,⟨(R Z2210 u44 44),Z6014,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6947,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z548,Z4314,Z548,Z548⟩,⟨(R u93 Z1488 93),(R Z5258 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6254,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,Z7314,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4707,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5419,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6496,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3619,Z7527,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7559,(R u1 Z18 1)⟩,⟨Z980,(R Z4926 u79 79),Z980,Z980⟩,⟨Z1765,Z5468,Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z6552,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3885,(R Z7808 u104 104),(R (R Z167 u8 8) u20 20)⟩,⟨Z1187,Z5046,Z1187,Z1187⟩,⟨(R Z1972 u104 104),Z5712,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 Z2858 56),Z6773,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4200 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5182,Z1388,Z1388⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6072 u104 104),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7091,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R u108 Z595 108),Z4427,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5313 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2456 u44 44),Z6378,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3428,Z7353,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R Z7663 u104 104),(R u1 Z36 1)⟩,⟨Z1091,(R (R Z4947 u20 20) u84 84),Z1091,Z1091⟩,⟨Z1825,Z5522,Z1825,Z1825⟩,⟨Z2734,(R Z6606 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z257,Z4074,Z257,Z257⟩,⟨(R u72 Z1235 72),(R (R Z5076 u20 20) u84 84),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u56 Z2042 56),Z5797,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2970 u60 60),(R Z6840 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z496,(R Z4228 u79 79),Z496,Z496⟩,⟨Z1419,(R Z5211 u79 79),Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R Z6140 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 (R u56 Z3266 56) 62),Z7209,(R u62 (R u56 Z3266 56) 62),(R u62 (R u56 Z3266 56) 62)⟩⟩,⟨⟨(R u16 Z682 16),Z4520,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1567 29),(R (R Z5342 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z7386,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,Z7699,(R u65 Z68 65)⟩,⟨Z1134,Z4974,Z1134,Z1134⟩,⟨Z1860,Z5589,Z1860,Z1860⟩,⟨(R (R Z2786 u120 120) u126 126),Z6668,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z290,(R (R Z4126 u20 20) u84 84),Z290,Z290⟩,⟨Z1315,Z5101,Z1315,Z1315⟩,⟨(R Z2159 u44 44),Z5984,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3030 124),Z6869,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z519,(R (R Z4272 u20 20) u84 84),Z519,Z519⟩,⟨(R u124 Z1458 124),(R Z5236 u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2330 45),(R Z6204 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,(R Z7267 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z789 16),Z4595,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1628,(R (R Z5373 u20 20) u84 84),Z1628,Z1628⟩,⟨(R u49 Z2529 49),Z6470,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,Z7507,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3857,(R Z7746 u104 104),(R u65 Z115 65)⟩,⟨Z1154,Z5003,Z1154,Z1154⟩,⟨Z1936,Z5654,Z1936,Z1936⟩,⟨(R u56 Z2842 56),Z6704,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4156,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1355,Z5133,Z1355,Z1355⟩,⟨(R u108 Z2217 108),Z6028,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z6951 u104 104),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z562,Z4323,Z562,Z562⟩,⟨(R u93 Z1492 93),(R Z5263 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2381 u126 126),(R Z6264 u104 104),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3355,Z7320,Z3355,Z3355⟩⟩,⟨⟨(R Z907 u20 20),Z4906,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5425,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6504 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3635,Z7533,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7577,(R u65 Z22 65)⟩,⟨(R Z985 u84 84),(R Z4931 u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1791 u39 39),Z5489,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2640 56),Z6568,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4055 u79 79),(R Z7814 u104 104),(R u72 Z178 72)⟩,⟨Z1196,(R Z5060 u79 79),Z1196,Z1196⟩,⟨(R Z1976 u104 104),Z5720,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 Z2864 56),Z6794,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z455,(R Z4206 u79 79),Z455,Z455⟩,⟨Z1396,(R (R (R Z5195 u20 20) u79 79) u84 84),Z1396,Z1396⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6084,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R Z3232 u61 61),Z7158,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z605,Z4447,Z605,Z605⟩,⟨(R u93 Z1529 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),Z6392,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,Z7358,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,Z7677,(R u1 Z40 1)⟩,⟨Z1108,Z4956,Z1108,Z1108⟩,⟨Z1834,Z5533,Z1834,Z1834⟩,⟨(R u62 Z2743 62),(R Z6614 u104 104),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z270 u8 8),Z4087,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z5081 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z5810,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),Z6846,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z501,(R Z4235 u79 79),Z501,Z501⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5217 u79 79),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z6152,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u56 Z3273 56),Z7242,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4532,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5347 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,Z7489,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3827,(R Z7711 u104 104),Z87⟩,⟨Z1140,Z4981,Z1140,Z1140⟩,⟨(R u45 Z1879 45),Z5601,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2792 56),Z6676,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z298,Z4135,Z298,Z298⟩,⟨Z1323,Z5105,Z1323,Z1323⟩,⟨(R u108 Z2176 108),Z5994,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3035 124),Z6876,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z531,(R (R Z4278 u20 20) u84 84),Z531,Z531⟩,⟨(R u29 Z1473 29),(R Z5241 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z6216,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3324,Z7285,Z3324,Z3324⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4603,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1653 u80 80),(R (R Z5381 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2549 113),Z6476,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3586,Z7511,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,Z7761,(R u65 Z125 65)⟩,⟨Z1164,Z5011,Z1164,Z1164⟩,⟨Z1945,Z5663,Z1945,Z1945⟩,⟨(R u56 Z2846 56),Z6750,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z382 72),Z4168,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1359,Z5141,Z1359,Z1359⟩,⟨(R u108 Z2224 108),Z6038,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6958,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4334,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1496 93),(R Z5272 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6276,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3373,Z7334,Z3373,Z3373⟩⟩,⟨⟨(R Z931 u84 84),Z4910,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1729,Z5436,Z1729,Z1729⟩,⟨(R u49 Z2587 49),Z6516,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3644,Z7538,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,(R Z7544 u104 104),(R u1 Z5 1)⟩,⟨Z954,Z4916,Z954,Z954⟩,⟨Z1751,Z5454,Z1751,Z1751⟩,⟨(R u113 Z2602 113),Z6534,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3878,(R Z7775 u104 104),(R u65 Z130 65)⟩,⟨Z1172,Z5020,Z1172,Z1172⟩,⟨Z1950,Z5688,Z1950,Z1950⟩,⟨(R u56 Z2851 56),Z6758,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R (R Z4190 u20 20) u79 79) u84 84),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1369,Z5152,Z1369,Z1369⟩,⟨(R u108 Z2270 108),Z6056,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7082,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z573,Z4366,Z573,Z573⟩,⟨(R u29 Z1501 29),(R Z5284 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z6354,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3385,Z7343,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z7641,(R u65 Z27 65)⟩,⟨(R u29 Z1050 29),(R (R Z4939 u20 20) u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1810 103),Z5510,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2682 49),Z6582,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4064,Z7839,(R u1 Z206 1)⟩,⟨Z1201,(R Z5066 u79 79),Z1201,Z1201⟩,⟨(R (R u103 Z2024 103) u104 104),Z5738,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u49 Z2908 49),Z6829,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z475,(R Z4212 u79 79),Z475,Z475⟩,⟨Z1409,(R (R (R Z5201 u20 20) u79 79) u84 84),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6100,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3246,Z7182,Z3246,Z3246⟩⟩,⟨⟨Z618,Z4479,Z618,Z618⟩,⟨(R u29 Z1554 29),(R (R Z5330 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2503 49),Z6410,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3471,Z7369,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,Z7684,(R u1 Z45 1)⟩,⟨Z1119,Z4965,Z1119,Z1119⟩,⟨Z1847,Z5552,Z1847,Z1847⟩,⟨Z2770,Z6654,Z2770,Z2770⟩⟩,⟨⟨Z282,Z4103,Z282,Z282⟩,⟨(R u93 Z1287 93),Z5089,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5958,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3020 u60 60),Z6853,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z508,(R (R Z4253 u20 20) u84 84),Z508,Z508⟩,⟨(R u124 Z1443 124),(R Z5225 u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2322 109),Z6180,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3296 124),Z7251,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z750,Z4551,Z750,Z750⟩,⟨Z1606,(R (R Z5358 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z6450,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3531,Z7495,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,Z7735,(R u1 Z92 1)⟩,⟨Z1145,Z4990,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5616,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2829 103),Z6684,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4143,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1344,Z5114,Z1344,Z1344⟩,⟨Z2187,Z6008,Z2187,Z2187⟩,⟨(R u124 Z3083 124),Z6923,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z542,(R (R Z4295 u20 20) u84 84),Z542,Z542⟩,⟨(R u93 Z1485 93),(R Z5249 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6244,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3333,Z7310,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4675,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1658 u80 80),(R (R Z5403 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2554 113),Z6490,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3596,Z7522,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7554,(R u1 Z12 1)⟩,⟨(R Z960 u20 20),(R Z4923 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,Z5459,Z1761,Z1761⟩,⟨(R u113 Z2612 113),Z6546,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3882,(R Z7804 u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨Z1181,Z5037,Z1181,Z1181⟩,⟨Z1968,Z5708,Z1968,Z1968⟩,⟨(R u56 Z2855 56),Z6769,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z406,(R Z4195 u79 79),Z406,Z406⟩,⟨Z1381,Z5164,Z1381,Z1381⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6066,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7086,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R u16 Z582 16),Z4394,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1506 29),(R Z5298 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6368,Z2435,Z2435⟩,⟨Z3422,Z7348,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7659,(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R Z4943 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5516,Z1821,Z1821⟩,⟨(R u113 Z2714 113),Z6592,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z4068,Z7848,Z244⟩,⟨(R u56 Z1216 56),(R (R Z5073 u20 20) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5769,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2942,Z6835,Z2942,Z2942⟩⟩,⟨⟨Z488,(R Z4219 u79 79),Z488,Z488⟩,⟨Z1413,(R Z5208 u79 79),Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6130,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3261,Z7205,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4511,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z5339 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R Z6418 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,(R Z7376 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,Z7692,(R u65 Z65 65)⟩,⟨Z1128,Z4970,Z1128,Z1128⟩,⟨Z1854,Z5567,Z1854,Z1854⟩,⟨(R Z2783 u120 120),Z6662,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4122 u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1304,Z5095,Z1304,Z1304⟩,⟨Z2156,Z5978,Z2156,Z2156⟩,⟨(R Z3024 u60 60),(R Z6860 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z512,(R (R Z4262 u20 20) u84 84),Z512,Z512⟩,⟨Z1451,(R Z5230 u79 79),Z1451,Z1451⟩,⟨(R u109 Z2326 109),Z6198,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7257 u104 104),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z783 16),Z4567,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1624,(R (R Z5367 u20 20) u84 84),Z1624,Z1624⟩,⟨(R u49 Z2525 49),Z6460,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3540,Z7503,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R Z7742 u104 104),(R u1 Z102 1)⟩,⟨Z1149,Z4997,Z1149,Z1149⟩,⟨Z1930,Z5637,Z1930,Z1930⟩,⟨(R u103 Z2833 103),Z6696,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u72 Z329 72),Z4148,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1349,Z5118,Z1349,Z1349⟩,⟨(R Z2211 u44 44),Z6016,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3087 124),Z6948,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4316,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1489 93),(R Z5259 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6256,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,Z7316,Z3351,Z3351⟩⟩,⟨⟨Z883,Z4708,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5420,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6498,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,Z7528,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z7567,(R u65 Z19 65)⟩,⟨Z982,(R Z4927 u79 79),Z982,Z982⟩,⟨(R Z1786 u39 39),Z5474,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),Z6554,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3886,(R Z7809 u104 104),(R u72 Z172 72)⟩,⟨Z1190,(R (R (R Z5057 u20 20) u79 79) u84 84),Z1190,Z1190⟩,⟨(R Z1973 u104 104),Z5716,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2859 56),Z6774,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4202 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,Z5186,Z1391,Z1391⟩,⟨(R u108 Z2281 108),Z6078,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7092,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z599,Z4428,Z599,Z599⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5314 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u108 Z2467 108),Z6380,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3430,(R Z7354 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7666 u104 104),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z4951 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1828,Z5523,Z1828,Z1828⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6608 u104 104),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z266,Z4075,Z266,Z266⟩,⟨(R u72 Z1241 72),(R (R Z5077 u20 20) u84 84),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u56 Z2044 56),Z5801,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2975 124),Z6842,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z497,(R Z4231 u79 79),Z497,Z497⟩,⟨Z1425,(R Z5213 u79 79),Z1425,Z1425⟩,⟨(R u109 Z2314 109),Z6146,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 Z3267 62),Z7214,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z696,Z4527,Z696,Z696⟩,⟨(R u29 Z1568 29),(R (R Z5343 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7387,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R Z7706 u104 104),(R u65 Z69 65)⟩,⟨Z1137,Z4978,Z1137,Z1137⟩,⟨(R u108 Z1864 108),Z5593,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2787,Z6672,Z2787,Z2787⟩⟩,⟨⟨Z291,(R (R Z4128 u20 20) u84 84),Z291,Z291⟩,⟨Z1316,Z5102,Z1316,Z1316⟩,⟨Z2161,Z5988,Z2161,Z2161⟩,⟨(R u124 Z3031 124),Z6872,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z522,(R (R Z4274 u20 20) u84 84),Z522,Z522⟩,⟨(R Z1460 u84 84),(R Z5237 u79 79),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2331 45),Z6210,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R Z7269 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z790 16),Z4596,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1641,(R (R Z5375 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u49 Z2530 49),Z6472,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3581,Z7508,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R Z7747 u104 104),(R u65 Z116 65)⟩,⟨Z1155,Z5005,Z1155,Z1155⟩,⟨Z1937,Z5656,Z1937,Z1937⟩,⟨(R u56 Z2843 56),Z6708,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4163,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1356,Z5137,Z1356,Z1356⟩,⟨(R u108 Z2219 108),Z6030,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6953,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4327,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1493 93),(R Z5267 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6270,Z2382,Z2382⟩,⟨Z3357,Z7326,Z3357,Z3357⟩⟩,⟨⟨Z926,Z4907,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6510,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3639,Z7535,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7607 u104 104),(R u65 Z23 65)⟩,⟨(R Z986 u84 84),(R Z4932 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1796 103),Z5493,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6570 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4056 u79 79),Z7833,(R u72 Z180 72)⟩,⟨Z1197,(R Z5061 u79 79),Z1197,Z1197⟩,⟨(R u103 Z2015 103),Z5724,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2865 56),(R Z6798 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z459,(R Z4207 u79 79),Z459,Z459⟩,⟨Z1400,(R (R (R Z5196 u20 20) u79 79) u84 84),Z1400,Z1400⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6086,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R Z3233 u61 61),Z7165,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u108 Z606 108),Z4451,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1531 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z6396,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3462,Z7359,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z7678,(R u1 Z41 1)⟩,⟨Z1111,Z4957,Z1111,Z1111⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6616 u104 104),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u72 Z275 72),Z4088,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1266 29),(R (R Z5082 u20 20) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2110 109),Z5838,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2997 u126 126),Z6847,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z502,(R Z4236 u79 79),Z502,Z502⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5221 u79 79),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z6154,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3274,Z7243,Z3274,Z3274⟩⟩,⟨⟨(R Z721 u80 80),Z4534,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5351 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),Z6440,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,Z7490,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7725,Z88⟩,⟨Z1141,Z4982,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5603,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2794 56),Z6678,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,⟨Z1327,Z5106,Z1327,Z1327⟩,⟨(R u108 Z2177 108),Z5996,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3051,Z6887,Z3051,Z3051⟩⟩,⟨⟨Z533,(R (R Z4280 u20 20) u84 84),Z533,Z533⟩,⟨(R u29 Z1474 29),(R Z5242 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6218,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3325,Z7291,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4619,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1654,(R (R Z5383 u20 20) u84 84),Z1654,Z1654⟩,⟨(R u113 Z2550 113),Z6478,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,Z7512,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,Z7762,(R u65 Z126 65)⟩,⟨Z1165,Z5012,Z1165,Z1165⟩,⟨Z1946,Z5667,Z1946,Z1946⟩,⟨(R u56 Z2847 56),Z6753,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u72 Z385 72),Z4171,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨(R u108 Z2225 108),Z6040,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3096 124),(R Z7011 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z567,Z4335,Z567,Z567⟩,⟨(R u93 Z1497 93),(R Z5276 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z6278,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3375,(R Z7335 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z932 u84 84),Z4911,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1734,Z5438,Z1734,Z1734⟩,⟨(R u49 Z2588 49),Z6518,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3645,(R Z7540 u104 104),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3653,(R Z7545 u104 104),(R u1 Z7 1)⟩,⟨(R Z957 u20 20),Z4920,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z6536,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z141,Z3879,Z7782,Z141⟩,⟨Z1175,Z5022,Z1175,Z1175⟩,⟨Z1956,Z5692,Z1956,Z1956⟩,⟨(R u56 Z2852 56),Z6759,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R Z4191 u20 20) u79 79) u84 84),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1370,Z5156,Z1370,Z1370⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6060,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7083,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z576 16),Z4367,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1502 29),(R Z5292 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6360,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3386,Z7344,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7642,(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),(R (R Z4940 u20 20) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1815,Z5511,Z1815,Z1815⟩,⟨(R Z2705 u61 61),Z6584,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u65 Z221 65),Z4065,Z7844,(R u65 Z221 65)⟩,⟨Z1203,(R Z5067 u79 79),Z1203,Z1203⟩,⟨(R (R u103 Z2025 103) u104 104),Z5742,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2921 113),(R Z6831 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,(R Z4213 u79 79),Z478,Z478⟩,⟨Z1410,(R (R (R Z5202 u20 20) u79 79) u84 84),Z1410,Z1410⟩,⟨(R u45 Z2301 45),Z6114,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3258,Z7183,Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4486,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z5331 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6412,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3472,(R Z7371 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,Z7688,(R u65 Z62 65)⟩,⟨Z1120,Z4966,Z1120,Z1120⟩,⟨Z1848,Z5553,Z1848,Z1848⟩,⟨Z2779,Z6656,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z284 72),Z4117,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1292 93),Z5091,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z5964,Z2133,Z2133⟩,⟨(R Z3021 u60 60),Z6855,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z509,(R (R Z4254 u20 20) u84 84),Z509,Z509⟩,⟨Z1445,(R Z5226 u79 79),Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z6186,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3297 124),Z7252,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u16 Z778 16),Z4552,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1612 16),(R (R Z5363 u20 20) u84 84),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2522,Z6454,Z2522,Z2522⟩,⟨Z3533,Z7500,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3848,Z7736,(R u1 Z99 1)⟩,⟨Z1146,Z4991,Z1146,Z1146⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨(R u103 Z2830 103),Z6688,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4144,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1345,Z5115,Z1345,Z1345⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z6924 u104 104),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z546,(R (R Z4296 u20 20) u84 84),Z546,Z546⟩,⟨(R u93 Z1486 93),(R Z5253 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z6246,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,Z7311,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4691,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5411 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6492,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,(R Z7523 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3674,Z7555,(R u1 Z15 1)⟩,⟨Z962,(R Z4924 u79 79),Z962,Z962⟩,⟨Z1762,Z5463,Z1762,Z1762⟩,⟨(R u113 Z2613 113),Z6548,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3883,(R Z7806 u104 104),(R Z165 u20 20)⟩,⟨Z1183,Z5041,Z1183,Z1183⟩,⟨Z1969,Z5710,Z1969,Z1969⟩,⟨(R u56 Z2856 56),Z6770,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4196 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z5173,Z1383,Z1383⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6068,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z7087 u104 104),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z593,Z4398,Z593,Z593⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5302 u79 79),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u16 Z2444 16),(R Z6370 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3424,Z7349,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R Z7661 u104 104),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R Z4945 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,Z5520,Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z6596,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z4070,Z247,Z247⟩,⟨Z1229,(R (R Z5074 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u103 Z2029 103),Z5773,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2946,Z6838,Z2946,Z2946⟩⟩,⟨⟨Z489,(R Z4220 u79 79),Z489,Z489⟩,⟨Z1414,(R Z5209 u79 79),Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6136,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3263,Z7206,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4516,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5340 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),(R Z6420 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,Z7383,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3797,Z7695,(R u65 Z66 65)⟩,⟨Z1132,Z4972,Z1132,Z1132⟩,⟨(R u108 Z1858 108),Z5572,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6664,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4123 u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨(R Z2157 u44 44),Z5980,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3026 124),(R Z6861 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z516,(R (R Z4266 u20 20) u84 84),Z516,Z516⟩,⟨(R u124 Z1452 124),(R Z5234 u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2328 109),Z6200,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z7259,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z784 16),Z4571,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1625 16),(R (R Z5368 u20 20) u84 84),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2526 49),(R Z6462 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,(R Z7504 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3855,(R Z7743 u104 104),(R u1 Z103 1)⟩,⟨Z1151,Z5001,Z1151,Z1151⟩,⟨Z1931,Z5638,Z1931,Z1931⟩,⟨(R Z2835 u120 120),Z6698,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4151,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1353,Z5122,Z1353,Z1353⟩,⟨(R Z2212 u44 44),Z6024,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6949,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4318,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1490 93),(R Z5261 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z6258,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,Z7317,Z3352,Z3352⟩⟩,⟨⟨(R Z904 u20 20),(R Z4904 u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6500,Z2575,Z2575⟩,⟨Z3632,Z7529,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7573,(R u65 Z20 65)⟩,⟨(R Z983 u84 84),(R Z4928 u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1788 u39 39),Z5476,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),Z6556,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4051,(R Z7810 u104 104),(R u72 Z174 72)⟩,⟨Z1193,(R Z5058 u79 79),Z1193,Z1193⟩,⟨(R Z1974 u104 104),Z5718,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 Z2860 56),Z6775,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4203 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R (R (R Z5193 u20 20) u79 79) u84 84),Z1394,Z1394⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6080,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3211,(R Z7137 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z600 108),Z4435,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1527 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2473 108),Z6382,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3456,Z7356,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,Z7673,(R u1 Z38 1)⟩,⟨Z1101,Z4952,Z1101,Z1101⟩,⟨Z1830,Z5527,Z1830,Z1830⟩,⟨(R u56 Z2737 56),(R Z6610 u104 104),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z267,Z4079,Z267,Z267⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5078 u20 20) u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u56 Z2047 56),Z5802,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2976 124),Z6843,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z498,(R Z4232 u79 79),Z498,Z498⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5215 u79 79),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),Z6148,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 Z3268 62),Z7238,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z718 u80 80),Z4528,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5345 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6432,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,Z7390,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R Z7707 u104 104),(R u65 Z70 65)⟩,⟨Z1138,Z4979,Z1138,Z1138⟩,⟨(R Z1867 u104 104),Z5597,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2789 56),Z6673,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z292,Z4130,Z292,Z292⟩,⟨Z1321,Z5103,Z1321,Z1321⟩,⟨(R u108 Z2164 108),Z5990,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3032 124),Z6874,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z524,(R (R Z4276 u20 20) u84 84),Z524,Z524⟩,⟨(R u29 Z1470 29),(R Z5238 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6212,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3321,Z7278,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z793 16),Z4599,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1647,(R (R Z5376 u20 20) u84 84),Z1647,Z1647⟩,⟨(R u49 Z2531 49),Z6473,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3582,Z7509,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,Z7754,(R u65 Z117 65)⟩,⟨Z1158,Z5006,Z1158,Z1158⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨(R u56 Z2844 56),Z6712,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u103 Z342 103),Z4164,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1357,Z5138,Z1357,Z1357⟩,⟨(R u108 Z2220 108),Z6034,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3093 124),Z6954,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4328,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1494 93),(R Z5268 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6272,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z7331,Z3359,Z3359⟩⟩,⟨⟨Z927,Z4908,Z927,Z927⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6512,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3641,Z7536,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,Z7618,(R u65 Z24 65)⟩,⟨Z988,(R Z4936 u79 79),Z988,Z988⟩,⟨(R u103 Z1798 103),Z5494,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 Z2662 124),(R Z6572 u104 104),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4058 u20 20) u84 84),Z7834,(R u72 Z185 72)⟩,⟨Z1198,(R Z5062 u79 79),Z1198,Z1198⟩,⟨(R u103 Z2016 103),Z5732,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2866 56),Z6801,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z469,(R Z4209 u79 79),Z469,Z469⟩,⟨Z1406,(R (R (R Z5197 u20 20) u79 79) u84 84),Z1406,Z1406⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6088,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R Z3234 u61 61),Z7166,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u108 Z607 108),Z4466,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1532 93),(R (R Z5327 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),Z6400,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3465,Z7361,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7679,(R u1 Z42 1)⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨(R Z1840 u44 44),Z5542,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6620 u104 104),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u72 Z276 72),Z4095,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1267 29),(R (R Z5083 u20 20) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2115 109),Z5846,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R Z6848 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z504,(R Z4250 u79 79),Z504,Z504⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5222 u79 79),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z6156,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R u56 Z3278 56) 62),Z7247,(R u62 (R u56 Z3278 56) 62),(R u62 (R u56 Z3278 56) 62)⟩⟩,⟨⟨Z722,Z4535,Z722,Z722⟩,⟨(R u93 Z1590 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6442,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,Z7491,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,Z7726,(R u1 Z89 1)⟩,⟨Z1142,Z4984,Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z5608,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2796 56),Z6680,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z314,Z4138,Z314,Z314⟩,⟨Z1330,Z5108,Z1330,Z1330⟩,⟨(R u108 Z2178 108),(R Z5998 u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3079 124),Z6903,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z536,(R (R Z4286 u20 20) u84 84),Z536,Z536⟩,⟨(R u29 Z1477 29),(R Z5246 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z6220,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,Z7307,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4651,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1655 u80 80),(R (R Z5385 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),Z6480,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3591,Z7513,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R Z7770 u104 104),(R u65 Z127 65)⟩,⟨Z1167,Z5014,Z1167,Z1167⟩,⟨Z1947,Z5671,Z1947,Z1947⟩,⟨(R u56 Z2848 56),Z6754,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u72 Z391 72),Z4172,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1362,Z5143,Z1362,Z1362⟩,⟨Z2235,Z6046,Z2235,Z2235⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7029,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z568,Z4336,Z568,Z568⟩,⟨(R u93 Z1498 93),(R Z5278 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),Z6288,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3376,Z7338,Z3376,Z3376⟩⟩,⟨⟨(R Z933 u84 84),Z4912,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z6524,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3647,(R Z7541 u104 104),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31611 ok31611)
