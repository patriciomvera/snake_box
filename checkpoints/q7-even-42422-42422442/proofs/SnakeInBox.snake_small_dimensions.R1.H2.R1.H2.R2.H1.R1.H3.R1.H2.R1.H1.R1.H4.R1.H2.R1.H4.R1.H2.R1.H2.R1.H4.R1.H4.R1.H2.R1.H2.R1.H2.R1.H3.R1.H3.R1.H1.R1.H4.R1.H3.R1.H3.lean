import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s31948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 17181376568) (lf 57349)) (node (lf 7969822186296669536392) (lf 9371909838938003128336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592311) (lf 8265006135112823734324) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 140754334187576) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13356032135) (lf 878287699444989976) (lf 1153055656032239652) (lf 13356032135)) (node (lf 57727112241189) (lf 6420178592157042720796) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 1130531058946473992) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 1130538762775740532) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 117660831105064) (lf 1153051259327840312) (lf 96216999387271)) (node (lf 3154452497) (lf 7895981169550786134046) (lf 3154452497) (lf 3154452497)) (node (lf 130855843971214) (lf 1130493676355878932) (lf 130855843971214) (lf 130855843971214)) (node (lf 140204310323383) (lf 1153040260990173192) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117110136283269) (lf 7895891089861657165840) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 954873077803057192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 16375832692) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 7674728321559367811092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3309929) (lf 129756331606096) (lf 1204363)) (node (lf 990895282651873420) (lf 7822131139562495524888) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 7896161326730020814902) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 140750642962500) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 878288799225069596) (lf 7969885243834116915238) (lf 84122371432581)) (node (lf 57728185999369) (lf 6641602571436743295004) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 1130493675819008012) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 8559955857719852957704) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898509) (lf 810743601377476654) (lf 1153040265150922822) (lf 44531361898509)) (node (lf 12282405043) (lf 7084369466302363254814) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 1071941933398343700) (lf 15101206673) (lf 15101206673)) (node (lf 16443580633) (lf 1153011673955860492) (lf 16443580633) (lf 16443580633))) (node (node (lf 84023517546408279781031942) (lf 6715326490739862650896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11511056563710483300376) (lf 7822230229749414133804) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123709622509721) (lf 1044925283906158628) (lf 123709622509721) (lf 123709622509721)) (node (lf 3424537) (lf 1153011674626949142) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 135255903092846) (lf 4630814725)) (node (lf 1466531) (lf 8264916047727113371672) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 8265105225299742343240) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 140754334302278) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 963859940924637212) (lf 1153051258119880742) (lf 1155085)) (node (lf 130304812884133) (lf 9371756723147742019612) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502109321) (lf 1098963530625744908) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577896691) (lf 135249057988616) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358941237384) (lf 954863187500105782) (lf 114358941237384) (lf 114358941237384)) (node (lf 103916265447573) (lf 8265105202209998159902) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530437) (lf 936833944711200790) (lf 119311307530437) (lf 119311307530437)) (node (lf 25502318652) (lf 1153022669206519822) (lf 25502318652) (lf 25502318652))) (node (node (lf 118209782145159) (lf 1143993478645350416) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 8265105209906579554348) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403)) (node (lf 3227943) (lf 8707836062781040951318) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 107212047712272) (lf 7969822192339821985828) (lf 4764803079)) (node (lf 1368103) (lf 7379562404179991855128) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 16845438984) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1130537661385048152) (lf 16577798375) (lf 16577798375))) (node (node (lf 11611021453) (lf 1008895937332641822) (lf 9076689898154307928120) (lf 11611021453)) (node (lf 96218744414351) (lf 9371954881531346681884) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906513037) (lf 891797947900542990) (lf 15906513037) (lf 15906513037)) (node (lf 69826975031351) (lf 7969822176946659196936) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 963886881576763476) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 1008901980485435432) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 12349300792) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304291655872) (lf 134150351650836) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 48932092846101) (lf 9371756716550672252944) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575925) (lf 9371810776238875213870) (lf 4362575925) (lf 4362575925)) (node (lf 193520556769360) (lf 882806692436803640) (lf 193520556769360) (lf 193520556769360)) (node (lf 3506497) (lf 101166210285606) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3293529) (lf 127556503011396) (lf 155655)) (node (lf 1302683) (lf 6346382606463792283672) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 8265042163909842763828) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1130517868833275972) (lf 1876163) (lf 1876163))) (node (node (lf 40133852274697) (lf 783715955561054232) (lf 7969822193439333613606) (lf 40133852274697)) (node (lf 31338833174537) (lf 7822131141761518780444) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 1098963530357309448) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126030764565946538) (lf 6124949611188743929864) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 11745239183) (lf 139651063988264) (lf 9076897063737167347768) (lf 11745239183)) (node (lf 385041) (lf 7084333437505344225310) (lf 385041) (lf 385041)) (node (lf 6510223433) (lf 1130504671472320532) (lf 6510223433) (lf 6510223433)) (node (lf 16577896681) (lf 78074720927756) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822230218758660702340) (lf 702640709391581200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 963886874261880872) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 2097307) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 8560226080294565445652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3195253) (lf 17181573200) (lf 1597587)) (node (lf 105014031999119) (lf 810731499300388888) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 7822320312737077985344) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 972886381565771846) (lf 7047258149) (lf 7047258149))) (node (node (lf 684626317392527492) (lf 878296495806578716) (lf 9076689888258703278118) (lf 684626317392527492)) (node (lf 11745468587) (lf 7895981168451274506268) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 1130511268005314572) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718383) (lf 7674521149379438624776) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140957193) (lf 900815593925050414) (lf 1153040265822011472) (lf 1140957193)) (node (lf 16308953267) (lf 9371765731446508404766) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 10403102742) (lf 14295916691) (lf 14295916691)) (node (lf 17248886969) (lf 1153022669072302092) (lf 17248886969) (lf 17248886969))) (node (node (lf 87421443301511) (lf 7895918111459421437968) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719513) (lf 7896026213243641315372) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622493385) (lf 1071946881670430756) (lf 123709622493385) (lf 123709622493385)) (node (lf 3490077) (lf 9076545764274534137878) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 17181884534) (lf 13221568645)) (node (lf 88255274414894044227608610) (lf 7822203197156533583896) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940559313576148996) (lf 9371909876321398472788) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041038983332) (lf 1130531063778312272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887652990688889487364) (lf 1144021518205829148) (lf 9076897053841562697766) (lf 9887652990688889487364)) (node (lf 1062944631225090188) (lf 7896071240443822080028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035209) (lf 140747891376140) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852679253) (lf 1153011673687425032) (lf 7852679253) (lf 7852679253))) (node (node (lf 1234013787166769171) (lf 900825483422752832) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 134702591025301) (lf 810742494416699432) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 1044920335768289302) (lf 134704738771141) (lf 134704738771141)) (node (lf 1720444884563640382) (lf 6789077440436839301140) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7896026202252887867526) (lf 7895981161854204739600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 7084360467899201519662) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 1130522264866586662) (lf 1843421) (lf 1843421)) (node (lf 3375413) (lf 91270471270436) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 878297594512916496) (lf 9076626836764408348708) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 9371810764144247308312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1130494775062216712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1130533264412213352) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 95668450738216) (lf 8781587028970692018232) (lf 11611119757)) (node (lf 131403384938639) (lf 819741997224230942) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611341) (lf 1130522263255973902) (lf 15906611341) (lf 15906611341)) (node (lf 13798732086115580952630) (lf 9002839845076273135624) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 117108257235091) (lf 1144030866671910996) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 900818886352863272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415315) (lf 13288824902) (lf 135804250415315) (lf 135804250415315)) (node (lf 3219847) (lf 9002749779680795328532) (lf 3219847) (lf 3219847))) (node (node (lf 84122774184073) (lf 7379562399781945344016) (lf 84122774184073) (lf 84122774184073)) (node (lf 499765) (lf 7896161322331974303790) (lf 499765) (lf 499765)) (node (lf 141302345441489) (lf 936849887965347896) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195205) (lf 118758396592166) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 114362497499206) (lf 1106053)) (node (lf 156134677913620) (lf 7822122132363240767512) (lf 156134677913620) (lf 156134677913620)) (node (lf 8523341855) (lf 9371909858729212428340) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547))) (node (node (lf 79791760533807327459983364) (lf 900809545872900120) (lf 9002839861568947552294) (lf 79791760533807327459983364)) (node (lf 2751766537) (lf 774704900767809564) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852101) (lf 140747891343368) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 5534689829625983565832) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938911367) (lf 819749701120606252) (lf 1153030369411907652) (lf 96217938911367)) (node (lf 4362444817) (lf 8264925058224903012382) (lf 4362444817) (lf 4362444817)) (node (lf 1712329) (lf 1130512368053829652) (lf 1712329) (lf 1712329)) (node (lf 17249001689) (lf 107761535320076) (lf 17249001689) (lf 17249001689))) (node (node (lf 17044108140563) (lf 7379400270195359711248) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558569) (lf 1144031961552699432) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210438565960) (lf 828752501791981604) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244303) (lf 107762206408726) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3211639) (lf 135254426697816) (lf 1409359877)) (node (lf 104464276209806) (lf 954846689523728408) (lf 104464276209806) (lf 104464276209806)) (node (lf 1153027620231151800) (lf 8265096213702441074752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1130533262130511942) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803498022609030) (lf 878300893853155356) (lf 1153035864956862502) (lf 900803498022609030)) (node (lf 15772016811) (lf 6715398554930970476572) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 972862741059141644) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944145) (lf 91268592222216) (lf 7449944145) (lf 7449944145))) (node (node (lf 79724190736521) (lf 819754099167117364) (lf 8781713142954398154832) (lf 79724190736521)) (node (lf 64324987412501) (lf 8265006123018195828766) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 747682760361295894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153056760913395896) (lf 90169483231246) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 118207768879239) (lf 783705503087001616) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526453) (lf 8265006130714777223212) (lf 12953526453) (lf 12953526453)) (node (lf 14564368537) (lf 1107975678689460260) (lf 14564368537) (lf 14564368537)) (node (lf 3178789) (lf 9076626829067826954262) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 99517413499013) (lf 6715425574329711493144) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369576645) (lf 1130480481410842632) (lf 15369576645) (lf 15369576645)) (node (lf 7047274567) (lf 1130537660848177232) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 878296495940796446) (lf 7969876246530466807864) (lf 95118293049483)) (node (lf 1433647) (lf 7896107269240841109532) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 10403037198) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13724904574675183108148) (lf 7969741112153366380552) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161207443) (lf 1008913531800387648) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 963864884028997672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 1098963531296833558) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153061709118619886) (lf 91269397528596) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 13745439023113) (lf 7084333429808762830864) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 7379517380278345973806) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 1130533259983028262) (lf 1810589) (lf 1810589)) (node (lf 3178809) (lf 114360215797796) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134560903) (lf 954852740864573456) (lf 8560181053094384680996) (lf 10134560903)) (node (lf 819750800901554310) (lf 7896161310237346398232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503909063) (lf 1130511267736879112) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 1108013062084804712) (lf 15503777959) (lf 15503777959))) (node (node (lf 81604190059559036492267526) (lf 100066497314856) (lf 8707836081472738623544) (lf 81604190059559036492267526)) (node (lf 1071961176664260750) (lf 963857187447570462) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 129757137731724) (lf 1130534357884059662) (lf 129757137731724) (lf 129757137731724)) (node (lf 17114783975) (lf 7674728314962298044424) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321931657349) (lf 5829855753602429288464) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 864791188308672552) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 14496784472) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 9076545763175022510100) (lf 3318163) (lf 3318163))) (node (node (lf 119307280507017) (lf 9371810759746200797200) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559221) (lf 9371909855430677545006) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652176) (lf 1044936279022436408) (lf 140752589652176) (lf 140752589652176)) (node (lf 3342661) (lf 17181229094) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 135253218738246) (lf 1597573)) (node (lf 121506572181645) (lf 711652306692849688) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 8265006136212335362102) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 1098986071620747332) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869320014209028) (lf 1008913529116033048) (lf 7969876236634862157862) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 963856087935942684) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 698140415009931276) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735087) (lf 7231790284410349322248) (lf 8523735087) (lf 8523735087))) (node (node (lf 6420178585566483398790) (lf 963877534184423468) (lf 1153051260133146692) (lf 6420178585566483398790)) (node (lf 532521) (lf 7822230222052832739358) (lf 532521) (lf 532521)) (node (lf 14027399313) (lf 1130522263658627092) (lf 14027399313) (lf 14027399313)) (node (lf 16577667257) (lf 127552744914956) (lf 16577667257) (lf 16577667257))) (node (node (lf 30238650327059) (lf 711647908646338576) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542169) (lf 7822203208151649861676) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384981) (lf 891802896575283236) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 127553416003606) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3309943) (lf 135255500439656) (lf 2483134469)) (node (lf 352291) (lf 6420241640352802766872) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 9371954901322555981888) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885787659) (lf 878307490923020316) (lf 9002983976757023670310) (lf 2885787659)) (node (lf 7315234853) (lf 9371729701549977747484) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 1062934733606715404) (lf 128106595147913) (lf 128106595147913)) (node (lf 893033) (lf 114358336749576) (lf 893033) (lf 893033))) (node (node (lf 79724123619464) (lf 963869287243235380) (lf 1153052360986968152) (lf 79724123619464)) (node (lf 64324987297813) (lf 9371846796239801221150) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 882790749182656534) (lf 64327403610133) (lf 64327403610133)) (node (lf 2089211) (lf 135249460641806) (lf 2089211) (lf 2089211))) (node (node (lf 118209782145171) (lf 900799095143464976) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 8265042159511796252716) (lf 516147) (lf 516147)) (node (lf 8265118743802991411352) (lf 1130504672680280102) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3309861) (lf 1153029266813255702) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 878287698908119056) (lf 9076545771971115532324) (lf 1105927)) (node (lf 1026919682631049378) (lf 9371756720948718764056) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15369674949) (lf 1130484879457419272) (lf 15369674949) (lf 15369674949)) (node (lf 7986798663) (lf 1130531064315183192) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 954852741804097566) (lf 7969885253729721565240) (lf 95117487743109)) (node (lf 7449468943) (lf 8265096193911231774748) (lf 7449468943) (lf 7449468943)) (node (lf 15906513093) (lf 747682759824424974) (lf 15906513093) (lf 15906513093)) (node (lf 16443547829) (lf 9076545756577952743432) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 1008916280780783688) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 819750793317302312) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 11007123492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067233) (lf 114359142055956) (lf 17249067233) (lf 17249067233))) (node (node (lf 48929945346057) (lf 9371729694952907980816) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056363) (lf 7379562416274619760686) (lf 2056363) (lf 2056363)) (node (lf 1040471) (lf 1130537658029604902) (lf 1040471) (lf 1040471)) (node (lf 3506491) (lf 130852890460196) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 1008913528579162128) (lf 1153040262869221412) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 9371909843336049639448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1130517864806744072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 1130537662727225452) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365067) (lf 109964249595944) (lf 1153040264211398712) (lf 87420906365067)) (node (lf 4362461229) (lf 6641602572536254922782) (lf 4362461229) (lf 4362461229)) (node (lf 16040730767) (lf 1130485979774369812) (lf 16040730767) (lf 16040730767)) (node (lf 16577650871) (lf 8560181037701221892104) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108257235077) (lf 6641512492847125954576) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 900825483422728232) (lf 105015642742935) (lf 105015642742935)) (node (lf 972895731106496662) (lf 15838961772) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178761) (lf 9002839851673342902292) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007049) (lf 9371846788543219826704) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058205) (lf 8264961099116549947444) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 1130534360702631992) (lf 827427) (lf 827427)) (node (lf 3260743) (lf 118759604551736) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 108864805060676) (lf 90117)) (node (lf 972878684850667656) (lf 9371954874934276915216) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592303) (lf 9371810779537410097204) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581))) (node (node (lf 7305658333200028598407) (lf 734173610880778264) (lf 7231952430489609371686) (lf 7305658333200028598407)) (node (lf 3825541159) (lf 6641539521041959993372) (lf 3825541159) (lf 3825541159)) (node (lf 40136939708425) (lf 1130533257969762312) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 140753998405750) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 123156241842216) (lf 9003083065844430651448) (lf 9731956871)) (node (lf 385065) (lf 8264916051025648255006) (lf 385065) (lf 385065)) (node (lf 15973613710) (lf 747682760227078164) (lf 15973613710) (lf 15973613710)) (node (lf 140204310192311) (lf 1153049057083326472) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6641530511650192507012) (lf 8264825971336519286800) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 963880277192015912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 16846323828) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 8560172037099036901396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3244399) (lf 130855843250256) (lf 1335435)) (node (lf 8117414155484147122316) (lf 7895918115857467949080) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 8265096208204882935862) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 140754334285892) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499205) (lf 89620666974236) (lf 8707755006783841157158) (lf 110510650499205)) (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 747682759690207244) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718439) (lf 82472499068936) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973577) (lf 819750800632234030) (lf 1153049061244076102) (lf 1140973577)) (node (lf 12148170899) (lf 7379517371482252951582) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 1130537656821645332) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443580601) (lf 7305658327697637818380) (lf 16443580601) (lf 16443580601))) (node (node (lf 87421443301523) (lf 7084261372214724771856) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 8264952087519248678956) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384969) (lf 1130531060825522212) (lf 14564384969) (lf 14564384969)) (node (lf 3375389) (lf 7674593214670058078230) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 17181818990) (lf 9463472261)) (node (lf 1351717) (lf 9371720692151699734552) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9371909869724328706120) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 972891879123910736) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 963877533110681628) (lf 9003083055948826001446) (lf 24740957921293)) (node (lf 130303739076749) (lf 8264961085922410414108) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 1130537656284774412) (lf 128106595131529) (lf 128106595131529)) (node (lf 16309182643) (lf 17180983304) (lf 16309182643) (lf 16309182643))) (node (node (lf 114358941221000) (lf 1144014371850010678) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702859493557) (lf 9371909846634584522782) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530389) (lf 1130517865746268182) (lf 119311307530389) (lf 119311307530389)) (node (lf 25502253116) (lf 1153040261392826382) (lf 25502253116) (lf 25502253116))) (node (node (lf 6715326495144419672198) (lf 6420241635954756255760) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 9371909854331165917228) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 936839992360697894) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 1153040261929697302) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543626759) (lf 774708755769425936) (lf 8560118002699601379364) (lf 1543626759)) (node (lf 30239724216359) (lf 7822284261949826400280) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504451858498) (lf 738675560167014408) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 1130538760896692312) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 1144003926154002462) (lf 1153030368606601272) (lf 95118293049477)) (node (lf 131403384971431) (lf 774706000279437342) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906611397) (lf 1130512367651176462) (lf 15906611397) (lf 15906611397)) (node (lf 13798732086116386390102) (lf 8560117987306438590472) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 83418980840614172431630340) (lf 1008922875703066708) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 1144009971319816232) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 16845832248) (lf 65426915254295) (lf 65426915254295)) (node (lf 3162371) (lf 135249863294996) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846089) (lf 7379517363785671557136) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 7822320302841473335342) (lf 4362575901) (lf 4362575901)) (node (lf 123709890961617) (lf 1130511270958104632) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522881) (lf 107763280150566) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548871) (lf 3342681) (lf 134153572876356) (lf 548871)) (node (lf 1269907) (lf 6420169582758764707864) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 9371846808334429126708) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 972885282054144068) (lf 1876131) (lf 1876131))) (node (node (lf 40134926016521) (lf 810737553325326360) (lf 8560118003799113007142) (lf 40134926016521)) (node (lf 57728185999399) (lf 7895918118056491204636) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 1130537656016338952) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 7969624018563054534664) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 783720904101576748) (lf 1153055657374416952) (lf 96217938911371)) (node (lf 4362444841) (lf 7379481342685233922078) (lf 4362444841) (lf 4362444841)) (node (lf 53331750363153) (lf 882790749048438804) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896665) (lf 81373255860236) (lf 16577896665) (lf 16577896665))) (node (node (lf 7822230220957683957892) (lf 6420169578360718196752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 1008922871206674472) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 2097403) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 9003056024455457079316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 127557845188696) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 819738698689347608) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728441) (lf 7896107289032050409536) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 1130522267014070342) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379382255801213173892) (lf 783715955829489692) (lf 1153030367398641702) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 8264916049926136627228) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 891797947766325260) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696983726) (lf 7969669054559328321544) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361882121) (lf 900815587818102830) (lf 8707908152260916215888) (lf 44531361882121)) (node (lf 16308920467) (lf 7379562407478526738462) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 16845553686) (lf 16309215443) (lf 16309215443)) (node (lf 17248755897) (lf 1153040261258608652) (lf 17248755897) (lf 17248755897))) (node (node (lf 100615985504407) (lf 8264852992934283558928) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526455) (lf 8264961094718503436332) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 1130534359360454692) (lf 15101272277) (lf 15101272277)) (node (lf 3522845) (lf 7674674279463350894614) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 6789149506826970382372) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 7895990173451506008088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 9371954912317672259668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1130533262801600592) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 89620801191966) (lf 1153055656166457382) (lf 86321394720907)) (node (lf 1062952877763674252) (lf 8265006121918684200988) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906121) (lf 140754333827084) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852679221) (lf 6789149491433807593480) (lf 7852679221) (lf 7852679221))) (node (node (lf 10134659219) (lf 900827140743299136) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 819749693805658152) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 1130531059885998102) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304358953199) (lf 7674521155976508391444) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7896026205551489900678) (lf 8264916043329066860560) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 7896017207143898185774) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1044926383417786406) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 101166076067876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 810737552788455440) (lf 1153022670682914852) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 7822320290746845429784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 828747552714588168) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 1071984265065775208) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 107214061027368) (lf 9002947957855609290808) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 864777994169024542) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 129757137731780) (lf 1044920335231418382) (lf 129757137731780) (lf 129757137731780)) (node (lf 17114783987) (lf 9076626821371245559816) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516339626131) (lf 1144031964036055126) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 954862082686615592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 16845946950) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 6789149498030877360148) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462613) (lf 7822284257551779889168) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 8265096203806836424750) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214430691536) (lf 1130517868027969592) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227973) (lf 127554489745446) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 118760544075846) (lf 1138821)) (node (lf 156134677913612) (lf 7895909108658213191704) (lf 156134677913612) (lf 156134677913612)) (node (lf 12953575607) (lf 9371954894725486215220) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605864921497911300) (lf 900827138058944536) (lf 9076626837863919976486) (lf 79791760605864921497911300)) (node (lf 7046766629) (lf 810733698323644444) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874309) (lf 140754333794312) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 81372987424776) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671480967) (lf 864785697394393132) (lf 8560226106682844512324) (lf 10671480967)) (node (lf 532525) (lf 9371729702649489375262) (lf 532525) (lf 532525)) (node (lf 1843409) (lf 936833944576983060) (lf 1843409) (lf 1843409)) (node (lf 17249001657) (lf 108861046964236) (lf 17249001657) (lf 17249001657))) (node (node (lf 30238650343447) (lf 7822122127965194256400) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 1144037459110920232) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691760790363645214744) (lf 1130504672546062372) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3490067) (lf 108861718052886) (lf 3490067) (lf 3490067)))) (node (node (node (lf 2483101701) (lf 3228023) (lf 17181638744) (lf 2483101701)) (node (lf 855771350710796430) (lf 963853888912687128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922748) (lf 9371900858127027437632) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 1071965573368102982) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803498022609028) (lf 819744752848519196) (lf 8560262118987189125158) (lf 900803498022609028)) (node (lf 1417261) (lf 7084333436405832597532) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1130522263121756172) (lf 114912455614601) (lf 114912455614601)) (node (lf 909417) (lf 101164197019656) (lf 909417) (lf 909417))) (node (node (lf 114908697059469) (lf 864790095440904244) (lf 1153055658985029712) (lf 114908697059469)) (node (lf 31339638464533) (lf 9371810767442782191646) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1130494776001740822) (lf 1744981) (lf 1744981)) (node (lf 1108019664322756792) (lf 101164599672846) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 118209782161559) (lf 810727101253877776) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 9371810775139363586092) (lf 12416622745) (lf 12416622745)) (node (lf 15101272265) (lf 1130538757407031332) (lf 15101272265) (lf 15101272265)) (node (lf 3195173) (lf 1153022669743390742) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 107212852977692) (lf 8707610890496253411364) (lf 13221666949)) (node (lf 125906229502117) (lf 7084360455804573614104) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495621) (lf 698136016694919176) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 1130538760359821392) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246859) (lf 783715955963707422) (lf 8560172056890246201400) (lf 10537246859)) (node (lf 3154468903) (lf 8265042150715703230492) (lf 3154468903) (lf 3154468903)) (node (lf 8560262138234951729288) (lf 16845488142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443662549) (lf 8707610875103090622472) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 954873083104755784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1008900880973791272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 1130537656955863062) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153061709118619838) (lf 101165002326036) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 31337759301653) (lf 7379481334988652527632) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 7896026214343152943150) (lf 1466523) (lf 1466523)) (node (lf 794711) (lf 1071947981182058534) (lf 794711) (lf 794711)) (node (lf 3211577) (lf 118758262374436) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208302727) (lf 954870333050617872) (lf 1153030367264423972) (lf 11208302727)) (node (lf 1035927981531652258) (lf 8265096191712208519192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430036103) (lf 891797947497889800) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 1130538761970434152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961376916589078724614) (lf 105564055535656) (lf 8781623057767711047736) (lf 9961376916589078724614)) (node (lf 1071961176664227982) (lf 1008893184392364062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 129757137633420) (lf 1130538755930636302) (lf 129757137633420) (lf 129757137633420)) (node (lf 17114783959) (lf 8560172030501967134728) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516339658901) (lf 684626310882066448) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 900819985864507432) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 16846094424) (lf 135804116164759) (lf 135804116164759)) (node (lf 3350935) (lf 7231952420594004721684) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007063) (lf 7822320286348798918672) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559213) (lf 9371954891426951331886) (lf 12953559213) (lf 12953559213)) (node (lf 140752589619408) (lf 1130531062167699512) (lf 140752589619408) (lf 140752589619408)) (node (lf 3162439) (lf 107764488110136) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 17181491270) (lf 1204359)) (node (lf 846763051944411276) (lf 6346391613663047041048) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 7896107283534492270646) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1130537660042870852) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 1144003925751349272) (lf 8781532975879558823974) (lf 84122371432583)) (node (lf 3825541129) (lf 1008892084880736284) (lf 3825541129) (lf 3825541129)) (node (lf 57729259970569) (lf 10403020812) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538450182190) (lf 7305577260705321746440) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1187857) (lf 1008900885470511148) (lf 1153055658179723332) (lf 1187857)) (node (lf 335889) (lf 7896017198347805163550) (lf 335889) (lf 335889)) (node (lf 15101206673) (lf 1044920335634071572) (lf 15101206673) (lf 15101206673)) (node (lf 17248985321) (lf 135249326424076) (lf 17248985321) (lf 17248985321))) (node (node (lf 47830836371475) (lf 6346391609265000529936) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638497305) (lf 7895990184446622285868) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441764505) (lf 1130512369127571492) (lf 119311441764505) (lf 119311441764505)) (node (lf 3277079) (lf 130851950936086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3342711) (lf 17181769832) (lf 4630618117)) (node (lf 1351843) (lf 7084324427007554584600) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 7896161336625625464904) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1107994370387132486) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 900827138327379996) (lf 9076770953051996094502) (lf 9597722763)) (node (lf 7315234829) (lf 7084360458003596869660) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035269) (lf 1130533258238197772) (lf 128107132035269) (lf 128107132035269)) (node (lf 893009) (lf 118756383326216) (lf 893009) (lf 893009))) (node (node (lf 936828446616682632) (lf 1008905283517022260) (lf 1153055659521900632) (lf 936828446616682632)) (node (lf 93089501971846011145191444) (lf 7896161313535881281566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1130511268676403222) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 17181032462) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488007) (lf 954842291477217296) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 9371846803936382615596) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 882796796832153638) (lf 1810643) (lf 1810643)) (node (lf 3326245) (lf 7969930271034297679894) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 734173610343907344) (lf 1153012775078117412) (lf 1006706695)) (node (lf 1026915284114751620) (lf 7084369463003828371480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295801989) (lf 698140414741495816) (lf 14295801989) (lf 14295801989)) (node (lf 7986798631) (lf 1130533263338471512) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731940485) (lf 954870333990141982) (lf 8707755016679445807160) (lf 9731940485)) (node (lf 25841409253391) (lf 9371900838335818137628) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027366541) (lf 828747553117241358) (lf 14027366541) (lf 14027366541)) (node (lf 16443416757) (lf 1153012773199069192) (lf 16443416757) (lf 16443416757))) (node (node (lf 46731190542357) (lf 1144024267454660680) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 864786790262095912) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 16845668388) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249067201) (lf 118757188632596) (lf 17249067201) (lf 17249067201))) (node (node (lf 48932092846103) (lf 7379508356586416799760) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056347) (lf 7822284274044454305838) (lf 2056347) (lf 2056347)) (node (lf 712735) (lf 1130538757541249062) (lf 712735) (lf 712735)) (node (lf 3350935) (lf 134151425392676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 1144003925214478352) (lf 8707908128071660404772) (lf 13355835527)) (node (lf 2751782949) (lf 9371954879332323426328) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 972862740790706184) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 140754334613612) (lf 15638257865) (lf 15638257865))) (node (node (lf 96216999387275) (lf 116559171977256) (lf 8707908139066776682552) (lf 96216999387275)) (node (lf 3154485265) (lf 7084324430306089467934) (lf 3154485265) (lf 3154485265)) (node (lf 16040648847) (lf 10403086356) (lf 16040648847) (lf 16040648847)) (node (lf 140204310421719) (lf 1153030365385375752) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136316053) (lf 7084234350616960499728) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 963875879145439272) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068054) (lf 16846258284) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211529) (lf 9076626827968315326484) (lf 3211529) (lf 3211529))) (node (node (lf 828746454143238280) (lf 8265096187314162008080) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 9371765743541136310324) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 1130537659237564472) (lf 942183) (lf 942183)) (node (lf 3293511) (lf 127555697705016) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 114362363281476) (lf 155653)) (node (lf 972878684850651272) (lf 5829873772398985314328) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592287) (lf 7822320306140008218676) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349))) (node (node (lf 1122313) (lf 89620398538776) (lf 7305739406784581795878) (lf 1122313)) (node (lf 2751782921) (lf 7084261378811794538524) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852103) (lf 1071941932593037320) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726059) (lf 140754334695542) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 123158389325864) (lf 9076870042139403075640) (lf 96217938927759)) (node (lf 4362461201) (lf 9371720695450234617886) (lf 4362461201) (lf 4362461201)) (node (lf 15973531790) (lf 1130494775867523092) (lf 15973531790) (lf 15973531790)) (node (lf 9372058511608756486326) (lf 1153051256106614792) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7822122132367603810436) (lf 9371630615761105649680) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 1008916274136809512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 16510050422) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 7674737328758622568468) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3285391) (lf 134154378182736) (lf 1597579)) (node (lf 2080563215) (lf 8264852997332330070040) (lf 2080563215) (lf 2080563215)) (node (lf 17114325151) (lf 8265105215404137693238) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 936857584546742342) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 107212853018652) (lf 8781541983078813581350) (lf 110511187370117)) (node (lf 3154485291) (lf 7379472334386467536924) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485861384) (lf 828747552983023628) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773452463) (lf 6789077433839769534472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898505) (lf 864786796906020910) (lf 1153051260267364422) (lf 44531361898505)) (node (lf 16308936883) (lf 7896026205547059920926) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1130538756333289492) (lf 14430150867) (lf 14430150867)) (node (lf 16443449529) (lf 7305739392490930634764) (lf 16443449529) (lf 16443449529))) (node (node (lf 100615582834835) (lf 7379409277394614468624) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 9371756731943835041836) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441666201) (lf 1062939682415673380) (lf 119311441666201) (lf 119311441666201)) (node (lf 3391773) (lf 7969741119849947774998) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 135256305746036) (lf 10000343173)) (node (lf 29140078370853) (lf 7084333434206809341976) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9371954905720602493000) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1130522267685158992) (lf 16443547813) (lf 16443547813))) (node (node (lf 80999653353768227677749252) (lf 1008913529384468508) (lf 9076870032243798425638) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 7379562406379015110684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668971721) (lf 1107970729880502284) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224480056519836713138) (lf 6125057697579801018376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 1144021519950659638) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 9371954882630858309662) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 972862741730230294) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914994790460) (lf 82473304375316) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7895918115861830975622) (lf 7084324422609508073488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 9371954890327439704108) (lf 1548443) (lf 1548443)) (node (lf 137453719142554) (lf 1130517866820010022) (lf 137453719142554) (lf 137453719142554)) (node (lf 3326247) (lf 1153051257046138902) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 774698305241579536) (lf 8707691955289546227748) (lf 2617368583)) (node (lf 56628540153895) (lf 7896071238244798824472) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027664485213765386246) (lf 1130493675550572552) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 140751985139800) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246853) (lf 94568939094056) (lf 7969930289725995352120) (lf 10537246853)) (node (lf 105015105872015) (lf 783713199668396062) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832672909) (lf 936833944174329870) (lf 14832672909) (lf 14832672909)) (node (lf 13798732086116386258998) (lf 8707691939896383438856) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 86321931657363) (lf 1008922877850550356) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 819754091852234792) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 13154607172) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 17181081620) (lf 3187075) (lf 3187075))) (node (node (lf 10330428896601853558792) (lf 8264961079325340647440) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 532541) (lf 7896107279136445759534) (lf 532541) (lf 532541)) (node (lf 141302345474265) (lf 891813891691561016) (lf 141302345474265) (lf 141302345474265)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 135253084520516) (lf 155659)) (node (lf 1269899) (lf 7084252369413516525592) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 8265096207105371308084) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1130522266879852612) (lf 1925351) (lf 1925351))) (node (node (lf 40134926082057) (lf 819744752580083736) (lf 8707691956389057855526) (lf 40134926082057)) (node (lf 57727112241161) (lf 8264852999531353325596) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 1107970729612066824) (lf 48933166964745) (lf 48933166964745)) (node (lf 893035) (lf 9076428662987640897544) (lf 893035) (lf 893035))) (node (node (lf 10671480971) (lf 878297596391964716) (lf 7674737355146901635140) (lf 10671480971)) (node (lf 3020234769) (lf 7822203200455068467230) (lf 3020234769) (lf 3020234769)) (node (lf 5436416017) (lf 1130511268542185492) (lf 5436416017) (lf 5436416017)) (node (lf 16577896633) (lf 90169349013516) (lf 16577896633) (lf 16577896633))) (node (node (lf 7822230220957885309060) (lf 6641530507245635469328) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772813353) (lf 1144030862041055272) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332377) (lf 747687708499165220) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162383) (lf 1153055654958497812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3309941) (lf 129756868477016) (lf 1089541)) (node (lf 87421510402190) (lf 864774695634141208) (lf 87421510402190) (lf 87421510402190)) (node (lf 106115624304824) (lf 8265042170506912530496) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 1044943975603830854) (lf 7315693605) (lf 7315693605))) (node (node (lf 900799099506311300) (lf 878297595318222876) (lf 7969930279830390702118) (lf 900799099506311300)) (node (lf 15772000427) (lf 9371720694350722990108) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 1130512367516958732) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976937) (lf 8559964864919107715080) (lf 7449976937) (lf 7449976937))) (node (node (lf 5435957261) (lf 900827139535339566) (lf 8781695128555888640080) (lf 5435957261)) (node (lf 8929043885775664726162) (lf 7822284265248361283614) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 738675561106538518) (lf 14430134419) (lf 14430134419)) (node (lf 15638143161) (lf 81373390077966) (lf 15638143161) (lf 15638143161))) (node (node (lf 118208171548823) (lf 9371657637358869921808) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 7379562415175108132908) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 1098968479434702884) (lf 14564368585) (lf 14564368585)) (node (lf 3359007) (lf 7969822184643240591382) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 8264925054926368129048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940565910645915652) (lf 9371954913417183887446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 1071971070926241872) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 107212987236382) (lf 7305793459875714990136) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 9371810766343270563868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769540) (lf 698140415144149006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564565) (lf 7231871349203642138632) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161191059) (lf 954868685058244672) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 864785690750451752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 1130533258909286422) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358953151) (lf 7969669061156398088212) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7896026205551422750854) (lf 9371720687753653223440) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 8264952088618760306734) (lf 1564827) (lf 1564827)) (node (lf 1810645) (lf 1130531060959739942) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 107763145932836) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 1153029267752779812) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 8265042148516679974936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 1130504670667014152) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 1130534363923857512) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 98966985670696) (lf 9076734934150581715000) (lf 1171471)) (node (lf 1071961176664260774) (lf 900806791724859422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120960239304844) (lf 1130531059349127182) (lf 120960239304844) (lf 120960239304844)) (node (lf 16577880279) (lf 1153022668803866632) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 1144037461594194016) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 1008905279020367912) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 13959913552) (lf 135804250415303) (lf 135804250415303)) (node (lf 3285391) (lf 7969741118750436147220) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507029) (lf 7896071233846752313360) (lf 119307280507029) (lf 119307280507029)) (node (lf 499757) (lf 9371900848231422787630) (lf 499757) (lf 499757)) (node (lf 123709823844560) (lf 972878684984377400) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260741) (lf 129753513033766) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 127556637229126) (lf 1204357)) (node (lf 1279055281468375052) (lf 8264843990133075312664) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953575599) (lf 7379562420672666271798) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1071964473856475204) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869319544422404) (lf 954852741401444376) (lf 1153022670817132582) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 900805692213231644) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 698136016963354636) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833233580) (lf 6124985639985762959368) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222791) (lf 954857689941966892) (lf 1153035866970128452) (lf 11745222791)) (node (lf 368657) (lf 7084360459103108497438) (lf 368657) (lf 368657)) (node (lf 1712273) (lf 1130517865612050452) (lf 1712273) (lf 1712273)) (node (lf 16577798361) (lf 114358605185036) (lf 16577798361) (lf 16577798361))) (node (node (lf 47830836387863) (lf 7895909104260166680592) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772715033) (lf 6641611587432091074604) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622509781) (lf 882795697320525860) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195157) (lf 114359276273686) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 129757942218856) (lf 4630585349)) (node (lf 303139) (lf 1008889885857480728) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 8265105220901695832128) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 1130534361642156102) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 878301993364799516) (lf 8707836071577133973542) (lf 1138699)) (node (lf 59926403964941) (lf 7895990175650529263644) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906183) (lf 1044920335097200652) (lf 128107668906183) (lf 128107668906183)) (node (lf 909393) (lf 107761266884616) (lf 909393) (lf 909393))) (node (node (lf 114908697059465) (lf 900818892459933748) (lf 9003074076237361938520) (lf 114908697059465)) (node (lf 64325255864357) (lf 7822320294045380313118) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 828747553654112278) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153056760108089528) (lf 114358739402766) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 100615985488019) (lf 819734300642836496) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526425) (lf 7822320301741961707564) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 140748495478820) (lf 15101272217) (lf 15101272217)) (node (lf 3227941) (lf 7674728322658879438870) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 734170311808974864) (lf 8781397866791225835556) (lf 13221798021)) (node (lf 125905692565637) (lf 7379508360984463310872) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 1130481580922486792) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 140751448268880) (lf 7449927751) (lf 7449927751))) (node (node (lf 11610988683) (lf 810737553727979550) (lf 1153029269094957112) (lf 11610988683)) (node (lf 3154436111) (lf 9371846795140289593372) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443769480) (lf 738675560569667598) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443662517) (lf 8781397851398063046664) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 954873085252239432) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1144008871808172072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 1107970730551590934) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153061709118554302) (lf 107762072190996) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 48929945346069) (lf 7895990169053459496976) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056371) (lf 8264961095818015064110) (lf 2056371) (lf 2056371)) (node (lf 1040481) (lf 1130534359494672422) (lf 1040481) (lf 1040481)) (node (lf 3277113) (lf 127554355527716) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 963859940119330832) (lf 8560262117887677497380) (lf 13355786375)) (node (lf 1035923583015338118) (lf 9371900836136794882072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503777927) (lf 1130512367248523272) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 140754334580840) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 107215269134376) (lf 9002983986652628320312) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 1144001175226744862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730823) (lf 140754333843470) (lf 16040730823) (lf 16040730823)) (node (lf 17114783927) (lf 1153029265873731592) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108525703317) (lf 6346364587667236257808) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 963870381587218472) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 15570526312) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 7674674278363839266836) (lf 3514795) (lf 3514795))) (node (node (lf 101715094446217) (lf 7896107262643771342864) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 7084369478396991160372) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 1130533261190987832) (lf 843877) (lf 843877)) (node (lf 3211591) (lf 108863999754296) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 118761215164496) (lf 1335431)) (node (lf 990878240020267148) (lf 6420178589958019465240) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 8265042165009354391606) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1107993270875504708) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499207) (lf 1144021517937393688) (lf 1153029267886997542) (lf 110510650499207)) (node (lf 7046897705) (lf 1144000075715117084) (lf 7046897705) (lf 7046897705)) (node (lf 57730333810761) (lf 16845471756) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718443) (lf 7674512142180183867400) (lf 17114718443) (lf 17114718443))) (node (node (lf 9346855575561) (lf 1008913530458210348) (lf 8560226107782356140102) (lf 9346855575561)) (node (lf 532497) (lf 8264952079822667284510) (lf 532497) (lf 532497)) (node (lf 15101206729) (lf 1130531059751780372) (lf 15101206729) (lf 15101206729)) (node (lf 17248985305) (lf 17181016076) (lf 17248985305) (lf 17248985305))) (node (node (lf 47832447049751) (lf 6420178585559972954128) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953443865) (lf 8264925065921484406828) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622509769) (lf 972867689868099620) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326231) (lf 135249997512726) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 135255768875116) (lf 2483200005)) (node (lf 1368227) (lf 7822194189957278826520) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 8265096218100487585864) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 954852741669879836) (lf 1153040263003439142) (lf 11476787339)) (node (lf 59926403915789) (lf 7379508363183486566428) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 1071941932861472780) (lf 114912455598217) (lf 114912455598217)) (node (lf 860241) (lf 127552476479496) (lf 860241) (lf 860241))) (node (node (lf 936828446616682632) (lf 1008913530995081268) (lf 8781713156148537688168) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 8265096195010743402526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531272257522401300) (lf 891797948437413910) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056427) (lf 1153011674090078222) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 963849490866176016) (lf 118208171532423) (lf 118208171532423)) (node (lf 1414164371881738282) (lf 8265096202707324796972) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413)) (node (lf 3162407) (lf 8560226081394077073430) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 878288798419763216) (lf 7231952429390097743908) (lf 1543577607)) (node (lf 1026919682161262724) (lf 8264961083723387158552) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15369543813) (lf 1130485978969063432) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 1071975468972752984) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 963859941058854942) (lf 8781541992974418231352) (lf 95118293082253)) (node (lf 61026049810471) (lf 8265105201110486532124) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906611409) (lf 882790748645785614) (lf 15906611409) (lf 15906611409)) (node (lf 1103514964915290292) (lf 7231952413996934955016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801155093) (lf 1144024269602144328) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 900815587817930792) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 11141341222) (lf 1761367) (lf 1761367)) (node (lf 141304358772929) (lf 127553281785876) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31337759285257) (lf 7822230214356251344912) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 7896071250339426730030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1040415) (lf 140748629696550) (lf 1040415) (lf 1040415)) (node (lf 3375425) (lf 135250937036836) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 1144021517400522768) (lf 1153051257985663012) (lf 11208417415)) (node (lf 31338833174565) (lf 711654505716105244) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 1130522262853320712) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 1130537662861443182) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956875) (lf 116561319460904) (lf 8781695115361749106744) (lf 9731956875)) (node (lf 385069) (lf 7379472335485979164702) (lf 385069) (lf 385069)) (node (lf 15973613766) (lf 16845537300) (lf 15973613766) (lf 15973613766)) (node (lf 140204310421687) (lf 8560226073697495678984) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117108525670533) (lf 7379382255796850196496) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 1008911876090232872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270018969750) (lf 15973179502) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3227913) (lf 1153022669609173012) (lf 3227913) (lf 3227913))) (node (node (lf 972861642219094152) (lf 9371900831738748370960) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864795044384964764) (lf 7379562419573154644020) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843843) (lf 1130538758749208632) (lf 843843) (lf 843843)) (node (lf 3342663) (lf 130854232637496) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 118760409858116) (lf 90119)) (node (lf 1286299) (lf 702645107438092312) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 7896107282434980642868) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 936856485035114564) (lf 1990885) (lf 1990885))) (node (node (lf 22541666230281) (lf 774708756306296856) (lf 7674674288259443916838) (lf 22541666230281)) (node (lf 7046766631) (lf 7379409283991684235292) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874311) (lf 1130534357481406472) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 76974940848136) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671497359) (lf 139648916504616) (lf 1153052358839484472) (lf 10671497359)) (node (lf 532527) (lf 6641611579735509680158) (lf 532527) (lf 532527)) (node (lf 1712209) (lf 828747553519894548) (lf 1712209) (lf 1712209)) (node (lf 17249001717) (lf 1153055654153191432) (lf 17249001717) (lf 17249001717))) (node (node (lf 7822230220957885309074) (lf 5829873768000938803216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 1144024264971190312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 16846340214) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 7969930269934786052116) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3482023) (lf 135253889826896) (lf 1335443)) (node (lf 1288063580368977934) (lf 9371657641756916432920) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1130517868967493702) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187435657) (lf 774708756574732316) (lf 9002902911963730853926) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 7822194192156302082076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 882790748511567884) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 7231799291609604079624) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 900815587817930787) (lf 1153055658313941062) (lf 5435957263)) (node (lf 12282388627) (lf 8264961087021922041886) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 140747891441684) (lf 16309199059) (lf 16309199059)) (node (lf 17248887001) (lf 9002839847275296391180) (lf 17248887001) (lf 17248887001))) (node (node (lf 118207768879251) (lf 7822131135164449013776) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 7379517379178834346028) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 1130533259848810532) (lf 14564384921) (lf 14564384921)) (node (lf 3440925) (lf 8781397859094644441110) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 17181868148) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 7379481339386699038744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868501719538221060) (lf 8265105231896812109908) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369543845) (lf 1044949473161969744) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887580933094851559428) (lf 1144003926019784732) (lf 1153052357631524902) (lf 9887580933094851559428)) (node (lf 1062952877763674276) (lf 7822284264148849655836) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311039013001) (lf 1130538755796418572) (lf 119311039013001) (lf 119311039013001)) (node (lf 2007157) (lf 6789140484234552836104) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 900825483422728227) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 783720896249823272) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 1130522263792844822) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089087) (lf 6124994653782087483412) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551489900690) (lf 7379472327789397770256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056381) (lf 6715425586424339398702) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 972868789379727398) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 1153052356557783062) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764852231) (lf 783715955024183312) (lf 9002839860469435924516) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 8265006119719660945432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 747682759421771784) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 140754334449752) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988677) (lf 107213926793256) (lf 8560226100085774745656) (lf 11610988677)) (node (lf 131404458746023) (lf 810734797835272222) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906414733) (lf 972862741193359374) (lf 15906414733) (lf 15906414733)) (node (lf 13798700558169410289718) (lf 8781478916191355863048) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516071190675) (lf 1144030864524427348) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 864790088797028392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 16845930564) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 6125057704176870785044) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560988180) (lf 9371765723749927010320) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074909) (lf 8265042160611307880494) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 1130512370469748792) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178821) (lf 114360350015526) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 17181474884) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 7379400274593406222360) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 8265105214304626065460) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1044942876092203076) (lf 1990887) (lf 1990887))) (node (node (lf 79790579942186610048679940) (lf 864780748853870616) (lf 8781478932684030279718) (lf 79790579942186610048679940)) (node (lf 3825541157) (lf 9371657643955939688476) (lf 3825541157) (lf 3825541157)) (node (lf 57729259986953) (lf 1130538755527983112) (lf 57729259986953) (lf 57729259986953)) (node (lf 892973) (lf 78074452492296) (lf 892973) (lf 892973))) (node (node (lf 11745222795) (lf 810742501865848876) (lf 8560181070686570725444) (lf 11745222795)) (node (lf 368681) (lf 7895990176750040891422) (lf 368681) (lf 368681)) (node (lf 6510223377) (lf 891797948303196180) (lf 6510223377) (lf 6510223377)) (node (lf 17249001705) (lf 101164465455116) (lf 17249001705) (lf 17249001705))) (node (node (lf 1237015) (lf 7084252365015470014480) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 1008923970718318632) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287234073) (lf 1130494776941264932) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 101165136543766) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3342709) (lf 130856380121176) (lf 872488965)) (node (lf 104464276209814) (lf 900803493189976088) (lf 104464276209814) (lf 104464276209814)) (node (lf 1153027620231151800) (lf 9371846814931498893376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1130531063107223622) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 810737553593761820) (lf 9076734924254977064998) (lf 900803497552822404)) (node (lf 11745452171) (lf 6641611578635998052380) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 936833944040112140) (lf 119311039013063) (lf 119311039013063)) (node (lf 909421) (lf 90169080578056) (lf 909421) (lf 909421))) (node (node (lf 5435957257) (lf 1008901984982138926) (lf 1153049061915164752) (lf 5435957257)) (node (lf 1482805) (lf 7896071241543333707806) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1130493676490096662) (lf 16309182611) (lf 16309182611)) (node (lf 1153056760913527000) (lf 82472901722126) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 100615582834823) (lf 774698303698042896) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 7896071249239915102252) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311307448473) (lf 1130537657895387172) (lf 119311307448473) (lf 119311307448473)) (node (lf 3408159) (lf 8781478923887937257494) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 7969741127546529169444) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 9371729699350954491928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14295834821) (lf 698134917183275016) (lf 14295834821) (lf 14295834821)) (node (lf 7986815079) (lf 1130534362313244752) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731940491) (lf 774708756708950046) (lf 7674728341350577111096) (lf 9731940491)) (node (lf 1062952877763625100) (lf 7822320292945868685340) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7969930299079227113608) (lf 1130485979371716622) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852433461) (lf 7674593206973476683784) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 900814488306286632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1071941933532561430) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358887615) (lf 90169885884436) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1253401) (lf 6641611572038928285712) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 9371756733043346669614) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1062940781927301158) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 108862657576996) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 900827137522073616) (lf 7969885242734605287460) (lf 9597689991)) (node (lf 100617059360903) (lf 9371846792941266337816) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512007) (lf 882790748243132424) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 1130537662458789992) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603766799) (lf 100059182333987) (lf 1153035866164822072) (lf 25840603766799)) (node (lf 1071952929991475342) (lf 954849988058611742) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 129756332327052) (lf 1071941932995690510) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577880247) (lf 7305793433487435923464) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136283283) (lf 5756068777307456864272) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 1144013269854748712) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 16846028880) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 9002758786880050085908) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 8265006115321614434320) (lf 101715094462601) (lf 101715094462601)) (node (lf 499741) (lf 8265105211006091182126) (lf 499741) (lf 499741)) (node (lf 140752589652184) (lf 1130522266074546232) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293509) (lf 135251071254566) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 134153707094086) (lf 1335429)) (node (lf 103914386137229) (lf 9371648634557661675544) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 7896071254737473241142) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1130534361507938372) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605869320014209030) (lf 963859940656201752) (lf 7305793449980110340134) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 954848888546983964) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 698139315498287116) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 6789068426640514777096) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 963864889196724268) (lf 1153040265016705092) (lf 11745353871)) (node (lf 4362412049) (lf 7379508364282998194206) (lf 4362412049) (lf 4362412049)) (node (lf 15101206729) (lf 972862741596012564) (lf 15101206729) (lf 15101206729)) (node (lf 16577798329) (lf 118756651761676) (lf 16577798329) (lf 16577798329))) (node (node (lf 47832447000599) (lf 9371648630159615164432) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542185) (lf 7084333445201925619756) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764553) (lf 1130511269615927332) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277077) (lf 118757322850326) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3277175) (lf 130857453863016) (lf 1409392645)) (node (lf 319523) (lf 1143997876691861528) (lf 319523) (lf 319523)) (node (lf 140750441906360) (lf 9371909865326282195008) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443580645) (lf 1098987171132375110) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 864780749122306076) (lf 8781623047872106397734) (lf 1006739467)) (node (lf 3020201997) (lf 8264925057125391384604) (lf 3020201997) (lf 3020201997)) (node (lf 119310502125705) (lf 1130531059214909452) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726417) (lf 108860778528776) (lf 7315726417) (lf 7315726417))) (node (node (lf 114908697043081) (lf 954862087988478004) (lf 1153051261475323992) (lf 114908697043081)) (node (lf 64325255864341) (lf 8265042151815214858270) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 1130504671606538262) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153055660596461752) (lf 118756785979406) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 118208171532435) (lf 864770297587630096) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 7896107278036934131756) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564270233) (lf 828753601303609382) (lf 14564270233) (lf 14564270233)) (node (lf 3260709) (lf 8560172038198548529174) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7231862348606289805445) (lf 734172510832263184) (lf 9002758795676143108132) (lf 7231862348606289805445)) (node (lf 810742502000967812) (lf 8264952076524132401176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907571875973) (lf 698139315229851656) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 1044953871208480856) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 900827138461597726) (lf 7674737348549831868472) (lf 86321394720901)) (node (lf 7449468967) (lf 7896161312436369653788) (lf 7449468967) (lf 7449468967)) (node (lf 14832771269) (lf 1130493675953225742) (lf 14832771269) (lf 14832771269)) (node (lf 16443547861) (lf 9002758780282980319240) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944596496403) (lf 963880284506996808) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 810743593928343592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 1130538756467507222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555360443678910) (lf 108861583835156) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 31337759301641) (lf 8264925050528321617936) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 9371765740242601426990) (lf 1400987) (lf 1400987)) (node (lf 794655) (lf 1098969578946330662) (lf 794655) (lf 794655)) (node (lf 3359035) (lf 129753378816036) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 963877532305375248) (lf 8707836070477622345764) (lf 10134610055)) (node (lf 1035927981061849222) (lf 8265105198911463276568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 936833943771676680) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047028777) (lf 1130534364192292972) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961448981879698046982) (lf 109962102112296) (lf 9076770962947600744504) (lf 9961448981879698046982)) (node (lf 3154485289) (lf 6420241643651337650206) (lf 3154485289) (lf 3154485289)) (node (lf 14027382927) (lf 698140415546802196) (lf 14027382927) (lf 14027382927)) (node (lf 16577781975) (lf 7674737322161552801800) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190661) (lf 6420151563962208682000) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 1008906378532012072) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270019068102) (lf 16846225512) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3547567) (lf 7969822183543728963604) (lf 3547567) (lf 3547567))) (node (node (lf 119307280490633) (lf 8265042144118633463824) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058221) (lf 7379517383576880857140) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 1071957876786708536) (lf 942181) (lf 942181)) (node (lf 3227975) (lf 114361557975096) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 127557308317776) (lf 1597575)) (node (lf 990895282651873428) (lf 7084261376612771282968) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 9371846809433940754486) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1130538759554515012) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370119) (lf 734173611149213724) (lf 7674737338654227218470) (lf 110511187370119)) (node (lf 7046766601) (lf 6420241642551826022428) (lf 7046766601) (lf 7046766601)) (node (lf 48933703852041) (lf 738675560435449868) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773485231) (lf 7969660047360073564168) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140973581) (lf 1144008874291871788) (lf 1153035867104346182) (lf 1140973581)) (node (lf 3691421747) (lf 9371756724247253647390) (lf 3691421747) (lf 3691421747)) (node (lf 14027399313) (lf 1130533258775068692) (lf 14027399313) (lf 14027399313)) (node (lf 17248985273) (lf 7674584201973245181964) (lf 17248985273) (lf 17248985273))) (node (node (lf 84023517546404981246148614) (lf 6641539514444890226704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 9371729710346070769708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272279) (lf 1130522264732368932) (lf 15101272279) (lf 15101272279)) (node (lf 3408153) (lf 17181098006) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 17181802604) (lf 4630683653)) (node (lf 1400995) (lf 7895981166252251250712) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 9371900862525073948744) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 140750777180230) (lf 15906676933) (lf 15906676933))) (node (node (lf 765696608578928779) (lf 954870333855924252) (lf 8707908129171172032550) (lf 765696608578928779)) (node (lf 130303739125925) (lf 8264952078723155656732) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 1130534357749841932) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986913395) (lf 134149546344456) (lf 7986913395) (lf 7986913395))) (node (node (lf 114358941237388) (lf 1144013272338382900) (lf 1153055660864077932) (lf 114358941237388)) (node (lf 101716973740197) (lf 9371900839435329765406) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531287650886656020) (lf 1130512368188047382) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 208914994790460) (lf 9002839848374808018958) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118209782210711) (lf 1008885487810969616) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 9371900847131911159852) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587)) (node (lf 3211559) (lf 1153035863883120662) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 89619861667856) (lf 7305739405685070168100) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 9371765728147973521432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 10402988040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 1130534362850115672) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537279629) (lf 963877533244899358) (lf 9002902921859335503928) (lf 10537279629)) (node (lf 61026049777679) (lf 9371909845535072895004) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832771213) (lf 1130511268139532302) (lf 14832771213) (lf 14832771213)) (node (lf 2023543) (lf 7674674271766769500168) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 963886879429279828) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 963865983540641832) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 16845684774) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248821441) (lf 130851816718356) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945329673) (lf 8264952072126085890064) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 8265006131814288850990) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 140754334040102) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 17181212708) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 734172511369134104) (lf 1153052357497307172) (lf 13355901063)) (node (lf 22542605918217) (lf 6346391615862070296604) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 1044920334828765192) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108541542600) (lf 140754334629998) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365063) (lf 117658683621416) (lf 1153049060304551992) (lf 87420906365063)) (node (lf 4362461225) (lf 7822194193255813709854) (lf 4362461225) (lf 4362461225)) (node (lf 13960265870) (lf 738675560972320788) (lf 13960265870) (lf 13960265870)) (node (lf 140204310323415) (lf 1153035862943596552) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136348821) (lf 7822104113566684741648) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 1144019866924613672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 16846274670) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260681) (lf 7305793440084505690132) (lf 3260681) (lf 3260681))) (node (node (lf 972878684850667668) (lf 8265105194513416765456) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 843811) (lf 140749837656120) (lf 843811) (lf 843811)) (node (lf 3457353) (lf 135252279214136) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p31948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ae60848140a44313ec0a046e9a4421fa210bc21703151b9637485fb0dc94ade01a9296a56b08dc32d836504d54abe02992aea56708dc32e826aa56319948e852af897e117a956c2d504d14aae3c192a98fb61ff491a52a7887a19642af8468a54b1094117527186be0cdc3de9270a547152c0c252a18c2a1aaa311c6230cf14a7e2b585c4a53b19e494dd20110354a6616b8268a52f10ec31785350895483622084ad24194a562cd92938a4a15ea948c6c10c86187a947c53708954a360e780aea517190c2a4920ea2a310fc8a8528986ca49c278fc033005e3c7a943c6590aca11a2942d25900c22084941c0950f0320343c0528183e249fe03880ae870b19b403a847887070e0c1e48384a3df08d48f75271846e49c293ec7c10f2320d43c8527b8c36183c93cc56f08f149de00a8011038549d600881c4a4e708dc144826924520252938c65300d209aa3cdc8250f3549be26580b0a4db146c2f643578de61bd40e3435386ae0f041a9526b88da15da934c5c70bd9463e040918ea33b05d42e785548397108c8ce41c78396006c0e35267a4ce49a47ea82951ff549a614c82a11f95499e75e8eb3052e3aba932d0471fbe0ce47b252639d263afc19c8eaea4c308ec0268256a4bf0e6c1c6839714b5497692e8f5b1ff2074c7cb525da4ba3d4c0ed8f44a4bb07840ea8f8ea4b7052c0c1524b8b66492a2d4c5c70b5217b28aac02101a6455292cc6510cf1495e323825ea4ab15142e25253821a00aa928c69709f909e620e842104f1493e20d837ca49b052c0e246058c061814355524b8ebe17ca924c63f22f51d96329806d0cf21d9440d424b846a00e415e824aa48f02ec08c5165841245942e252458cde09e2921c415234108c621082308443081c110474f8e9e490620a86aaa47f149c3624829908220a291ec23f055600aa90ec061243948ee1b0826aa473105421647f38ef21d963b287f308cd48de00e861ea46b1974233c43d08cd48ce21e806d08d120ae412882aa4630c841ee522f83e2477a916c3c507ae0b12915c23d0cd6187a914c7e30ef1489e0a8856b0a6109d6335807304e9489603780bc9d1b04b40978e8ca447024c3d9c7b3244321043bd521f8fc6206a90ec43d08ce024c90dc7f3107e1de290cc4a1090e31d290bc2a905d548566fd83331a45484e03784fea4232124400c83d1001483e21f84c1241b012422f520b846a461c127520987c610a2224c43b0891481e3279205887a118a901c7b1240320fc3f951ffa3fe3fac13d8fd4a3ff0a4c1438fc8a3fb16fc27651fb86c22dca8fcc235049547de03880aaa3eb01bc03a84fe8e7f0fa439f51f38876189c2498448a3e31e243da51ef866618a401e824ca3db189c24b8678a3d708dc034835f04d21ef61cf87bd107e1f4205ec2a9017a04628f4d1e9025a047c79a51e99e12049c78a51e782960612119c1ad046547962128754a2a710748a951e38b9a113c27651e18e721c0c3a947e188321ce4375875b0ea510de40988150fc108be104822e831b1ce43ae84190ea9061e0c38015031910d611d80470c8a0d1c12e40b3886e0efc21a40b18166004405851df80e202c28eec52d230313dc2bc47698ef61d9e00787690ecd1e8641e87a08017002c0009180a3b7108c3ab51d98c7619fa8ebc6290495475611e8274a3a308f48e851b3888246ca8e9c23d0ce209d28e8c37104ed473e1c0857b064214940c551cd847a199413a51af801600048d751cb8b9a13c28e4c32106fd471e0298188900f46dc3e9476d8eda201c2c951c5829607223abc7390ead470e41287d484e308f413851c1887e08ec02a802aa37f14942e2517f8b9a1712416c009000245fa3cac8410f291dc63b8882ca37b15c42e251bb99e233bc2e251b9901a1fba8bfc16322fe164a8dbc8410f6546d61c58a28a36715bc2578478a36314dc53547bb80a20d2c0c447738ee61eea05fc20d017d46be313867922fa112a8c0c5932302112a8d6c825100d46ae2e4851309d946a627b84f505e1469e39c82790cd619bc3ab51a58cde09da8d1c23d04f105f60a781c282f3052c0e1416d82fa05b4015416982d205e401551a185520bc210fc5cf043d467e2e685528463082408b8230a313081c8c4519d8e721aa43aa519b847a19c413c519987ea10ca8cbc7eb0f1320d43c45195876a28da8c9c1630fda1e5e4128796a2ff45fc3ca519190821fa28c7c67104ed46363d2880ea317211440751898ba20fd411051878fde20343dc518587e645a28c1c59323031fa48bfc84110091ea62e887a8a2fb1fa4420881ca2f71a0c34a51798f9620f4424517785520bb28bac775109506060c0845b0ab545ce1f5915ca2e30fcc216516f875e451a8b6c0e5044145ae11f824107b945a615482caa2cf1ef441f87e6908f455c21447c78fbe1e9642387a4854f1d943e382a6a2cb05441175163888617128b0c0e704a20b328afc1550d8e15528aec68f0e85456e190915985520fdc1ee5157908a1f7a8aac221043a0fe40c45153841206ac11751518c86117a3f1c83f0f791dde3bb87e2902f1d9440b8600a29f052c015514d841208c28a5c5250aa9211642388448f5b21443d6484f90a2213a8a4c3c106fd451e1f8842ca28b0fdc16347a9840e03a41fd82208eeb1dd43d4421f840e05d410f5143840e087a8a0c3e30421) (ReplayFast.packedGroup 6 0x3f447ec87f71fa6132c97847f78fee049c7e847f79fb24bfc7e784610b024d9c22284cd00e619943f7835923aa0b4423d8fdf0fee1c3c7ee47f780ce1964953855f0fea1fdc3fc91910f221e1c07a86e7000617dc2245367a6c63f647e684c31fa94d962308500a6c71af47e8536187561d829afc41708654bfe7988fc91fa2049c7e78fd908f64bfc26584c31f9a3f4c033923505aa1fdc3c880f500061fd48c8929725a20a0c7e587231fb5465e31580b700760aec064919708913f3e7ec92ff09723f3a9aec41f07b94d6e8d687f8a6b30f0c11052cf80d24b3a9abc3490aa14d562ef8760a6a7480491a529d8ca2119c313929ca6a3189c33c534f82de054a9a6c6250cf14d2e317844aa693152c22f5347945e2e0c0ca8aeca68b0b54134534385aa41c27eccfd909fd4d0620e822aa5530d7c95449f593c606744fa4fd980ea4c048b68fd50d663f6299fc0430159418e03980aca0a3414483182872095454631f84f08a9f153c8a8533d80ea45b299dcd991b3617123b7c76f0f854ce631a867ea64f019416a865304d14c063348478a293452421752ff9fa24bc635e8fd4888f14dc22352d180ce4b42942d28524694b96065802aa5a348d432e82d525094ab63ac85f2a5230d6438252878b96087293ec5c90be141c607a927d04d141be838906f090e41d2942c7fd0f8a09a2828c29d05064142939c66b23a9475e212914c801f1e5c0075071893a121483851a78ce211e28b6c66308f121460ea92d090170754405484180be49ca41fc48f25090266329809884f3082413c483d897e4bc241bc23d234d209e24592fe904b016c980481980be4ab22fcc0690bf1205621f9290902710f4943480d80da4b923ffc23523ad06062e681808ff717448b64249846a0922127c235049d091e11a8246849b08d412644478876111a226c43b089909b611b826c84cf08dc1334469887a11a2134c23704d111ae21e846a8fcb125c99347ab8fca1eaa0a4c81502911f6e40a88128f071f6c3c1476f901a1dba3ecc80d0ff51e2e406878a8f9b209c3ff47cb907a1f2a3c9c8510f991e1e41288368ed721043c34763907e1d8a300c8190c010ef63ec83bc82931e4c0a4400f8ed6003a3b1c763001d1dbe3b7800ea66f185434a52d5840e4b52964c06725914cd62e585eca4d31654934527b80fe49ea937c1f924dd4ace03692b2870b11041c252c3891a4b0a92bc23b24ad48fe39d923e849718b412552278886489a91ac06d246908ce1048232a3df0a5c8f75333882a45c28e8c07d23a146ce03f91b2a66319948ec41538416054a362c73b0d891d4639c87508ea71ce43a947558e721d52139c23d04e5086e103821a843b081c10e4223840e088a12fc23b04bd097611d825c84b308ec12c425b8476096a344c73d0d1111e62208478865b09041964531888614c212bc23b04ad08b6104822c84570824115532f87de1d028d2c07d23494bde33692f6a56301f495851e1883e47828f2c73923c9466e040919aa65b0f441e5837e88c7194421e929d08c54cae0d1802aa63b03e40155319892e4c728efc07103de02ba167c1ef23bd09ae3298237263209aa164c2c907860b3a947c497251d4ca605b80f4a64f00fc947515b821204fa173c4b7088215b41c242778836456a13ac073047a09d433582e305ce09da992c32f03114c8e03992bc8f8b1f6c3e252cf85164b3a990c1f7008a4c6a13bc27706db0db41ee531f80921304940531d807e47b48be928ea4e30a2c938531b80e602ba04cc28b01324c6690f8678a34b08f41bd91a484f308f413c822aa62f0d8c2b28c1aa62b0b4407a5313847a0dcc3378272a2ab17448aa52bd847a4af2988c32f02c54a3e21d8627251d4c3e2af8b82a60710f498152558a9a4952225c43b08954c3611b826aa59f08dc32992cea6170474049524580fa08f41bd9244a6131944233518f847a463a983c03103be0252982c10f00554c0e2b08468a53308dc94c518f86e2463a980c65325594bfe3129258a57b19bc95e52fd8d52476a97dc6e901294b760fa92dca5f348a4047527980fe49e22a1c5430b894bde220807f0aea11e297ac5cd0aa94bce37c92e0a5e3012431c920f0b6202ba41ac62f0a761b423c6c83f0f19208e41a8822a5df07dc96e52af8c724aba976c0b501e94abe2a592ae8faf21443eb83bc8fab1f54412877ea5d7051c0ea92e98a6e00fc0b152ad846e0a14956479d8fb61e72973c7830fb61ff4232c43d08c94b961af92b28fd310ec0f087e8a5c707dc02280aaa55301b495492b2a5c308f48c752df8b4e07fa404c6f90705156e0f480ae8aaf155c2dd855a8fd314dc01f8593100a2024420880d0fd220e422585f70dcd4aa695487c49017051c29b819f0b261e743ed880aa5bb011405752db8df215f222fc43f08bd4b6623392d781ea1e443fb52d58b9e087291dc7e9108201b491d52d387860baa968c03f0a6e051c225819f0fce1e6641f87988bf317e42fa92cf86be09aa955d2ab0129026611b8098a59b0d240c352798cc6110425a9278a5971844309802a89cb13942e252c98caa119a963c06108cd4b16375861ea587018495352c18bea487295fc4ab0cfd1fbe11e82768ee31dc43f7523b8fea48d204cc65b2475025e04b800101314af61b98276a38b07ac8e252af887e4aba95dc65d2439)) (q (ReplayFast.packedGroup 6 0x327c16a82b9121953a66e782bb078a0f5c1658dcf29da0f34a6d82eb11ca536ca7482bb06062432a72c20b041a5392a76c5bf29d713e427854e9994609ec1438c9f273e32d2a73d2290125539612d823b0c1200aaa71c40508515386a6b84c329bf537c13d829118cd537e6c6828518c5535ea6b8293050e3632a6bcda104f6372a6e7c3c507ae0b2ca6d820b041a32e46e794d7005608ec6d282b704f62392a6bc5bf29ad537609a8118a9b7082c2df820d047a536601594d7887e13caa6ac65124392436105820d121a242c01554d3812a504c0308c9509ee32aa3b6c55f0eda4a9a9f4c67101024fa2a68c17f02ea0edaa67c6f9037e15eaa66c73d0b89532e11f823d05d553260db81bd0055531e29285970aa5531621f84eaa98710740df822ea983174c2ea8c36a97f10740d5822aa97b06b411654bb835a08baa5bc41d037608aa908c3eb0186084a88ec5d52227175c5994efda2263bf4241911c8e8b1b3c3a29211296d52e62cf85eca96f161429f54b58dea107c3a954b38a2a13b2a58c4730a0952be21182f38de61d4a177c2f307960bbaa56c1a70b4e15eaa55c17525a905ce1fc8172a9531bcc97e54a78d521d82a52c1b10405528e06f821ca9431054176549f8cde09caa4ec52d02a5526e23984fe8bdf1d7c2f75499808a02b2a4bc5130bd9520e1da9482a92b01e41385493a5c21402a3cd479109105ce0b9821aa89b0554a265491882a45ba950c60f2541523e1b8807d02f11d763ae85f0a91b172ca23548b876210c2a44c07d04e109663208258a90f1d6c0e554858a2a04faa41c3f50861520606f9188a8ff1d642f7547d863e51ee367833ca8f3200429f524f84de493aa3bc5c728eb16ac9365473855251c608482eaa8df0fa43678740a8ab0fec06e821b02ca05c404d923d28a951ae29085c90bd9036606c946aa8db0aa408486a908460bc254ac319152951ae066802aa8d303f405f546789da519631f845ea8c705ec2aa433d87d20cf43a054618cd609caa2fc5cb228551762948152a8b709bc08082eaa8b30ed4216545581ba086ca2a82caa8af514c1625455858a05c4a29c64104b951461f99430a89f14942bc544d8d8e0d42a25c3b50165512628d85f2a88f146c2f854458b4217baa21c15506a551062d085eca87f05ec1a8543d80f200aaa1dc4190eb610caa1cc413075610c2a16c421285945e60ac8210867b45e419e543787a20b1aa1ac17f228550ce2cf85eea8631054219542f882a0bc210ac161042950ae2d5942aa85b04148a6542b8b8e17baa14c66504e55096a1281e4a84f037411054258f4a1e7aa11c4130746451aa10c05104ad507e31d82588753104c1d48430a437017c246865d012a486c234541d8c664ee2a0dc1e92499460e0f08537007e460c22554198c76505e023825aa82b4cf425c81b3015d4cf625c933c900f4f2419a8806a827016c091808ea82307749db87b3012d503e02093c9230e4a5a10cc04b0316081c10c85c4a29f01dc8a7540d8cba09a2a05d3b90252488aa04c5f504d1501e3c08096a6d301e49b45405806604a491193e2a807078ca00c129012d4ffe32f91d8a5f700d40f192fb252d4d2e29d934a8a8f01e42a353fd8ca619e210bc04b042e062c8b592e4a7f702dc13393f981e206643b353f7806212649cb53f5809a096a9f9c64504b14fc61998246a7df197c33f52bf8c724afa9edc64727b54fb614886310672023c9f5c7b304994f3e02893cea64b18cc99242178096085a9f4c64700aa4e329f3d1d504ee1fba9a4c0510c8a0d2c12e44a989524d229f2c12324394f8e31493b8a7c300bc90e530b805e016c98553df82960d140c453dd8ade12a48d353db80aa117a9ecc5670b894dde9bb824ca7af18cc9cb53d580aa4e3a2a7c0530a9d4f4e01a921ca533195c94c53d1856e03229e7c63b279b0d1412e53c9866a4f229e5c84d0e894f26318824ca78f0ccc5b453c58c6611229e1c655005e04ac90e53c18cc619fa9dfc3210701201e403839ea6ef4ddc0b153bda45209a29ddc07d271d47de0f891f6a68701949a153b980720adc8fc53b7807e4ed6199824ca767132c0239280a76301a41af930ca68702dc08f9342a75f1204035929ca75b191412e539d808212049ce824ca7570c8420d8380a7530fdc8b453a781c213ba9d2c1a702a54e8e14382d516b94e860238073271d4e7e31d825aa43f0a1c9a2921f23d94e768db881d24b14e6e0208633272e0ccc9ccc7f10ee609329cbc53708954e569a987b0a7230a4c24b9390a72707a405453918c6647e48c3844aa71f199431d938d8fde475412e827704b54e2e323825c832306443b1538987e610b49c3c3cb059512f602484bd01594e16323825aa70707549c0d3030ac21db63b687f8a6ff01c40f780a8a6fb011c12b537b809202b2975c03f0876051c00792eaa6f301d425c80aca6ef1e5c3db53758092130c0564b7587120e0c1af8b74a6e705cc1fc85d122854dc68c88448a64b0104225824d0a664c929b7c653051a09a29b6c65d00da0b5c9424447807e111a9b5c671021247529b4c2e90cd6468a98ec14b263a49322a3c2e924e5150e2a38542a6b74d6c902530380d64c0a798c6bf252e1b9c3c387ec8fef1fdc7985367882610ba97fc06725920b6496b52f186420d327ecc2b10c3d3f3e0a9802a8fef) (ReplayFast.packedGroup 6 0x1f8c3cc8e5d095e1acc677805b104a374c33891a7236615746778d211a9e20940a381d11ba6067c1ac91a29cbb1acc72e550580b6017467391b31999534e01794012616024c0e78ce700ba53fc66652738d6638ca6ebcc5f25b2388451f8129053e375c27c84f519c202dc02d930b0ef21f8c3c6882501ea36fc16892729baf317c96c8e21147e04a46eb4a3f841a082c8e08ca70d6632f401a8a3e9c434b6462f86b329a6327c65e8033147f13d46558a3f1c4133de26c8ca6947f28fc67b54d38d664b6462f829f005e04a4a8284f51af94b6696c92ff8d7a32ba96cc5bf041a082ca0192d89a7353fc69c52d998be4b340038dd729a6356496c92feaa0b5354a69c29f0b7e170c99d94050d66017c02d8e331b7e151c670548f841616fc1069403a38213b297fc29f280a1acc02d8e5d09f6339a96cc29f27c6501435987b900b601743c09401039e53fc6a784fb19994b360978129195d375e0178e209aa3024c0308d6899ef048c0948c94993302dc08f92fe98b7019c96c434985264f8a003c20b041a0d240038c4f18de4704631829327c61acc8db8c85103a083410591c118c60a4c31492592a0d001e0038d6486e713d47014007853e055c1058207041a47040038c9f0c5200cc62d881d104246dc3c0824d06e60cbc0e781d903be326464b8cc180a6496a62dc20d0416470464f86290d66496435e8cbd195613d46574007800e083410591c10d7a13647e84373a9a60dca003c129005e0a7c15b93e3280a1ed4003878901910dce04b9401025e32ba1a5c06108d10d2662d829f06921dec3c09191104254148f6434998b60a7c1a586270692464440e86b323da53f492c86bd0ca6330467b8cab1c6638ec6df930b06e64da46704cf799ee32bc726930b09f6339267bc4f509ee32f49858cee998337dc6f284f51bd10d2614f80350c4e1f9422592970a6635841a481292802024c0e78cc100be081c6eb92cd1a05330667b8349840e325c6608349030e073c0f5809500ba326267bc207041204a4a008093039e07640308cf7291e061c1a48d5099ef343c8c78cf698b70d2c6278c6b0076500c149828718c6319c62d87e5252e315c9a48c8898b74af4646864f0fce480435986bd190a31dc33591d118b64c0c27a8c72a807500c3278653191a4af463354038076189c10582070cf24c6440e8c57232246dc2259297283a14cc6448c63069201440c5434b8c4e082c103829d280619e498c881d104246448db87812a12313c62b803b283a112c94b8c630a663224028834b0315500e14e864d0ca2542c3bd94032a12541e63986bd2a0d542e8c89504aa1300d40f18097280204bca698caea8073214a018cbcaa0b194432686270d7a54146428c732a0f13d463b5505806a1122a81c6832455540628c8142a6af082c10385bf0b8606149ab8182a9ff082c104856f038953f63278678a9f7094416254f180c20a54a7854f9851253c60f18094a597082c10692caa9df144433f54e98cca19fa732c33303e70d845b241cd84160f341e98209038a07340f9837e97432e841254e37a4161122710c29f29a9055e0ab8d789bff01740e8808e921b02dc08f80c882af24340ab94e918bd349e6b484811ae9055e0ab8c9a947f04bc27c8cae82af53c44868a3f1a4e37fc0ab86b909f233aa0abc061087a04a415d802d016e1ae47108e0f00aa014c6d08d1b046a0a4412587b10f6a1ee43b187890f0203140ab808e9c4304a424191969bff13d435c8e2c9a4f16fc2784cdb894213ec7164ba18f721e04a004a3f8b7e13c451f82910c5a4ee43dc878129e2243401684f51742502c985806109f233825d0ccdb052218b49dc87b90f0204a40168ba100c2120c246808f1a4e382c0298d171cca07743948dec9a4f1cb42df8dff03ba13cc02987271a4d37fe3938dfe97430f1415d83d705962e843938e3e974338dc12183c50b7e0f4c2e18e290932380c02983551a1e155419c85391741336e148862d27721ee43c087b50f1204a415d802d0192001c05b940b011e1c6c39187211cca12340f18de509f6336a6e7c71b1c41369622486e9012528fe51f812905760214a7883c507ae0b2c6e794df135e197c2df86bb1fa213cc28f86390cfd28fea78890d041616fc1068a3f1b4a151c66a80b7053604a415d802d29de1dec3b580c89b5b36d438d8dac947f53c432f812905760f141eb82cb041608342a387ef147e4704a0f9331074e11ec66d91971bc128fe32f87ef078a0f5c16585c31b224ac495e8d2d1b621cb46ce857b0ac607641d68a3ea9d316fca7454f7808e3562a7ac4f71c9953ce1058209039e07740e88d911a5a0dc40e154f18d5e35f2a77c129005a16fc2e194ef01265004030805d03c64cec69692791b3953be094802d0b7e170ca779413011e3354030933b09ee13c2a77c1dd03c6075c67f8d9d1a5a014c93c8d9509063662a76c05319fd5376106820929b953a602484f29b9f16fc106820b1b4b47042794cb98ada0e02486c3c507ae0b2ca728dcf078a0f5c165820b079a16fc10684f109e610fc015823d05da5364a6d890d1b4a53bc65c4da5856e0aec6d254dba9b60b6416a8dd2a9b716fc2e18cd905ae46eaa6cc20d0412145408c4dcf878a0f5c16594e5079a0f141eb82cb29b653b41758dcf041616fc10694ef29d25362a77cca3192a))) (q (q (ReplayFast.packedGroup 6 0x18cc9e1941c947f356451f8481092e38a26acce031c1e122c7054a3fa91e38b2473c6090c1600aa003d3e324e6001c1eb83c5079a239c11d823d058a535c4728a3f056e3564a6e84f905d9356611e8ca3079a532c64a8d2785aa23a251fc207114608ec64f80c30a2a217a473ca3f078a0f5c00388e7008e0b14022802d28064f8c93994f71936359467d82b706921ee48dc928f1ae2131c5a78d2709ea1acc6be4a3f800e239c023940305263562473d403000e082c106802b11ce0a74149828729a602a43048a3ea9a7500c106820b0056239c3049273000e147c1438293053a02bc51fd2cb1ab235746b0825d074a1fba473c60908824f8c93988e704ba28fc430851f11f2329e6938d64947f001c1e6811b01520c7451f48e7840e2294220940324e60f5c1e282c511ce329c963848111f2326c061851f10c1523e23f8e56a80735d49f1d273000e055c1eb83cd0c6a132433f865f0cca198c17694dd0a094f0e8c38448a5f3121c2498e029b6300ac22084fe994f36c46534d17875a06cc68b474582ba1d1296ccd59051e3582966c4b90cfd4b1e2df85c319560adc99d52c19b961acc6e952bf99d60b546e552bb9b1a0b5466a527387ae0f14a4782c502ae49cc30586190d2949ce00385bf09da4706105820d087e01240154db1856e365263fc3d7079a0834104811909f60bb251fd16f11e9239e105820d11ca239c0154919808e53920c8c46109f9001e0c8891918ee28fc7128db1259a13f427f80071bca151c6e14007832228fc48c8e2518ee001c63f815707ae082c1e2820d09062a9470391c1058949466dd8de5850a4aea6d8c20b041a1e648e08d809233064410585bf041a24646d8940318c536c651f819109fa0f141eb8243058a055c0038191147e31fc552c63522f524660ab8007032228fc63f863507ae082c1e2820d1232122424a8e0323820b14928917b1c6524660c892cd000e28fc63f820b041a24646558aa5050a0a4414d8ca3193e32948e09272954b0184105820d154a327c8e08d81194e313e049877b23224b042244aa582ae18d41eb83c504860b1435a917b197924660c885bf09da379448c843f078a0f5c12182c503224b34105820d154a00ac0a18862954b0f141eb8243058a0a440178191259a28fc103805308a6116c5528bb5189e343c0ad8161012e1ecc1234c4f852200bc0308c4e923337940178191259a001c51f8c7f02ae0f5c10583c50b7e170c10692d9058a4cec03092c70536537c67792bf047a4ac495e87fd1a5a15fc6d887830aca024448c94f3005653b48fe52c78c6a4f0c96352d98322523a939d3310e5a133a6f2c191000e28fc63f82b71bca1de49009273291e4afe2df85c32676364403092bf25624af469688131b6149ce15b82b30322055c0038a3f18fe18d414d92732786523c963d17b1b514afe91a8d8ca4e70adc10585bf041a500c6cc4de5856e0acc0c892cd000e28fc63f927300c2017c02e8dbf1b3234f4a7292b100a23794687829b03ba025a939c02f03224b3418780929bef36a46fb93cf1a4131fe65a8c7f1c8e38b4966820b0b7e083493994031b4149ce0308489005e0a44627d2c1281528fe0038a3f1ae912be24a8c4f095d3c7e11e8c7a9be337c470584951c8537c624c849f1c0d345e37c8380991b04244dc4c898e2e15ea51fc1910b7e28fc2764c7b8c6a0f4c2e186830c3e1c8c38b86c498af024c914929898a7017c97c9298989f461c9e24a3f8cc64afa432c13913611fa614d8df08323001c6ba819102ae0f5c1e2863510ca0b1468b8c4f24e63c7c6398c850caa083410591c118de00ec1eb83cd0cfe11ec2628c9918f6314c51f82ed0fde0d643f48c8d0e1e32423f4c67f08f6157c7988c890e464d2463587e918ad49ce642820d041647041eb83cd0cca198c33092cb18ce0bb402882d724e61c9c648527398ae32346398c6f0b7e170c63d85770aa614dc2af8be89a2f345c0c892730cc61412939cd170322055c31a8f1f0a0947c66518dd31b7e326466c4f1f896219fa68bc3c507ae21941628191079a345c23d933105da53626c0c02f006a329a68bc4f7041a082c1e283d710ca0b148e081911aca35a464d803500c204a478f87f50ffa46443c1809305363584391872d279e345c6c04f1f9afa13dc6b48655258d397629b876c9c4335942418d689a2f4d2c95b8d169baf195490e4cef85220a6c6c84a3f841a082428c811890cb055c31a86950c1a53ba1b9d1f1019106460ab868303220dcc31a86948f3300cc0178c9e895f0a44a0e4373800e35d20c8c0071aea197c0ab83c507ae0b1432094ee800f055c00384af0322136427a87990936123c1b9479998e612046374191895e001c105820d0f3247040c88c4f18c631dc15b803905264f8c24387b518e61e2427d890d18a506461e283d7041a082c003879923820b14257847b0412128c14f84a1091e4b347218caf1e3e3f447128235056e4f8c27d93010f621ee409e8ce50ade1e04432899b016e016c6a0819128251e663cc849b0942381a3cccc77092631ba257c799000e12bc25086b31c991e660038157095e126c35984d91c2912be3598c84800f317c14f92d91c4228fc01781291bae001ca6a9272800f375c62f800725b2388451f820d041608ec220802b00a204a414f83d7079a13dc8d494d30ef2) (ReplayFast.packedGroup 6 0x834104806100be016c6df8ce105d204623ffc7730ffd23be07888659af2138427e47e99af21384712476386ea5352079c4e109ce381a078c00701e201e407992c106ea001c078807901e635e43f48db50ec6219401786b319792196003805902ae0dd404987790fc64dbc16b83750ca6055c90e8e328ec7001c02c8157196a372c735802f18ad03ce07884f9000e03c403c87e902ae03cc3b18e2d196a372c3f9c02f1bc91d8e1ba87e901e203cc0ab87630ca2487401792fe8ec71fa435e8e2481e7336c723848f1c4903c63f483751af203c40798e2d19c232ac05b802f19364c2c3bd876b1af21904003801102ae096c15980c881e7001c02c815706ea03cc247865127c219442478375192a1fcc538474b8c4e1122079c00700b2055c1ba8d79196a33ac0178c7b01261de43f180f31a9201f46e5819b8cba2062079cd7919d632d40038c7b193239ac341815700b20dd401780930ef21e3490080b701e219043f4801f010a063c40980831ce219ac915819b05a21a0c35584ff0a221bf437d851513ea03ca11ac6830e961aaa0cdcd7918f601641ba802f01261de43c6932881e31fa4003805902ae0dd46bc83d7079a082491687991b6a024c3bd8779236e48046cc843d10ca0b44175826f00fa03c46d08cb519d6352411a940b056e02dc3b385f515c6066c23440f1887a055c003805906ea1e6404987790f1a4804328846919ee335464f8d2d016e03c40cd819d11de1d8a67bc157000e01641ba86511af2501435e93d319ee32ba6ccce2d258e1ffc6cc4db59b6a123c63dcc7b0912391a6dace2d1937128424d94d31c4931ee247848309b2383a635ccd5259236a2432c08502ae0dd4432922d02ae021409c82fd135d318e6728d41195e370c538802f016e0b54a834a71a616326a3f4c00700f602040ab808506ea1fa495f94db14e201ec23784f5027a26e2538d4db094213d4411cdc305aa33923f4c3cd000e01ec1eb808105d6055c042886486eb35e41ba8a712806208c405800701020dd453888231016001ca0180790fd1208e14f82911b411fa653885050d060dd41e985c328061fa414f82911c5a33ac6d08061024619044058007196a007c008802f016e48ac12e825b068e0acc362931305a203d43c7876b12191fa614f87e886eb0dd4411880b000e317c635866118f6318c0408079267233be28884fe98f71c5c635cc6b06ea208c4058c5f000e01f46318c7b000e01fc03b850499230e9c1d981c698d731ac1ba8c5f0cca318c39494d898d7208c4058007002218d412e837518be31ac3948c7b074e53641eb83cd00f20bc41394c6b8c6a208c40580070022097400f837518be08ec1eb83cd07a6170c1c08c6300f209cc17886830c3e1b543624c63850a4f8a405c04d1015208e1ba882318c60dd41478c9118d5208e1488cef0e5236d234dc8230d3532463948c909cbb4c548e94c8980a64a8a41ac771106929c61ba8c5e923306cc0ff480b8c820b0c12d4375901635740398375000e246496c480b86ea0a0c6b043758b860dd40e781f503f207bc5388c89047a4af48e0857b25d6202c8d38a3f1a5235a46b88cfb1aca36140358e5c901708f48e081ef03f207d4105820d08f60294965802b0fde11041ac8d291ad233ec0358d651ae2158440552eb8cca0eb43f74c8986ea07bc0fc85c325d6523c644933ca5d7523c53892eb29ae4d5c1ba54d78262001a9abc71703de07e40fa81cf26ea34a46ae8d691ae233ec6b28d8500d211fc72e52eb94e2523c27f84c9267e001a538c06f00e601d49ab948e86eb29c41ba806f00e601d40388d31050e53821baca71041608240038043015e4b2c48c94d71a5207140e1837525d5535ea6b91d11a5a0a4c6a4491985862462a70cd4926af31ec28252eb8b8612e42658576a4e716cc2f64a7194e2395e0088043000d340e0c2835491cf082c10688e694e329c48fa92eb1cae29c40c785c3015e02a4939813129c2535c25c84cb0af24d5c681827b0fed5386105820d047a36c2975ce5714e247d405791c1047a538272bca710c82096c1618d1ba3ea001a538cd1b026e001c04e80731cae190412e834514e1395e916948f1a1f18d433f860d8c1a1a52538cd1b026e001c03a8073026a13642df85c30c8210d412e855914e21cb4a474a71800e01640c785c30af2340c11b8d71065e29c46708e031a1e32ac05b92ea94e333ec5388d649a3713640c785bf0b8602c405484c7099212cc039857926ae154c68182871c1e346c7168a711cad340e2e185bf0aa6063c2bc8dc71b7e36ec6818a718ac214dc0ea8a70a6ef18c419c9376aa131cb41a8550783321de2a7bc28505aa075c1af94132452099aa79c48308cd53be91d93c4a67f04dc99f54ed8416083411e80810055488e3198041244647e2a72c2070b7e0834075804f09d5537e13f8092a0e30d142aa45fd85be195c8384199846e1e343f1826904ce03c42fe81990ec5336e2448cda9c9b393494c8dc2a9bb0fbc3a154d9850a37726aac19d0dc23552a69c4d91c05474e04091d2a91f35d41438d5ca547082c10392a2a8070a1414f8dcaa7c70a6c6db4c7b803a007c32f8c7aa78718d49f7416386fa0a0c1af8b58801f003c0b1528f8de615da90dc1d90ac2486a0abc0071936047c0948cd100de317a003c15724e613640034d598082)) (q (ReplayFast.packedGroup 6 0x380c3f48dba8fff16fc2e1933b1b1a1fa603688188f3301044bc4767a6960ce49cc40f3826213fa078c09701e2132c62f40f19af218d4a748d790c6a4fbc6bc837507ae0f341e985c305da03c42ff806f00e2536c99c86610e5a1d5c1bf857f01e51bae703812719b91b067e8812719a917fe04b8c5e846b010431991f881e335e400384e7012e0dd427080f0826701bc28240f384122b945b18b5f1aaa2d62078c13307ae0f34176800701e2536c021820b041a23a4475802a81e331cc63b8c8518de319c23e936c812f35e4078809708f618d49f780f309fa35e404b80f309b238820c8c4e102ad03ce47780978d8235e4078837507ae082c1e6820d01e6064404b844129da12c427b82eb09ea536c494802b00b201fc27083cd07ae0baca6d892712560f4c0ab80930ef61de43f1878d046a4a646518cd91a6237743b3872906fa2f4211ac5bf0b8632f46e991bb27f6353a079c0f3012f025c6b440f381e61b041ba8d79088253b427385ff0f3231fc08d87ff1aca1104a76820d041600ac11d86eb006a024c3bc87e3253213ec11a479988821b04a76879900be016c66c4799879a110436094ed07ae0bac538820d041617fc01580f31af2139c1ba879919ba349c6dd4799847635e427384410d8253b41ba803501261dec3bc91910fc61bac9e28449257650222ffc0f301e235e427384410d8253b41ba83d7079a016403d82eb0bfe202c3cc45ff803a198c22086350bfd1e6653882350d6a381c726803529cd08d66d482351c291bae6c68dbb046b00cc4fa40f386ea1b0404b800702ae03cc02c801f1c4a53b403f807b18c503ce003801d003e055c3608d7901e218d404283d7079a08d4079866329da01ec175813d13a6536c2ffc6830d561bac30f40f3812e03c46bc93c301e508d68fe800700b2055c04b80f106ea35e42558cab005e024c3bc87e301e6197c677807900ee36fc69e8e3f046a4ad471d40f38d6a38ca04bc0f106ea35e4230806101e600bc01881910bfe001c0ab8d810f32325c65792af279e32c465281e3012e1de490092a7198a198435a8cbd046a33222ffc7e901e5064626c84e11b0103ce6bc85ff09c206442ff84611af203c431a83750d061a5427084e705660b0c070898909fe313c62b812f1b8653bc0794c5780c2488c9284c4f841a08241748079023129c60978a70931301847e88d95025e313a3bfc01f246d17fe00380f108c231ec2ff8cef00ee01e4030837502ae024c3bc920100c213e46f2846523fa34c42b084bf1b8d1d9e05b93f88bff01841ba815701261dfc8e1877924021f8c3bd8007087a1b046bc80f10c6a0f5c1e685bf0b8626241788c570cca01f490e85f50bfe195465e91bb1a9e502c05b8c6b0ece09740a38273065e37dc1ac81d7073d31ee6bc80f1278601841ba815701261de43f18635131253a462bc46123e2536ca06498980c2055c04987790fc6001c03c8d7d25323572375c3cd07a6170c37587530e361b124bcc449230e47e211ac235022a13fa432c2d110311d8e4bc81dd25061ee2360c011000e1b044328d7901e200443b1800690331974942413387ae0f341768007041a082427e813302311b06008800701e235e4331898918ae31ec02f8663009a012c027802d002e004400c8d790c6a0dd46f886c1103233fc689812f13eb024c3bd9191278920660278df100be00b41ba88190ef61de48c887e3253211240268d790c661d8c6d4481981264c1c0978e428ec718d434180e70d291b066f8805f06ea35e46858d951c0e382c3b1812f260e314c9f687791c2a38643f186830c3e1b0470e865b103213ec66e498981e2198c6bc89f5131126ee0ef91b0931323bc0788011000e0134025804f06ea35e464d8989025e327c3948e54931335e40788011000e01344778d5d1936013c0168375196a26244dd81df012e1dec8c891b719b637849eb8d9099b70044003804f009a00b466d8d95269636b266dc37512f24f246e78e189377382c6ce8ded131b18cca0849798c664eda4b7c96f12f2056c4c6496f82c205744b749898b8616fc0088007009e012c2a9866300320dd46bc83d7040e0f3478f92e123a60bc49b589bb1312056c0b08973074a26ca65ac011000e012c67d4c9f9c0e344c7e88de92736390a64dc66318f712d499c4c578cc627d6258933891df03c423d8663267235e23b1c1df11de382a078cd7901e21d8c6ba84a1093603ca477c1cf03a234e2412c23b009a00aa3b1cd7501e235e435e8763006a03ca3b1c9f50d7a1d8c47784f51b86017c1ba84f509f6339409194e7104923be4fa86bd0ec60dd462b94db11de016c63d8c958246024a63dc7790fc64dbc9604c5781da23ba4fac6bd0ec627d462b812311dd315e27d84f514e3048c67249f581e21d8c22094ed00961af44fa8d130d6613d469049f586ea1d8c07886bd1af227d43bd919118ad27d63388093012e016c0ef89f509f623be35988ee93eb016ca828ce491df16fc2e194f523751ffe02f8d5c8fd31fa46bc476381e235e447787630fd300d42738d648ec70dd46bc8207041a27d45388763023613840758c5705660b0c3f887ff1fa11d8e53887630fd1315e3a580f294e30dd40978a710ef63542538d19114e247cc6b24a7189ce35e24facd790022036c4fa91910e961af407949f593ea1fd49848d6893eb) (q (ReplayFast.packedGroup 6 0x6545934e3f864a1b1241ac83519b938ee1a7835100a2096a719c91b123a187a716c4231ba60aa408b8c9b234a0bd2714c6f323b51c0636383548dfb1c0437e416b82d600aa712c31706222d4a710c2ed1c160bc270ed16b1fb20f7270cc40508022c9a70ac30506222e72707c04d273d382e03c87ee9c0f0c045be4e0396fa0c045ef4dff833a089a6d0cda106a937de18b830516c137c60958ec29bdb0c746f4c31b16f9378603982709bbb113c2d785569ba710943ab46a58d4a187a37ec6fd0c3d36c62e68db0995f173c6574dcf8a2213ba6e5c6f525f9371e20088469b8714448f14dbf8a2213c2344c69f0d1136ee20e83dc9b6b0ab43444db1889e13aa66ac3f919a936b60bd85569b5345cc8ba92109b430f441664d9d87f2450a6ccc46d0af93656148940a82e705cca2a4d8d807a4fb26c0c653243d20fe240883e9afb1324a7449bb893226ea629c28518a535e602f94f69aab017ca7c4d51891a53c26a7c2932809352602093909a8318cc9ce4d3d89024a7269cc01322a91e6666287989a631894a7e43758c620dd2257c033095d34b603094f28e8b0fa43a24d298a5a52b2693c0311bfd348608f91969a370f9c8bc4d13807a4fc2685c039278933fe01f9396854f01949a2423984720a9a67bc1d324e129c62e48a70904b01d44124ceb80824f12673c06d2819339603f94fe99c3126495b4cdd807e4d2a66dc071283533661fd942699ab173ca1a44a980a612a2668c07f27b933361439326902701ac4094cc9882e45323fdc2070ff5087e1fa821e998b1104a764cbd80aa4e1265ac081234d32ce02a92569963105ca5d4cafa286088405d816c99570fbc3d28845042251349974ca582b6328e1f78210993f144c2814c9b8842045c1154c97a2a213b20b9c0dd02e5321606f94aa98ff1bd41c04c7b996632c42e24c77837e4d02639c5c90a2617aa007c0b7006e003a637c107229931ae212875298cf1b6ca314c63835610741be4c5785da0bc405d943c989f0fdca1b834e96c71a8c378875094e3144c2784a3f8de61d424fac05324aa51924c4c5d1044125e634e861e92570fbc10949298de24b12493c425045523be2e284d70a05138e27185c490d318f4a81483f806a189c41f86510c4e496401a881d10364644900844b0b0a0d2a41ec0330c5220fa412c4b3267d0b0632082c104b5208e8c891b726492066039883c8fff4cf431c87f78dd648323ccc6390956020422f916d0dd717348df45ff80e2052c0f481c88bfb082c1068824832301fc97b819086eb0ce412641cd80fe06462b781cc81e30d7c1354097812e317c0c880f1026701bca6b40f181e235e42ff847b0f3201d41ba8445026628fa1bacd7901e217fc3cc807506ea382c26c84fe86eb35e407881910bfe1e64039807100ea046c1ba84d90d810dd62e180f10af20f341eb82eb06ea35e437584e70bfa38944118d410ac22d7a2fec05908f60dd46bc8485093a33846558dbf1c5a02dc9e185fd1c651e6672b820b0b7e083400384e109ce17b4375844129da00ac6b68d65079a0f5c175849119ce371c16a8509125d1bae3758e291c4a124470146eb8dd6382c2428e068dd711fc23e8e428d8335946b8847f1ad117fe0c880f106ea35e42ff800709c2395c105820d1b620f3411e94cb11d2357416a8cd08bff0f5c1e685c3041201d404e807300e2026c175857916ba4d1c49541919cae0dd46bc820b040e08342ff847b0322001c27080eb12f2139c15986eb047a00ac22089890d822182375ce57041a081c0c8800701d60acc6bc84e712f217fc23d837504121bac9238c7f05a21ffc3b388188dd706440038e571af225e42ff847b09ce083410380eb056613841ba83d704160f3417586c10dd64aec433886900551bae1ba85ff08f635e472b8191000e1384273820d040e03ac15987990ece12e44778e0e8d831bac3b386c0832317fc23d8e5701e20dd46bc85c300ea01cc04f806f00e215e44938157032225e427387990fed249e1e683d705d608244d88973133226f40ca892a8bff0dd407885ff000e055c1e6807307ae01bc17589b1124e01d46bc92bf125226e2495cd3105aa3332494ca3f09b2208c243849d1c51249e2ff80071af204ce9e1807502651e66106820701d60acc1ba8767125117fe72b85ff01591d9e31987988bff35e427091f481e718cc020876681e303c42ff8e5700ea12dc965847901e6169c05540f386ea17fc0788075096e110472b94ed041a082c01580071af2139c27080f30262140c6ba80e1154903ce0038e57015a04c40798d6490cb064c69440f3879a0f5c17588f711d2124c41140f1812e317c4328d791cae03c4079800709ce27d4495800706ea35e427f810912f2249a4fac209041a13fca6b811892574be471284811c0d03ce90980f190ca03cc0788d7907ae0f3426c84e1000e01cc03782eb125601bc668492b80e6329c9d18d5c90cb03c46ba40f381e20dd423d85ff0982131c72b80f31c5a24ac4328dcb09fe2626a6b8c4f09f92196495820d041201b49688ceb29ae219408c492b80e601bc6e592d119d503ce49580f3131125e6103820d12f103ce04e80f3000d26266bc8207041a346c4bcc2c301d524ae68d847b06ea03cc49349299c0636ec9688cdc924f081c10680eb056623bc313879926c523be35e8e069033) (ReplayFast.packedGroup 6 0x550e388871d0d89103e118840e867b1b3c0ae833c881f103c9a355418bba2bcaa9fc5dd1621103e2078b61060a2df2a90c211265e0554a90553da56a0b32a9dc15d15b154e6a88917528dd1f2e1cc940b1a35103e5c98b6129ce0fcca9b8b77081e516451a440f82ae2db418f8a9b081e0f9ca7381591a360e3c3d187d705461f2aa2cc41728b154de20b83ab22e2539aa9ad495273954ce30186aaaa630c9c1c0552f8b324a4a3e5c3e70f960842a96c41707e610ca16ec2dd10851dbe21e876eaa571c0c97e4841891a1974420552982c23c2aa93c5db189954963c987d706ce0a8c13082eaa57b107c95e55238cc6187a3b7c06d0ede339aa90c6c7286d4526209875b0dea4522a8fc40b0f261eb41b3822704c203b4175551d8eb61d4a0f3c1e70f4d544e1f79512a9cf539c5a9551b858a1904a8a551984de0baaa8bc63b04b948fe369923eaa2b011c12e521f8df206cc90f529583664a52a89c7a5108a084419b932ea7c717749f18b92aa230f9c0b08210a8f70584a3d550f8fbe54362008428aa1701140c147cb8f4e1eac3e5884d06761d0c121868b058d4f8e15493e30d5245daa83c3391ed54e2e02a938aaa0b1e9c3e5833aa9ff212c3ba8d1aa9f3005400d80a8a9a71b5c30f53cb87de4f2c49553f9a7f23feaa06c443087e1542352c04d00960d3234fc69f0d490096012801901d53896a6980470699055e0ab83b1281a055e0ab8e24a81b5034a7bc3f1247153d62889396a813502417a54f38a2211b4a78c11709fd53be08b8c9b0d524bf4a76c5030a0a144497b54e9855e034c05f54438d8e510aa73cda91535536623684fe9c4b3894a6c8bb0a9c3065c0c98b40a927524c177444f889e467aa6dc63d0d2953661868b7ca9af0abc05f54d5847e08f417654d3869a515412d54ad8c821a52350c6a10d4e187aa55c5250b2e527e2e6844f0aa152560dd81b50055523e9db807d05d5509e18d831516a54ede9db82f09d5f3af475882811d5d3676a138a4c9a7329740438b7699ab1e9490847a18a5a17123a4d1630e91079e3d081e682d733541fc82070ba24dcc3fd8d3902d6367296cc41d25b1518e10385d122c505fe36d85cf02fd4fd6a2a93f5069951561a6864506a1513620e837ea86b01fc0e44dbb864236ea70ace15286905fe0bf9436909f01dc0e142dd8812213c3c982dd0fad50f63ad9304a86f16648a5543597be0bec5d85157a2ae4cbaa13c08716c150962e684eaa28f105c8a347698ed20252a0dc41722dd4f2e3d593caa81b055ca0654118b8216f42a9508ba696422c759540da81a0bec1808b52a81b2d841868b9ca8171f1c2145409a5c21412a02c1a90459500e1f193fb82b608429fcc2811fc14fc6037807305d54ede35387ef05d5493e0d7924e9c0737dc701433f87ee0cfc9db53ed803200a40c24de9882e10c24a8c66b0d55055e18e815712a210546f4508b853e0a1484553d385063b324a8c15712a210646f65325877608b24a8c31d12a2380a703c52b0dda1b5471f495182ae105c18d9346929f2cc42ed8c3482af4c9418e93d3129e254470393ed0e724fc41378156a7e3381c154932527c64fb69e9831d18724fb42ee8b30a64b0c749e98e0722ee4fc470382a926494fc659886a90bba30e29f6c2311c0d4f8e35492fd0cde38829f0c5a70af93bde2408ef6a7a70ec49e953dd89f615f29ebcedb050e3c0a9e9d3331c0d4f16190837c9c0f0c747038bdf06020c747038b7ca76f0afc1ee53a3845e01dc8a64e078762381a9cfc04301514e761dd822aa73331b414e8c80817b02f492382caa72f11b427e4e07863a0fdc2168e0717bd4e4602180aa9c0f0fdc2168e06a70b380473a82a1192548b6337922ca6df01bc4bc80a8a6d701bc0568979802604623aacb6312f21d529b1cb270bba309a9abd357052a0a247e453579d6209f4757534ba6960a2c1448ebca6973fac1508eb0a68f2bcc2ee8b92a68b0fbca128210a683425476d829520b54cae19086f506fd4ca62d38202a46f0fbc91b532780860b12992c11705d54c5620c843082af09dc8aa820d02ae039c015531380ee02f2985c253189d4c1e03987eea60b1bd463552ff8a6a435297cc5810e654bae07482c4a5b31be40df8380a59751848cd94950a094b1e2e884f0a58b527c8cd827100fa15f2960c401072610a2380c1550e014afe0588ec2a57b1c0c3ab47498776453216ec2dd0e914aee9b484fca56f1b6c0bd8352a56b13cc6df93daa54711b4267529d97d6098c6114837884a20da942c06f00ee07f2941d2e10af949c69ed92578b7613ca929c1ad193549468ba892a9c5b1aa47165237908a1e941fb8cab12561d0c8bcc3d122f148b603c91d4a43f169c1c191f3a3a64b6a8f8c73d055a0f728ddc3f704a61b641a751b183524caa8d3c06f0159465e074821aa2f3030434582caa2b3094c36c83528777044c929436995e6176c5c742dd87760b741b44115822a4c128aac20b06464562735c3ef1cd608428a8c5a504053f6633e81118db21cca085c11102153c7e128817706a539c68588fbf06be43ba735d175265d1ebe65587ae9caf100c2028b109cab53241174837906e01e48a64d998b463662726c66b1c8f01f48ea4e1d87a20f0c1eb8e1c833b29dc0ce8a249c870f441e1834e8217042c0154c2582ce00aa0caca5d184a))))) (q (q (q (ReplayFast.packedGroup 6 0x446419a8041281e11fc9e491250f6e4bdc8e18fc503b60e82acdd1370a6a4462839d07308fe41b272ac4171ca9452e20983ab085916562e385952295145e28b85eca8f351bc3679478a9af0f9c108532b80f247326ffc3a7265520f614c883c9aa300cc6a84689881637fa158c2b10d110dd601e8374821f043ca6b46c586561b12accc3d7012e1a2c1e282caa9ab00cc7e84c57a9aa315a0ccc06303312dd60c78b74a63b01dc98e485188762142acbd5971852163453055978b1e162c53153d387c64f4aacac5bd09d5564e0838140ab2315bc784558f880e100c2008bd6ab1b56342c7858d17015636518858b145d4d5e9ab8eb305223f2aac5c54f069956261f68740ab0f17542eb8af4a56f0ecc95b53d3a816084a9d2c1672749420e9e99083050a3b729e9c29b27a556162ea95838bae55e62e98b42aacf17542eb89aca41310149044f0980fe11e2747c6710c3d3a1e7438e8f02523c225ddca430b1e2eea4bed57912f93cd6ab38e8f025e3cd2ac0c60308f13a2e08f81231d1555fe617858b186555f61e483bf069d55ee0a68184aac709ec1488ece938b08ec4e2554b8abe118a191c529064536ee1048dbaaa3f06141a94da181ce3684277497daa3e25f29ccd39905360a7c6f949c5847e0b1a4ccd54b13320c5cab14999938a2662abcc58f0b1625faabbc0611a7955d63458096a74b14b49d25573aae62a8c1828a9eaae70c4417d8ab2aae318e422f556f95b6163450b556d9f5a43dc1b290889b4301546d04b8d8b1a2e32ab5c5d109d54d3e06d802a86470c8c9a755698c82505a9d2c3232749559e09181271d71558e4cd830b2a95046600980110231274eab189d3062e0c045ec49d393d20bfc4e9556393722d741828b78aac3374c21292f7045d556e1df8756984b011461280ae9d0f048c08f8e869e2b556cab095631e2955960fa81ef1f9d558e08e8eb8aac304840928e86aabf01d4aaec0470159556e79a8f0902563a3aaacc047234d4d7639c832126b903c603480f0aaaf05dc0b383ba9b430fdc02780531b415506aa08f1502523ae2aa0c12d025e3a1aa92c16702ee04529e2c1ad0b4a15e25a6c07700f24f124e2c31115c526be4d79525138a55045a65525972e2d6c18689d085b30b6416a90b6935f54944d7499d933a5544182831715c926764ce89a305fe2662aa8cb0906022baa4c4c0df1311552e5758afb061a268aaa0c2f705f626daa9fc39d072626d24e1c7db0bc126be4d789c3061626c2a92c311060a0c5c5a3551f8b1a27ca4d7c2f905fe26ba4e2c30105ee2712a69c107297951ce00d80110315103608394be85b7103416d46d38da6534a3e7c0e10a2a472a3e4c10723ad0cee1df8752833b0cec0e5954b232e10643e482f32896071c0ce47c9a96a0cee19d83f507521f3c3e494512a3d1f3e19d9481075226fc18789ca8f93037410d919907960d9e16282cb00a2514a19dc33b2aa2465c60985dd16390ceeaaa9551232e54fc5c98ae1168a309c208838d06761f241b3944b14f50d9e18f81930f9e0d9a3e4c26104c62fcc20a94728677512c5c98bc5048a309c18f838d232e2d142088ae107ce555c53d8415021205640c9833b2a4a1f22a9fd5592a8255448cb9451060654faaacd5412aa2465c18785dd1605555e181830f17395506aa891972a81096665e825924c213baaaac3ab0165554e28a8fd0aaa355441d489ab0bba280aaa8c2312a970ea4a8fc9bf0606275aa7fc38901654c561f787a5108a24ac3a180c12a95465e20b8c6e85b71eb43c987d7044e0b6c1b34deda9fe45ca1d4cded075210648cb8753262a0ed41d4951f05e60d5c0cecf9f032b06740ca4763806a1d8a98ac3a906d20fd498a497980de25e405554e180fa468a427d427109d0676a70819caa3f0da49af8deca98f109498282f3039151860f7822ea87f011c05454278042006c08c536389f613e426653478482009c00e81c5070d4a7632186dc9c171094705914ca32f52d41d4436986360da210ac3e7042907ee1388de100fa07ea10ec5d102e208726f4c6db287d36761fd91969a73064ca8f43a987520c6c5c943a982ae0ea418d8b6c875337b4a1383f31a720ea41da8de920024d8c1c693469a7334e43d494269a73509ca288369284e0fcc6ce94391a7254fc9b18ec304c637847f84d9da84e0fcc20b843107560da408d8d391d8637847f8929d2aa134e66ce8d390d32098c82194611fe14a760588de1045e3fc4038937f002a114c022953903924a742e694c6aaa32adc1318ac2aa770564a9d554f848a3f7aaa6c6f9038954de02882c4843b039410e5533837e326aa97cbcd07162f52a73c3e50e855016376852b0aed0b4e1698366a7c70eeca02802a8823102c2088c26a6bf0fd49af4e2da2f61a0ca99436986d237b25bbc023003a0462207c41f0d861a743ab44098de654ba1b5c6f50ead0da6a738369081e10641b58af327c6539c20783f308110daea7383691c5a103a1b4c36b081e10643ad82f306d110263ad943886d72d84a9b8b770812055c5b68b77081e2a6ca7383f3083208bc0c7831f0eb631ac36f843107120ed41b58a350f9f1f3c3d28d1aaa971a2c164554987ce0564a828d1a8d87187c37e86a30ead103e2078b92865b1b0c296832c881f103caa0554786520dfa362c52f0d895516787812d1fed) (ReplayFast.packedGroup 6 0x19a49a88fb98d66385a7d0c6b31ced374632086451f42194c35c8dd09f431ae49a68e789e8319443298dc09e7b38c426c8e269e57396c26c8e449e53357c6668cd29e43189c3128e1a9e0f0ae48fc4f0580e65572780c6270902496277ac3f504351b4629a862f0da11b9e2af86590dcd3b26035856508d539c619b8834851b3abc14c828d1f912ff68df8cb4886f10dca8641ab83562ff271bc4192a392eb620b822e849f00f4318824e8bf74e042b085fb0b261b4441488048ab701c4022855a8f671ecc9e447d386be0e7c3e887d30fc617e23e9c7d30fa220a43f18bac9c1717ec36847c1854e24343c487c08f7b1ef49594c4f88f601a45fec6610cfd2fde15c8b4894c301bc05549498066537a417c1d90ac2164a3b9c05f050a024a112c65d246503de3878717200101a607b86390c6a18ec38b87090e1e01a43e991b7044a440483e911914c244fa112c70f0e121c5c310863b0c6a18e40d580f7129201a43e991b7044a20bc3b9906c905f12446274225844a41cc3b9847f0082438c9e491268ee7435488d833505720922112d11908fe4492034c069129203dc0d586390c76188438b87090e1e41cc807847f0082438c89391b9279101a64a4822501ee06ac31c863b0cfa1c5c38486610e1e4cf437c930717fa1244034882f0ee62fda5fed2f721aa446c8368fb917fa4272034c94901ee06ac31d870f092201a43d88bf797ee313e1328fd109ea1abc83f4bf7929219f407b86390c6a18ec38b87090e1e41f4ace8313046901a60d5894909221f8c5fb8661044a4cf437c93070cfa03dcad887170e1e01a25fec1db06be0cd41cf4069a5ee1abc5fe80691f8e13d47df4bfda16213d48634069a5ee01a45fe835f1ce213d48834bfd96e20c1c1334bf78fc61984112933d0df24c1c33e92f701ee18e431a863b0c421c5c38487150e1e440483e959b218244fc7e28335175b1b442fd93b0929318d438a870f12922eb435d9136975b44dc89484f50d5e44e24a4c9490e1e1c5489049498e1e1c5433087090e2e19f431d86350c7206ac07b8225222e25243d887e30f6a1e243db91c3226e44ec87c907908fa0cd402082b922522eb405881cf100e0e841ac8307260e339c85e4bad826e04d4795890d1e85252638787150e121c5c31d86350c7203dc88b894920ee43c489a8a6180824f224a4d07904cb0ae411a42258c721c543878225222e1c3c38a82251e021c3c38a87170cfa06ac11290f901ee18ec3848035090641e4acf913b100e0d647e1422581ee06ac31c86350c7619f431087170e121c3c1128f0509324462112c225091a126486a81e32222446c83692f700663ee4403835906be4b8484e42258d1e3b247838ef50a6a08d4020918681ef06ac31c863b0cfa1c5c33087150e1e03dc11291332b46126423f95b31d921be413e93411df602043f742258e1e1c5411295a501ed089607b86390c761c3c112828f20d90896112868f01ee06ac31c863b0cfa188438b87090cc21c54387849108fe44544a486f9260e42ac865905b25ee209427b84f504ca3c8479e8fa100d241fc01d835f05be195c226916704d9252623f8621267a56e49059126844b06ac31c86350c761c5c330870f223256a423f80730fde449437c933c81ef06ac31c87170e2a1c3c87c90d509323bb40d5870f0e2a1c2438b90f90c72435423f84910c7619f431095bf21de438c83584f725ee4cf441280411e823ecc27a86f91e52113403180b7220e4b843f390950f1a0b7c11280f6928f0ce47ba4265a0da420429a9078835756c431c86350c7619f431087170e12198438a870f189e06ac132894716d238dc1c88bf6928f099438787150cc21c2438b867d0c7618d431c95b1189e06ac4a38b7307164354880906b0d1e1d9a4a3c70f0e2a198438487170cfa18ec31a86392b62313c18c81aa84cb19f437a86f90e1e1c5433087090e2e18ec31a86392b62313c0d582650d970c645c342658bb20c645c141ab8c0e18845fe82650dea30bc0d5840d8bba2caa0d5cb790c161824365839b14c206ac64d840d13a51b2e20e90f92216440483592ff0d1e0ce46148bad1efa17342a884f3029a0354025953484cb25245bc8bfd128e30541c690f921aa442c880906b25fe1b2c3468c2919d617343f38551102e149413287051856425470585db1655313e31095bd2b6e30545bc832f1c6e0e5453092b71852566c3478c4f175956de5bc86f9064230ac8dd834f175a56dc3479137224a56a42b091a51f8938de86a910120d61a3c0208e36ab7f4bfc87c55bd86260c646278b4eab4b18ecad255bb8b9251fa7e1d12125ee4b847e1835f21794bfe97f910aab7318e431d907920da41cc24c933d1d9156de1df83c125ee32d41be55b582aa155a899d1331de956cead98ec904fa3bb2ad9d3411dea32d423f8efaab37566c89f5499a8e65262ad8c70f0e2e02ca865c04104fa56c486591b98f7214d48dc844cab63093c13e8335219542ae83990ab04fa438aad7d1a70a0956b62e68550a417010429a8335241544ce836829521a944567e89115226656b402085352417482c22655ad9fa244cc19a90eeab5701cc8ea55a9a20241f413e90c0ab4f4bcc65a55a3a1f2568c83c55a5851e41e2ad1c2951e01568607082c8ab3f120c0eb912125ee3f0a8c3d1870899567689f910120fa)) (q (ReplayFast.packedGroup 6 0x376c1428861218e0c2417688ea84b72e1c34c8b5c83ef18ec9f78d7f07b207dc31d93ef079e476433282ed01de003c6af82d726562d741428d5e81df18ec00780ef1016096c26493ef08ea04d46bf8cd31932327223ac25b099255640fb425b8a2218ec00783d9079e4fbc9988c8718d20bb416b8b5d050631b43948c9281df096c0778c8284b718ec23084c928324fbc0b195590a0907de230863b27de14120b1c3d9078e058a077cc710c5603bc0fb8c8f0e1e324a0fbcc8b18e218ec230800f0e7a1cec2de85c104761b7c64987270aa231f42bb85350abe30ec4b0867b0c3d03be638800f26921c8462c8c7d0e461c246368c8f0abe460a007c0ef08ea4e2c23d93db001e096c0fb92af1ad631842468d7288eb003c12d8d6b18c2120c6b3443b8b7a13b440584ea83ef0f1c2de83d50b821b6ca84855481df35dc12d800f1ad6123c6304021a43231e42478e26801f096c23d83d9078e011c007843b2a2e095c9c5825d275a19040108e2f1c7241cc83680ef0162058e09b82ca81df01cc7a080711a7e37040378ce3079e0f540e7809b03f207dc6f380ef1a21008621d938b008e545c007806f00e201cc12d847b0042350c09b80b11ace0f3c1ec82eb090211fc6768dcd1cb20b540fc816281df0cdc077443b801e01bc12d843b09fd008683980208877096c23d83d9078e10ec05881371ad611d42408d6721c632f223ac25b001e01bc00f873d0e7608ec23a8d768877003c037801f04b61cf439d823b0876180471784758c7611d430f4601801e01c412d8d3f00e637040378ce30136073c19783cf07aa3d040778de703f21802077c22b07120a2c1af837d136a2ba407791ea8877003c0e7832f00e201cc21d848b09021dbc1c48c250f7a0f1c1ea8d470d6234ea612c3c707aa37246de86b183ee1ac23dec35f05161ef23b7c3c707aa18040fc81f71bc61ac694583508c03096c23d85bd0b8241b484e93db086a41c221dc00f00de096c21d8d7708eb197c28241639a9637341e783d502c637ca21dc3cf07b2003c037807305d6026c00f873d0e7608ec30f825322de26ba007c04704b611ec007843f0c12184412e843b20da19fc72c8e2f08fe384221dc47b015e0f1c1ea86010e4235dc21d84811ad510ee21f8d668043384423e8e48801f11ec02380ad015e0f641e383d5001e05140108fb90d624e2a010c3d908f6011c056800f028a0084057825b078e0f5411d847525de07e421d80d927ea095a21dc04708f60f64056800f028a0b662de84ec828b4cfc09a80be801f011c23d80af039e02b412d873d07b21cec1e383cf0b7a0f542e0823b0056051468a8fb9267e04d46a1832f184a054c0f781a51c4a51549db82cb0c3e07ec26c906d001e38ac72c8c7b1c1a33a46f78dc90cbe0b6401d80b7050608dc3b7400f995237046568ce31c0a344411b8065087614dc0074ca988fe32a466f8dbd1a1a378c01b80b7046e0b54141876e9f7311ec02380af04b616f42e084752716319c9ed4dc5893a121471745499c5639642438f2a88eb11d42a48e2b08fa39122a4c49108fe389a23ace051c121214706425b88f6152423a955f0a2a096a6a1c3d9078e095c12e86410595345694092ef02a5096e12d8d6722423efc33486bd1c9d1ac694586008a93096c86a85491c220b0e86a82c31979152612d847b0942128c1e383d50d624e2c7df93db0cd21acc72f907f0a920d443958e7e8d63382427a8fb888eb096c6388fbf0cd2321c86a8c810d6231e4136d0ef1979096e220873d0e7608ec136861f08ea08ec39d873d088209b430f86692242125c24d847b04b620963598c868cdb321c63483d9079e0bb414390c084b708ec39d873d0882187c33483d907aa1704023955f04b6194c94092ef02a600ac06c94688ca71acc72f4601a5de07e41a8426da242124c24b849b088a11ec1e783d50c8a09b463c90811ca2011c03a80af25024bbc0fc8d431a2a32e46f58cf71b8909b632286410c4e10ec1e783d509ee209402c807f010201d462e8c6918fa320c6458c550ca613d4643868105be09b4647871906fa19b2136c2370d7e0d9430087c504d9209632084450b7a209402684f2904b180c27b864108f2318422083d9078e08ec41280af017e0b2c01593a504ad448686a8d76a23708dc19780af039e10ec1ec83d50b8204d409b8ced196e02fc032802b184a05140a98d1d001e4a0429b8e58a1ab08ec31d90d4a1830b5c5ac466d8e761ce433690c099734b8465c8cb49cfb13d473e4e718d7e39c2747c73d0e76110474751198abe481288bd2e70129445639d87390cde0dec382511180a24f7a885c48119b9441e35e86b918f21364641510198f2127463e50f989ea385a877c3d9078e136c871c4d905950b0e7df86691cda438c65b82c30d5e39a2871cfbf0cd239b41ec83c701820b2c26c86b51c91435639e873b0882548a865c02f0256024a863c73d0e721aac16887e8a18315b438250ab8dc237f46ed835f1aad42068408e0d0926391284ecdef0916379a840c497093a382283fc6470951393e3598e4ea0fb1bdc2bb50799ad6122c6b95073a0e6121c2498e04a0e7389c2408e08a0db41b4240848b1c1941b671584971c09416e26c8e789f8f48d471e4fc38b4615da7dfc73d0e7608ec21f86470c3d3746220873d0e7608ec6e8861f0c96) (q (ReplayFast.packedGroup 6 0x194488c400983ee1944002826b0b0203bc230800f0e7616f439c85c10476154479083471c3619e440d881f0fc648048e193031a76002429c8d0d0132134c638860125860d2c19783451c3e15742c28de310c20e7c30192908013386c2c085c10b7a154400783c707aa2e042698047013234342fd80091bc517ee1ec83cf0faa4dfc09a8f28868f07dc002826b107e16042e085bd0aa2194400783470a6a14dc6458d23013247b46a9881b24024c0a1a3c1f7000a003c32891af1a7900261a8833716d50016135858101de1184007873b000a134c0048e11190201842fd86452692504468e86dd1376077c29b834704021db46f98e73051246946e645fb81de00247088005190200d4135800f1cde14d467087e70fda1fc490091ad0f064b0c4178e731a9646946e68d551be61c4c73a4009800a002414f8c70801303bc1358581000a1cec9cc80090c8a4d241a394110db90026077826b000a160423084d3001e1cec2de85c10aa20024320829f191614d4143895518d2540c4124009800a1ae414f8c82800b03bc0029349086a35dc2fd8009053a34222fdc0ef000a10d447a8d768013003c077826b000a10d46bb86510fca1f9c90080090bf61c1c70045fba23237f2004c00f01de09ac0238005275a0cbc6bb87e50fce48043f6879703c24ba400493088b2307842af882d0ed9001607780051aed02660388047078e16f40f4943f23ce04dc110400584d616042e085bd0aa2011c00783d9079e194479080051c3602649818d530b221f541438dd88b2300142c84099801e1fd48c88cff1a4602642c8c29d1bf5026621783450bf619040b19420800b001404c85910e5e1c4c1438dde8e5f09ac0078651050e36e46de853508e9164600285910dcf357c1458d628b2316441438d328b23011c03881ef26fe14640574099800a3c8413585810b8216f42a8800f0b221b9c29a85391c3e34ec686809903de4442373c0050b22118413585810b8215dc2de8551008e03bc00792f91842157c61d872f0dce34ec480937e8dcf157c00786e7100a200c8c89201252e000495346e788c216042e085770dce2ba2610c2871bb52ba60238581001e30ec57485928dcf01640378071199e3604699459188c209ac2c085c10aee19442de8551008e03bc00783cf07aa08ec0c7856126060e1c3fc87870b2214d49c08961184a30840c9801b264a2cea2c8ce1f1b7a1afc1b286e6800b09ac32885810b8216f42a880ef001e01cc002859126061fe43c38c250a6a14e470f8d0d0d7e1b9c1ac8363260e378c301842e984b158423085810b8215dc023800f270230ec3998ae995d21cba2c8c46104d616042e085bd0aa23c84002857700e6011c077800f07b20f3c2c887d51aae34ec2af853518761cbc0058ae9839e2404054400b8abe002c3b64901808e1ce429181370ec20ec46a147d580e64dfc1b881350e134edc6f0459184d6160400280ef0e650016328826b001e4c8c8d2800526061c22002c66f260e0d641359323001e1fd43fc91910f3646b43ea806b11ea14d494b80050b2123d614e8de28fab46949918709853a34da2c8c5610b22175c0d0447583b64e02135c00f08ea1c243ea81f7120238346f7829d1bde398c3128651269a207440d91910fc6480488588f51a3231f41358dc9234a4ebc6a3426b80da4b3c13582251a8e26d61ac855d0bfd24064da8901098e1c2407793850faa07dc3128651001e19e440d920115d201849844ae9920226d42638c92936b240426381f70e1211d43888e1f136a55dc647490183ee1c2423a800f0e72362c2f489010e2226d614e8dfc92032e1c409c5d517091f5623a87d51026360a47ac6511a59204e23a881291d7018401881dd01292186900873d0e7623e430f866f246a36f2409c70b1b0d1f567318e610e0e399a384c4751b0e1c6423a87091cc51dfe91d8cdc8e131c4c733460197021b3c5b445fb808e0d140fa94f9031111d632c800f08ea17ec300877f1c1a385c38e872b1e42378c04c8547053a1c223bfc5fb0efe1cac6b9477f8c0217ec23a83c7079e1ce46bf877f0bd21dbe21687608c0314442fd84750dbe03bc230800f079e0f542e08e111cb239b43958df30ede18046a5857f07024c5a3b7cdf30cb21b7c1e783d5190200d43b78dcd0f7b0dfc14491fa8edf1dbc64047098cf2206c9008708813336f404c8de28eff189c0078def053a3c0440d9201013237242a38708813301b404c476f8a8e33b49cc93e48e13003c409930900c2019c6748c550c02333a358c1352ab1180602384c7250117ee23a80ef1cea39fc71185fb0d7239ea2fdc627001e1cf440594ad19960acc01d84490fd61e2448684f919e911d635981f6885f01449e641f79aee03be0fb851903ee1314077842f0c761cf439d823b0cf6187c00c951708c2170436f85770bf6157c2b28d470d6218041d884751bdd1ac6142829b1b924ac46f745fb92020c6c43b4475878e0f3c21686b0885f07dc26280ef0c76003c39e873b078e0f3c11d867b0c3e1dfc00c951708ea387c3878717085e1ac46f14475865e0f1c1e7803508ea1c3c3848717085e17ec8d286010d620a146dc45fb8bf61ac614d86008bf737ec6f78d370c5e14d40ec85fa8c03218418e88f488eb0cbc0308e6308ea1fbc1ac83a71bfa0a6c0f1839f0faa025223ac3d9079e) (ReplayFast.packedGroup 6 0xda630d88fd0902227446d847b08fe40ac2418ebd127a3fec00f80191e3200ec4a592e323ee02ac7ae8f99039e051c226880f0bc20da443c444d9202544c8c9844c9297186c47e8481113a236c28a901e889b2114480932f0c5e113249ec01f003203ba47ec61b08f6110446d90152036126c75b84972026110400f80190e561c747fa9017015e4bbc2d88f570a760a7447e48db88f61844304867e913b186c220843f1132227439388db2006121480348db892211f4809489d888210fc44e9003090e402244ec47d0926405244cc441087e403c23e901a90df126c77b4369841e0da2416c92d1945207e40785e08c3721bc30d893d103e236c44e89652a7220b446f89551296259410784410052006421f84cf014e22640c2815b1f0d255646d881f113a186c437820f129625547ac85b727d925564b2815b0b6e22624a5c81f113a236c4b2953911be146443745e38bc635b46b788732051227644e886e91b721bc2d6843f0886467c47a88da928b1104221928e903f24f430d886f128a17842c0882d0ba617544a58511103d252e2c08441088625849478968928b21bc21f880f0f4a211449594dd01821a2c6e7493d90de144449e48db8b9a5032412c8db104a10fc2f38d671aca458a49ec61b11b710fc802489d8a3a252a439c5e522c521861f884328c3721bc44e85070c3624f44308507088221dc2eb859711b613fc0838872927b141c4a5486192ca1734430461b90de227428383ef0c2e1844304861b087e54e44a285a30b6e21dc46f8899127a4fea4a2c5b3113923e62038428913b2274283843f0882133c00f801911f202a44a2894b8b9221824a2c5071132185c30886090c3610fc40f8965194a24f63d5884d29ba45cc34593a71c6523e6283843f0882227426780a710c2172446f9539103e259246fc87902ae24f244ec443088221dc2bb85d50a0e10fc26684cf0a1e237c05386f301ee1be4484889d072a251246fc443088215dc379887c90ef174c2eb85070882237c27f81070a1e21da439c50f10e521be47c895910de110422185d30baa255c947895c925b45d4a6e49018f4a2114651853b265d23e62e4851310c123d636381551cd521be2c0886e91271ce48b145e38bd236242f1486f91ea141c47c88d70412178c4ac85d30baa17844ab895d101e53bc28a87390f4a24b443786eb19460c144aa815b129632c444948f98bae144c4ac48f5888221842e489590bae175446b895d09fe53bc083892d061221ba2f1c5e90bc6362c8b14861887e5314276868b108f0304417d25129b920b629a85371cd5209621f900e903f10fc22185cd0aa2509427686c70d1603049e548058a7611321b7cfd129aa4f221b6c36f06d9200e0ae8159152d1fce5b58a9302b628a23f6c07325b91f9608e808e8f7b016c09284a101251e5e02e803303ae0a5404a474b8a76337419b919287db0fb48ae472f8e5e3e4c2b190188e5f15842af8f9c8cdb19b47aa85351ec119b629c8537201519162d885568bf7038465e42e785ce17ec80f848b202117ee24e8485202910ee149828f1ff50b9e173901c868f48ec67542e78d7a40aa16bc041089509b602a8009198a4fa2004c0091ade09b400242c387de211ca6e40098d7a002400282c3098635da161c009224200149c5805527b60b5c28382e702f60b0a173c3c707aa1b6c1a842d78a0e00149ed80092242191c02a85c1086a10bc97a81f90587484c057400f991e0d843364009801200147df86bd058638bc32f86b51c69002623085070e7a001421f873b0c8e00240028fbf001e441c35a8c810cbe321a007c6bb001e04bc35e86b5068e39dc6ea82d710161fcc1734347800a3efc007865f1cd2373440587f3196d0b9e9b68cbe85af0a146ea4005800a141c21d416380ea12dc17380af250207e41c040ef83f202ba002c0051ade03bc34582d70c8a058c71786af0bf5058e31d90d518ea1324a0c93ef02c60d1c71a464585ae35bc00286451c5e1cbc3948e408e5f00142888de70c76003c39e873b04761cbc30f829b11f11cbe6f383cf07aa19843328e3d0f7a3702322d0d51aee0b5e16b86451add1a5e03893928c8b00146b585fb89ea35fa1a3c0470d2e56ba16bcd6f0d5a03be00280ef1c0a38c44058cad00760b5c71783470d6638d21cfc81d23221d2a1a3c34718ea55a4159880b195a00ec16b8e2f0c4e003c3a587eb23221e2440e890d19c6151c6e0828727f90d1e4058cad00760b5c7178641001e1cec14f81290d6638d41a38dc10e961ba43b94347aa06144447c42d7901632b4320800f0e7a52b415982d718ea0d1c6e0851126610d1e094828500be1dcc3bd87790ed61f8c486929919c613e471a42d7801e0f641e78739099235f49f78dc11c6a0bb412d82831c821ca46f340ef801e1cf439d823b088243540778e111cd2202c3208cb71d1e187c01d8dcd0c9619a473682d7068e320402380750966557c88d825c868f0a14094805f277a1dca077c4f501dd09ae94b917d23d903be1ec83cf04d603bc1a2c2871abd09ae007823b04d63e843208e8f1ba109ae40d87e304761acc73b86411d1e375466684f719e107de1ec83cf01df46a48e9409980ce4c22002c0050875002691584fc800b003c135800503ee194400493491ace47b498c881b24024c0c67c80991a4a469491a8d048133)))) (q (q (ReplayFast.packedGroup 6 0x32e065818291a3200c3f948cd919a23445c58589171123462c68585171d23365188a350b0628ca464c0050c82540a2fec0050bfa001a001cc5b00064872461c01524e922fe45f8ebd050a3faa45fc29f050e3ac245dc3a527551d8e08294be8c13143c2f0402587c20e64214401f87c623e200cc2950ec500160028019004a007c30440258f5200921d1c413074522e620a9176916b3fbc82082df1e7100a606e82c4804b009401448ad87d64fea1d1c3a3277d00960129462915322e47ef48a599aa203a450d051051e4fe2311c727209100a60148609800a22b400c4029800a00a2220c10905dd0096012844109fa1ce400286090c46006428885d512b9185e0048d9f1b2e14d46d746098b7a182439388ba8c13185c30486951142009435c86af1cd922860128e770d6639a244cc00905723f4242cc3d910b1224e24384a11ddd2206ab18fd090f30574a3c4877a0960a14763485d8b6a21ca366c3f112ad178e3678f8c8a3b235c68d436987e65162012c3690052009428383690bc61472308c7590be1178e34585c9012e224a221c611012d009601285e30885184635c8d748887006400f8368887f03848d5436990ba184430b86ab0d9a0da421f85dd1142110c18a88d0887f185c3668609087e22a4ab584430d29217630886170d561b34220885d021213fa42ec6170c221aac366836910b9216600482c6904b105417583c324711b3630886170d561454118885d0d9a0c6c48446cd8462177418d88cc8b7300241ec83c7058d110e21f85d101d213b21b4c44129e10b9e1fa92390e5250c2012c2e70c2e18443558025113208c431188a4804b185c30882e70d56188c4128873088210fc28884cd004a04246774025804a0064221902906d22162221c7610e524cca012c6170c1210fc012869509dd10e61fa842c85cf21cc014c019003f00a400f88c310f21094173875b14510b9e17386cc886f07747a642e78e72518c21b862305ce209221bca9310f210dc4b485cd10f225a42c08877101e211446183e50e8223242e688450bbe16e41b488bf07ca1d0421c8742886f21e421288c30882110c379857f037e2a4c4408369086e22d2549c73928c522061b4888090f3175c54946cd8e721b34103887922c52a4e39c9463114121de43b85e0928b106454948c3928a1ce4a3185d306d2230a450c36911412a5e2478ef095271d6ca414a29a98e08ba4a2c5a7128926eea6392a492d308244494965884a0bca48ed18d1a352416004938c91bf1b6c2d88dac918b1b3c7b0425f8d9e3f6a00cc01906d2231421f85d101be52ca00cc965123a237c19780190c12097c30b86950d1e24147eb496586d21ea4462496183263d124acc5150285241612289048447174406f822292af0e8c9b34955884a52ea4a5c5d1294524f6190841f18fd24067fa8eb3091e3fea3e3c0a7040908463e3821091fb0f9496048db882e522a46bd18d0bc1232621f900f005200640c28369117e14ec7b248bb9b1636248b148b99d8609fc7f848b18e721712456c5d511512166287885891530da446448a592ba177446b489da066403c29b8f649133185c304843f0a22214cab5487d883e37fa43cc5d10d9921ce2e4949690bb21742ee887c90a71ea434a482586d222ea40bc29304f642ca366c36911711b261e5842c8d83105490b46238c461b2424586c108f61844304843f0cfe4022364c43f0d82110480146c18c4611fc24b844111b64052316c62d1e0d188e304847b0c2219fc21f90070c46120481546238882404a30dc6591d911796803901309063aea21bc2f3128a1d6c2c085a3117222ec284839307ca10dc2f0444da5523ffa21cc5b70a661c9c21f8439201214ec2268f5c887316dc299872b087e179421c8ff30a7611347a945e58a66110421f90030a763d5c226c5d127d910e62db871d0e56194436486cf0d9a11ec2998369087200a400c868d0d1e17444298881030a22c4454881707ee206c1a8862306420e5445a42e78a220da422084ff05ce216418d88a485cf04244528303115900162e4836905ce113428985e5000a179e2d99496800b0b9c45d85cb000a11046b588730bd9001617388930c2e1844220843f088617140028d5b09fa13fc35582e91abe09ec86345e585ce11342218d8b0be616cc45d85cb0b8914762e494c4889b081c45d851d0b7e49ca173c441087e0b9a1b4c441087e186c1b482e7889a179417386c11ad211f42f145e5888235ac24088db1aed0b9e41284430bce0b9c2f285c485cf110446d82e68bcf110c2f385c4904b1134220901b113211fc2f19032889b2094220843f1ace403c8018d65090a21cc80343698c3611ec30886090882007c00c843f113a236c65383691ace400c804848f09163ad4803844d10f2178440787a5108a328c997803711fa073c0fc81f11fe63e4467b8fe3271a4c1c7e683590876201a47ec01f003202ba43cc369087e1104801861b11b640242459007091e3ad423d801f003202bc21f81f91fe60a74482444d86d210fc22090030c36227446d90090916401c2478eb5200a11ec00f801912563c443d287ab026e203c42692e3015617849978f5503f2237c19b8ff286d3186c44e88db08f6007c47e848308fe120480f902b1d7a24f47fd8369018204dc49592e30f4a1eac7ae880f109a1784997833711bd) (ReplayFast.packedGroup 6 0x7cc363800907aa0f1c1a7823d03ee367c14b8c79093a3a3c31f8e5b05b22fda24ec6750d7215220fbc48b093a07dc71384d9190d07de11e8e8f0c7e07dc35c8e7709ea323a0fbc23d1d1e18fc35681f7191d125e6f7909d093a07dc6f541f3847a07cc245849d092e1804356889914623a3c79e906c9463190c31e8e129133394482d8e1a8c03125c24e848b047a180474788990c8639f47284899a1f24202300c0050e7a1cec8368e391c6a190c91541f3847a39840f9908120da3a3c27a863d1cbe1ab472d41f3800a08f433a873d0e76190c747922b0a921ab472f40f1984a051400483d9078e0f5437381f301e2315444c8a310c022d2c6328c7d1916125c638854f09b2136c1a68c59190631441668b48969700241ec83c70b7a0f542e084a30936367c7308e0d0a9e136426d834d1a32396c1668c7b16930ccc574c2bd169128c66f784a318d9226663484a31b91180600483d5078e1b1c1a786e7079e18046328c7d066a122c62d8c7525ee0df462e835f16c9180600483d5078e1b1c1a786e70946123c6cf8e2b006631e49e48c7f0f624bdc3f192cf1a8d03c66128145001207cc3738d8b1ac603c463e8d9f1b9228c45148c9281e300243738c611abe356c0f1883d145218a46b58d8725ee03c21c2c38b2a1907ce61281451b160f1c1e786e70c020b640f98b4f062610b45bc41f380920f3c1ea81f306fa1b9c1e385bd0e72170444c83850af201d464e4385870a41e244cc6750e6617042bd804905b219d4004873d078e16f41ea854f29b60d340a98ca1213a2d2c57484db11322e248374b4b8e722d2c5aa8b5116921b843294ca180ea11e405686130a2a255c2784601828a362c61281f30dce18043838c810e722e1c1e783d506fa2dcc2e0857b21562e0a300c145079e0f546c58c2503e60df400486e7078e16f42e0834f0aa232845b986011bf637641af8d5299433094640d06d210213d46404b6b815a10b428d876083e7002437383c70b7a0f542e0855b069a32842a98ca7169a2da45b5906d25ee07ca653c55b0b8216f4650855300120f541e3834d0e761b7431e8ca7008613ca653c3c70b7a01c41e787391939328603883c7079e16f439c8049193b02b4216926d0ec1324e3838e6281e3357c0788d2a991f396c24e8e4a9817302c5c54c799bde0cd47304c0b9816358a30bce39066a379a0f9c3d5079e0dfc00483c7069e185c63c8c7f0a6a37ec6ec81f31d0131fe1ea83cf06fe37bc6e481f31cc531e61ea83cf06fe378c6de81f31c3d316e647800918ca31b41e783d518d20dfc0f9c27d03e528c600483d5078e0d3c6f78e61052a28c2420c1e3108130966bb8d8b028a0f3c1e3842d0b7a1ce461294970ec130963938d8a98170cd46c14b4d80122d346c98daf066e34025a6d215066a0ce46844b3595aa302ca9c8c3e8fab2a1c58b8709aa722cd2374c665260d194e0048db3066634920fcc6430e65058e68586e92195051663f81f902c6362c395814509461c2427a8652828b362c38f8c790e561c4c0a281f9068a058c62d88210f022d3427a87d4969b00241ec83cf0e720bb45ae825b1abe36ac184894980be25220fcc163169a07e427a8c2499031acc35c8e5f1cee125c26c8e1683f3058c6c581f90e5641b428384d91902321e35c8e309903122c35c8f2b20d907e60a281631b160d1438f87130e5631e462d881b240207e47e38dda83f317042bb834503f217042bb800918b6207440d91b70fc632046cd8dc1069233349448cad19c634fc09b804300de07bc0554c81a61e4d4c6e441f983f231d49878c7c8fab00246ad8d871ad635cc31492c3253653f20a2cd8b0e56362c0b1814503f21c4c0fb8c610e1217042bb8b831ae635ac0308009107e157c6d98e1f1a9e136c66347098946123c3958e2a83f30024149829f18c9051638980090fda051438480b103f2356c6c38d7319fa359c149864f26311c2639c81350e12146c9b0470980e60f641e78708828b00143f68073047a0f641e783d50b82012425e87d5028a3f3a63fcb4d1aed31e600486290c4a36ba62dd3fd0cf2193c6ed4c55a20212842518e44984b35fc3598d7698430a4c13d8dcc9713226415c8dc51cb5058e5a68b8902c5226644c8e4a97132e246108c250d72392a612c6bd18432e2472486bb1cd12ba60048c2115d2369a610c2b9056e32ea5c4c2d90e7a18fc34a42d980120f641e382c509ce21620b1cb4d1aee56546c580090d7a3f441498e4f1c1200247e8873d02c631e424d82d90566536c7288ceb2322207469887131ca50b6624d80090ece3f420b1c2d9079e2e240b1860b299645ec27d82b320e61d9a0b1d1f507b20f3c1ea85c100862e2461084ff05d619c465a9323231e1fbc0b1857a9843001402183d50b8204c405d956501552e2639c8b891c592e2e0048d5a9713010c39e83cf0e721aac33484ff01c201bc0559461248d2d363948d8a95d30aec6504a9382460ae49114a31866a2da2514c3cf07aa1b7c1bf91fa92d300142e5810d12d20f3c1e3822f0ff6453c8a14969800a144c2e582070b8a25a407283bb13eb05348b283bf228525a62e5820709e213b44fa92868d4b13c44fa84ec84ef001420d82a9064209dc8aa820d2b321a940158b4d2a31257620c875692af0014067934e9213001406b92e491f33e3c75981d11ea5)) (q (ReplayFast.packedGroup 6 0x13fa62dcc5b1d523eac0ee8f4a98b7316c74e81d71ee9316e0e981d11dbd125e178849705d5216697088b888c722844724277864209dc39d800910b2118c1a74c5988da33ba0f3c1e719452e2e3ac86f30b3e1d44a3f85f30b762e2a62bc51509e1315628585e098a3041c1164c258842041411546ff8a5a06dc2bd46fb8dfe1bec0fb45eb8afa15ec27a85bb0bd5302e236857891930aa44644bf785524684464c2eb22d223241624b8b89ea15da108c3e30422007a5c4c7a5108a54822aac555198215425c0c4070f970f843e54b798f4a2114651915f0e812dae351869d03ed2da624a8162813f029404f802a96b31be40d993e096af0a1494c4b558076112a5a7c035092a017c6d24b4b857603225a4c0bb00960012110d14d077e0882518ccbd2ad213ba514c05b192925a6666922928252546341866903ed1f9602d802f0fc924a68138f39024a3b02434d3d310d20b0a072c45301ca13b244cc513266a081c2e485b30b3e16d400089690b8a453427f822d02a21074a1a486981821a2c53843d587aa0f1c004834d0db920fe2e49446835f06940d78956902b1a742814005800a453a3fbc0051ca91dbe00295568eab0014a9246d3800a1b4a37ec00529291b9e00293e28d8700148d846a1800a1b0a207c005081d1a7e00293248cdf00143504653800a1a7a0b5c00502d5190e00287548c7f00149ce4115800a04521ddc0050775042e002810a8c43001470e461f800a1bf230bc005195d17a60028c56897b00144944497800a540a231c00510d10d2e00294c882d300140b4416d800a05b210bc005042d036600280d882e700140b94333800a4c7216bc00524790936002922a83ef001430f402b800a00aa0f9c135234d051603a84ad0fee11e2078c6251c164d32065c12524390086028938e801f003c75b847f1d69003e24c848d200500060008d8b0e2207cc0788145184a032c373800100120f1c1e783d506fe07dc6af800f00de4bbc1a68cfd1ab6358c7328d86801f008427d800f0942393a007c3d5079e0dfc0078c6c83ef362c00085e9028a0f3c1e387390edd07ce0a28c2501961b9c0008d8b07b20f3c1ea87110e3a0dfc1758d5f1ac600241ea83c7069e07cc5ac82d519a507ce00483611b663a04679833505aa2d5a078c145184a032c37380011b16357c6b18a290e22361a065c0011b16051461280cb0cea0f1c1e78739085a03c49cc876100120f541e381450002362c38e834f0b0230942f485b50b5600845178b8110f22da2078c3cf028a0f1c21680011b1601cc2de87390ec217a42da80af0092010c27640cb87aa0f3c33895911971000600082d703ee07cc0788c250cea05146c580cb0e66569c1e383cf0e720ccc2a384ff273201cc12643338a0a13f403c922d021212f49cc40cb800a08f433a80090e7a1cec1e383cf0e720f54321854f1d1e48ac30f834d0c961b7429980cb00fa13f49cc824d80922daa065c0090b7a17040658297267611d469740cb9bce34dc9c18d08800305140fb80f1047a0004747864300120f541e3834f03e62da411e8e8f0c86302a000c00505ae07dc0f980f1047a309433a814500121cf439d85bd0b82000499d86510196093419783330cde187c40a8621169a4964029881b24024c0c1a584691a5e319402c8067248a0dec0a581e919ae042c0bc43338b8200242de933b0196364c39d87330c86153c36e8d010a6607849ad8592849b03c416b80010b8200242de933b0196051461281f703e619d41e383d5049a1b7c2bb8c072b161cca126c00501e20b5c00085c1001216f499d80cb184a07cc11e873d0e7636cc337861f0c42118a065c0090aba157c2b08db3222a34ba000c14503ee07cc00483c707aa00042a7834d16d200146128629028a03c40f9873b0e7a08f40fb80010c86187c2a7866f05ae032caa58de706663442065c6531bf900060028c25028a03c40fb823d0cea1cf439d80010c7e187c337873280030514612862901e20b5c0f98675019637d47188e790ca2496419a881d103646dc9008733049a4c0c0008d4d08d2157488a40cb80120f541e38145069e309431480f105ae07dc0f984970c2e2d34328925900a6207440d8821236e48043c0824b2606358c002823d066a35446618d53191601f40a581e90056032c055449780120f541e38145069e07cc5b442d783ee07cc612814500120f1c1ea8d9f1bde18a414b84971c56496440e91b723de34642a782d6892f30940048d9f028a37bc14b81f703e603c411e83c707aa3a3c32182d7869e31e45b441f783e630940a281f71c1a0b5c3598e5f09ea1af472242d78012367c6f782970c52226471541f783e630940a28d8b092e2e2c31481f71bc6381414b865124b2207440d8821236e48043c091ef260635446868d3b0ab631c20fbcd630c520a5ca0781f712a220fc71c860105ad25463148c751133496440e8601a32233aa0fbc1f71ad50b5e40e94fd0e0e38f20fbc2972736503c314873b0ca2350492c832f103a206c8c8920105ae4c0c29986011a461b7431e81f68c0334ac2a4c14b03d201144114497892e2e2a24ec12701e9125e0788c25028a1cf439c8497093a1acc4a88df8893b0f641e791a90d7a37aa24bc0f1196a07cc61287390b820a5c9708b87299e177457641f78d72347a0f9cc251902051461280f1092e) (q (ReplayFast.packedGroup 6 0x221c48883dd0412233c0e1886487bf110c11f824108560f741ef8432885710ac1fa8017004e512c0c188a71ec9110e22180b30ebe1d6c48d85d5123d118e11e823b08c5110e347821287bf1ca42214213812e084c8b542f1820a0baa12fd04f050e41d2109c21304be1864305823d04f61a547f6425f8476186430586951fad084e47283f507be228c49686190c1608ec1098695119108a611f824107e62714aba83dc8313222c0b0887e81d70a343af80eb291a0a3407582f10bca2174305861d047608a436e81891116221c44a825f110908a63af85ab2891062601380170306182c30e86dd031208a444842f18a46492a114c60b002e007423d808d015e117c47b41898c16187436e88fb11da200c46240eb8bca0a3442e860b002e0074013861d03120fd40c182290b5616cc36e80ab1122117c47b80eb011221aa075c017004603ac01381831116215443f82f12a522252114c28d0ebe31ca0c4c5e5051a1d7c42e823d002e08fc00e8027048208ec011943903121d140c180eb0bde16ec2de85bf07ba105c20a81c316ee1a642bd82290e2e47fc3a7885e845349741144699851a08fc2f785bf048216f41ee8417082a2ddc2f2801700461d14075885d003a1a643a7c0a91d0d17be0c485ef05191d16146875f118d062642e8017004e16ac3a2818928bd1796146875f118e0a343af83f3047e08ec2f287450be6271427082c48e8b009c42e801703060a343af94390c16007430e823b0b56167c2d986dd1122072422f80ab175a23dc49a86999112216a2f2c28d07e60b4e11f823b01c20b12146c85d0d320a344369477111e24cc3058017004e187436e81890bca2532146c85d002e009c14682d30312252c42e828d0d321d12169c28d0d32217416987458e8a2152169c28d0b9651d2146c69910ba182c00b80270c3a060c4a986dd0e9e21ac14688af126e056c169942d060e2482146c28d02ba20260ac88bc851b00740138f610d9e20243ac94b5051a070c4a0896111b121ae435885710e2056446249538d3221742e385ab28fe51dc435885510ae2e0443d490f847a00740138241038a51340e447458b96005c013885d10e616ac0c4914307f6167c2c08745121e21e448a47458d1e252c43588710e8a21d249ac08924ca222a47bc23b1d6a3a4c9318ebf0a7624da448c017004e0624305861d0dba224449a89530bcb0574462400f801e179234cc8c10236217411e8017003a009c11d88730b5616cc3938189015609fc47988ed11ee22141cc80890d31231e2e59433040e217400b80270c3a50ac0c4853122860f1c2e248c18a2649f23a7c85d0e9e2252146c01d004e26ea13fc28d1d5e3fac13f8fd4916f0e2c44f48b3872223b2114c2291119227e98a950e9113176c43a4809917a2e044b347938eb225922f1c31f28f50b7611e8241083a06fc37c8386804b0094a3742d385ba1d642f1953905a623522f1c89f0bba231a16ec74f0c16187429986dd004e005c0c182dd0bc622ba16ec23d003a009c3c9893311aa500c20287a30f5a0b7449881c3032617747a38227127e0b540e589208f271b3c305861d0a661b747c6474f911654e443f474d82b6057445746e18dc21d347c284951efd1d3624184891f011b8674d8e9908fa3a7234cd2630e4a3aca1eac1b310110b76a5a82d38bba24fa114c8b3047e08ec6348c6105a622bc1ea8933080208a48b58d9305864f4c34580c1057a0b34487422985ba0b4c63488af111631840138017030608f421089211ea63f840ad89370d3208a416a8f328d3349747c78599032e24e216ecc6905a6222c6308027003a0b721eacc6905a6222c6308027116608fc00e82411ac60f7420b82dd838623540c98f8e85a71d3c1698c61004e005c6348183116608fc12082dd07ba0f540ac8f5287ab1d34463831f07aa0cf445e43d58bb22304292859925ea166429283ff003a009c363870707aa15ec45b841703850f561f48741004b21343bb802485bb182c30e85c10e7234245a6800102b20f54383871d118e37bca0885d903be230463684ad0aed0b4e63088b3047a08ec169916b1b2636e413d888485a70b74447840110fe0f9c18f8c61004e005c63481830e9e1d3444d8c710842222434c818f2a1a1f743c982d30fad1a664448699047a08ec7b5904b02c20ce444a90910e0e1c7484992930dc2225a638c5dd11051d3611e801d004e10943a681c31f1e3f841b28ffe8e9f3184800469984c6221216ec87f18c2009c00b8c69030600746388417082a10640e1888911361a641f3831f047a08ec7be909520d63ecc19c836505ba4cba34cc4191136105444486190c261d3c34c8ffc98e3009c00b8c69030622cc305861d22d617045a683d5000216b42274c6198c20e341c7888498c331a4445839511d922ce1038c6918c2009c00e82090386005c103818318e231d444688b312620e6c0ac8d0698eb082463a888b11aa0e540c98d3498eb08f411d838d1b6e09ec6c84c71804e005c1038183110a228c47688f102b20e3c6834c61879a08246304c69802e009c120823b069e0d3436d818498c308f400e802704823182632c0eb1e1d229e487888702b2229a630c37d2a9a0dfa464c2bb056e3f5a12fc24504bd0bc643f80c3110d034620d82a905e2081c1fd83dd064e0ca446480d101c600aa62ec07700fe) (ReplayFast.packedGroup 6 0x22ac169830910ad007600b8341004e0074183824110cd007611d823f00520b4c1fb8023060e0b4c1fb823b047e00a400e833d125e0d5400f8922804f005c492830311e5005e1a0823d047e08ec00b80270186038416283bf28e1030e436831b11e5009e1688341047a08fc11d88b904520fcc36085b900020b1423d84e709f6065c11e823b004e1fa46c787671b79009e6cd87671c09005e1a0823f0476030c17880170712083c1a7842700460e5c1cc8884802f0d0c00b83bf07fe271434582c2802f0d0c1078189084e08fc11d80170d16537442587751256030416283f70046346c19d4017847e08f4176820f084e007400b802704760b248a280c10306008c49587ab109a4cbc36394a724c90d0e11f823b05e30d1419e4189847e08ec014833d04760f8c0c4831906860bc44654189847608fc0148319110a0e4c1cc88f1031223b2061c0c306810dce21183dc818708ec11f837300520c6406182f11196175c481437386320c7442f435587c622da1a2c3fb25d50d0ea7193150fbd00a61fd8028868303ac489831911c90b7620c9240856b00e41b991f8851b4c0427f4229882a08a2120c31d06122492108c59d0a2d079e2d09441035a52f427b857c83cb0eb490f4023804624ca0cbc41528a24ccc1148729068906261fb83a718d1007e19e8023047a005c013823b0312007c0e781590f96060c7a78f51080a09ec465401f8312007c11e819703ca08441ea81e684230eb444185dd1135079620481b30bae220a0cbc189047a09040cb86f5083e4d1c1d6837e832f56140c4c023067a065c16e818903ca079e2ea889a83cb2e042e9896a8313065c16e841d00460cf4213823d04821bd4291837f070e0ff41c4818f03121f7c3d28d1b0ba6225a0c4c3e3047610a41dc93150f3e06240ac85d32a92079414888fe83130c644424023803e007419e893b0046174c1088938804724c445983e32a1a1f7c2e68b890ba624e200fc60b0c3a1b7419e801f0046079c0c4888b2282174c3d289390fbe23f449882118bae0b7446a41e78bae23542ea85d3127e255449c408da7ba374a011c027002e062ca9c80230119065e11e8241075a318a046c8950f96101420088d91282174c16e895e804754e401188fb072e02341cb823b04f63f2a046c23d0476412ca839090804754e41f1823b07120eb44a084012a1a0c7c16193d30fba1f5c15a889f1229007e305861d0dba009c00b818b003a0cf411e823b1276258c36781611ed23dbc7c68903072e0a047bc87291f150076011859f011a030c011833d084e079c36f828d074e00744468401084e0a341d3838907c6005c01382110b7a0614363801e803b079c36f80c300460cf4213828d074e0e2400b80270422061400f86c706861c7c7358197003a1d3a0f3c1e70186008c1a0833c803b007401387930ea2070c2f54341884e0a341d3838907c6005c0138211030a007c36383430e3e16f47418e8507fe45aa00fc427051a090411d8355077e0f7c213801f05190846213828d07c600742e385250db650dc5c4857b02aa05e43ef82110f2654344a141e78186008c19e8427051a1bcc386801f8712079c00f8319120d007e1c48407032e007c2d483f706821f7c2ca884522e624520f3c89b032e0fdc0f340c3884e0a341d9808d867a109c1468427011a0efc1fb80c287bf1d64179434f87ee023219dc31d10a9008e0118427051a56ec3ac85b5069e0cec1ef434f802e009c11d85b50b5606141a743df98d2005c0138241047616ac3928d02869f1c64385835284271d642da8c7283cf221c1858884818708f411f821328e2118a011c0230712109c146833d03ce0c4c061808c83cf0cf401183890bba109c146808d07ee118c109942d0bb22372046c24104760d3c47a834c80470cf4046802281870fdc48f408d884e0a341d9823b011a079c401408d884e0a341d99153084e0a3411d81e7128610044344023884e0a3419e8613002e1874011808d0e0a0e9c63483f70e02247c1ef80c30d3221ea380c427051a0cf411d81e687bf1a6463241e7880e0f8c3a2408d884e0a343a0833d0e9a0fdc213828d032e226c046896a832f101c380408d9286241c0cb874f268a079c043808d0b0a21ec4ad83df12cd1d3e120823b0e9d200e4b585db11c51d3e0aa815b06aa1b6c4b3474d8e9a176448f830b120d1c061f18241047616f438082108e9b109c146891706221a6443a47458b7a510c1084741847a0e9c48783828d33005c013823b0a42172441f85ed0e5616ac38e951e8c330e2c2f7c3e51b8e1d0219ec31911450aee15d82b91e19009601283b90679179618f833c8b7f0adc6a445bda2ae10a2291c2090a4516a61f1940b28050bc611e823f08420bc2291c739084a45aa0c4c52303122252291c74d101224da231c463063a0c4c431446390da0c5448942138426242c189892484270bf4183891281d703ac1d880b304260efc075824104760ec41a78415047a1c6c450846305fa23a2221c1931f3d03ae1098415082e03ac46782fd11a503ae2eb80eb0426106420b896d0bba2382109c213078e10cc29182130c32182c39486950885148e10983c708590d1611e823b068a30846d14443847a08ec6bd91ff1ab60ae4472442b876210b21efc5230b51084e109868f088608fc00e802704820f7c1d7942307e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45b437593da80cb00f47ee80651d8236141ef8fef050a3d8c0ef803100be123495540659b0a0f7c7f780551b0e1ffc26180af067e07cc80c9027090a0ecc6c38d850ffe406426186391ffe0a0c9b693ef208100f67b1800d1fde0ee481384db09ee12ec78d901900ca40c401e8ec1009207ca01ec2b7007a0a4409481df00c2363404790450ef646dc68987231ffd019601e806487733d8c0068fef007a0ee4818806590323b0414888191d8219943f787210e5a0d648228fff00ca201a1dcc00d1fde0ee4226849d26f63b0224ec291025e127c4dc444d9ec600f423d84c309563b0480c8291025e375c2a390408773042499543498c263ffa09bd353203101960f181dd20624abc7b1400d9b0a361c0069019026e3b04032900d0ffe0d2481c43758d7a409a16ac2b92079090627a82358d664102032c065046a409a032c0651e72003480c86b509f6410211ac0651e72003427b901880cb04dc76082411e36010c03282d50082003480c807504f60dd481386bd20720ee422682350f621e3424e80b50d7640f482480170c6a1c6c4a886c50055113615982b9154a40f21dcc0ed0a050dd61208f1b00ca003480c827b09ea410494c87bf236e18b4270903c848318cc13d8199856e047c05b82b4826f003480c8033026e40341a490390cc6090424c84952062409c8d984f71f3a3ce41ba812303323c6a120c137201a18cc019805f001a406413d82411e360dd479c84f7204e04bc5a7437582460dd21a4c00d203209a635986bd059e410209bc05f001a406413d8137207209a494c8ccd208213ec79c426980661efc8db83490c5a3c6c273903c826f00cc02f827b026e0ee479c82d514521dec3bc91b70fc618b4134903d0bea139c9dc8f1a8773003480c84f709f6409c1dc9040826f003480c84ab0c72198c02f827b026e3ce427b84fb204e4104097849f253240c43e184a92b221e047b18d271f3904de2269031093e04dc813444d801a40642558663006656447ce8d790e5a3ffa1bac00d203209ec31983750c5a113481e46138e5a40c2226c4e1169e409a1bac05f0f621ee43f18781253228a48208495059f13d4813419980820b5413d941d016e06643d84137801a406427b8f3904f6136c78d8137049713d482041378cae4d0a006c621059e11ec0068ec100661224241848d204e403481884db0c724abc78d8f6302521cb47608fff03ba4fbc6299040801b0b3c310865d00da09ec006900d008211f423f9027206204dc9378fff04961efc8db82bba7920a9e390904484974a64153904109f23ce2006c2cf08f6188432e827b009218e422f85330496046c09b9027090a40c494592af208a3d8c01e83750f621ed43f18789054e3ce4098806f1e360adc064800d251a4dda125c6210c720b3c23d804908be14cc13d824b204e121481891f724de4a2c9578f9d1ffe41147b1803d028e074c9bb424b8cba01b413d824309b2136c81e8f1b0576092c01c87c10f623ce43f19299068f13e482042cf8c421974036827b04860d1c760861d204e04dc26482cf201a136426d903d05923c6c15d824b138e1ec43f1830904d10b3e31083471d82187481384c9026e118413d844d0c260b3c7ff434780661a5c81383471e3604a46f24697806604bc6f2434789b60d1c8064621a072188481c865d04f611ec247848709023b04813900d026e1a5c02480ad069201bc3d88f390fc60a9a34bd0391e36188424084db20191886314827b0ec9187630e86bd2071187613d92d11e7201bc30e8f1b26a604c43f38ceb26ea403230ec27b26da41046ac900d09864e5401c862d278640f209bc65d04f604dc09a8f1b1e720adc01c87c08c27184c7b180f32736411439090308c27197403685490f7e1fd498689b50449113680c827b089a49bc818860b8afa1cbc5c1444d9f3a09ec22643b9825e252491483b882c7058c00c8f1b16923d8a2f5c6ef06520e0229fc1610a7d1686293917e8b2b1cc462787368a47117c26b85410b890bae24c92fa8393005400881c8833f051c1b181d3033d09de023931a84df51bc54440d1a85a0342126cb930ba62e42068c41b29960aa4175826f0a2e0934070959907ba0fcc0688aeb28da17745bf40d18a4651b420d94cb05520bac137824d01c2034413b8a9d0baa2a6c202c521027d09de2ee84050836532c15482eb04de145c8d0827716de1f2c51b8d170bb62e42291c41b29960aa4175826f049a03448d0827714fa0aa4573841b29960bac137851728da2bd45c08a191a2e1764578424d8b721cf420d91a105520bac39d86930499145e20d83c1064e0ca406c8bf684ef0fdc13b40e59eee074477040218ba20392004c0090041118e1f888da87fb00fc40243fb892621ba1efc00927a90f6600493ba87ab00249c743b980be2d5a1a7c0450d2d0d16265932086730e9c49e4099890e0262127c339049d06261e58188868700249d043418eb252d219fc63b2a290cf63488db4867708243a4426184c22dd2178c41f0d410b4e004833e848300e46ca423f852a2632114c5b118cd083e1d98de8832f0eac8a4418987b21882061c5150dd613fc106820b08e6255c015845b23f9009e28a8502804714942cb8c0a803f10643ad82f2803b4adc65e88de802f0d0400b801d07e608fc11d82c501d208fc11d83f3058a03044e2868b105e) (ReplayFast.packedGroup 6 0xc8068495025e3232017c00d1d823ffc6c2847b005e406425a80812062002414d8fdd00064034a078039a08a00ce38d9048805f0034760806108f6000c8068d85006601e42a3800920823f7432a802f08d100ce7ff800d1d820a6c23d8033001a3b04030847b1ffe000c80684c5206211943fa87fd23221e0c6708d51208a4d247ee40339d820184001900d006a24a49738092801b08f40398045239a0b44006855b02960d3c23d84b90056046c07d9019016a3ce403392d708c9003603991cd0cca4c1c20d8d8506863f747ce93ab0702003423d84b9203201ac001900d08ca00be30087f4801b011411e80730cca4c1c193802b07a2473420d8d8506863f741a29031000640346c39063015e03ec28b800d20324cf494a821728d10036230847f0afa2e0c6038245176d000e6c2800300a600bc76080332032026481c8639255e130c818854f208a00347f78665068635f43f6807323aa4c1c7ee90271ffe02bc2ad88bb16b20cd4242872f180d00360198003013240e49579031005e3b04261855b0e5e15f47ce800d1fba4f3c7ff828304c100de92c9018806700bc7608d851b0e1ffc2568039207100be6c28d87006e40e40198fdd00f63e74017901900fe023a017c003006e40e40198fdd279e3ffc6c2805300f63e741ec8fef0512017c11b92af2062078c11d81551b0e10f424680f11e722d240028f1b016a00bca00876910821dec3bc876b0fc64acc1ae835b029249549ed84bb204e04ac06380c907d60a941de40f180663f7401b90391b0a000c029807b1f3a0f647f792af206212349e78fff0512078c0cd8123280e1f0a03dc003006e40e4957903100663f749e78fff03c602140c7820300f615f4397829b146501ee001803720724abc0198fdd279e02140c7820320623ffc0f1863900a636146c384ab011e1e642a7845f00363fbc822853305121f4c1978cb30f52060a019c00300a600dc81c8d87006640643cc826c80670a44001803720724abc818848d00c21184019807b1f3a1cbc0ec911680f700347f7823d000600dc81c92af20620184019808500a6052c958807d1ffe00ac6a880f1016a1dec3bc90450ed646dc3c6854f0976409c0cc8f39125201ec07a85f505fa47e20ccc23d16923c6c74693d081e318c40198d51066a0a549f540319fba202c0184037853e03c480c8651007211ec01b8f1b005e04a490e417b96923c6a078c2470073000c029854f208a18940cc823500723b040bd8fdd00664f248db881d01e2519481e86ad20820a0492c86b704910a0624784a104930b3c80c40f182f63f7411a80030a9e41140cc80391d8200cc9e491b7103a1edc41583350a66152c07884a3206105ee001854f046a0e2433a93db0a961cca01cc2810006014c03980391fba191c9ed825d02f602ba01cc2a120620a0411a81990006153c82286251b0a361c1a3854d007246dc40e882717fa406201cc0030a9e411419a93c9049200e478d84e705a90d1e001805328ca00c2150c2812642000a140cfef00060a042a593db053300347ee4281846a0e2433a80030a9e1cca11ac0031ffe0a0411a8fdc85033ffc0068fef05023b0415082990e56412214cc1990006014c81882991f3a463c8e8807d06e2180c8e2845f0a8a41f2150c1cf107a0eb497090188533128c0ec8a2e8503000c3f6826d801a3fba0ccc00303323ffc11a8fdd05320a0476087ed1fdd08d6323842e8333000c02982a1052e0a2c7608fdd1fde09dc32393db02f60972032c29d00c900f691a8fee8007000c79c803d019740e435e90270d660d1a062c4fb0469026601884d906e9000e001903d007a015635c90388007000c7ee803d20720a4c31484e703323c6a01bc4e700631ae481e4003807a40e47b18003006e00c478d8ec100aa3fbc66687c30fb2031480c809909b6409a02ac64700aa3614039880b120a40f433581268007191c02a80ed1b0a000c76080cb00e609b448290190cd641041ef847b19323c6c405844d8d5e40f21efcf050bf65212065c0031d8200f481c8fef199a1efc3e1876b0fb2031480c8099204e136426d903d1e36047c05b8b4a818b00f481c86471b0a361c0a286690469000e3238055007a40e47b18d851b0e048c14f80c503ba07440ef8fff1f3a40c40018fef199a1f0c3c087bd0ee6409c23d852280070dc48c7807d04e21fbc80c82d10c96123c00140c5818a032c80c8247894e0dd2065c0c508f60a7ca0987792402016c98440c5853e504c3bc920112d23fbc6c28d8727b6031480c86b9013240f426c9026818b1bac65a403d9ec636146c3803d1e72032c80c84ab0ffe3b040188123018a3fbc00682851fba015404793db00fe14cc7ce81d1028e349c3bd87952622545a062cd871b0a1ffc760812300b602043cc808f009e3f7478d8291056e02dc72e80b700621e3c3c8876b236e1df4062824702b21f92065c0cb204e12ec31c84d9207a4fbc093c6af2081032e01e8f3900ce18e47b1812701964fbc2308d8508f6130c25f8ec1206200c46f281df1fde02443bd8779236e480423384650bea1cbc03e92b107be3ffc7ee828f2769032e01e850726c901ee24480ca807b3d8c01e807700de01ec03c8f9d1d8240647f78031050a486c1dc403d807a0ee6311903080cb03bc7ff403d9b0e361401e8fdd011e019480c408f8956)) (q (ReplayFast.packedGroup 6 0x3ffc1c1835f05062dca019c00d1d8200bc80c9419047600640048fef000640342c080331ec64f3c9a48039208a15742be862f0a6a0894038814b069e1fd406c919100b500ce01980190006403401e8fff208a18bc8c1855d009900f60068ec1005e406400c80091fde000c80684350079016e5aa8f1a809b003476080091fde00bc80c80190006403401c8f63006600f63bf904480733ffc0048fef001a3b0401790190cba506419f83f70032000c8068d872692411429a84751f3a17fc66d932d1b7500be31d866325990066001900d08f6188c818847f2032198c00c91d91fb90066004826c801b023c0048fef00be000c80680350512006400687c30f021f646aa80952062075c7ce927900990066001900d006a00247f784830932125480c9031204e49e427b80191f3900360048fef0512017c001900d006a00343f387f10f06355404a903103ae3e7493c8136803335e479c400d80123fbc1448003201a00d40068f9d0bf21122006c003201a003480c80191fba49e48188ce1208a4d242238f62801b00647ee823b00123fbc144805f0006403401a880d19ce4acc7ce82d106b200bc3fe8783001a02540498f63039e046c028814b00720eec427403982463ce2017c0090079006600c802f0ef6464401c404da46a406201cc00319d64032017c0091fde000c8068019051200d46aa879720623e7493c901900123fbc9ca82ba803300247f7828900be000c80680350906126424a90192062409c93c84f71f3a1c841af904527921ec43f1826709ea22d2006c48311d5002601c8fdd005e01740068ec1000640340048f6302460a4479c84f72032120c030801901e602d47ff4039805e00347608d850252048c78d8f39009a01e41ea402f810a00347608003201a00247b1803f00723ce402d802f0fe21e0ca098091053612641a4402f80720174042800d1d8200247b1866500064034017903d2672031c23d84c51ffe081411f829b12e63f744058138805f003476080091ec6000c806862b27ee00bc818403980ba02140068ec1000640340048f63007e13dc80c848300c202443bd919119ba00e202ec085001a3b04001900d00123d8c01f8d85204e125404c805d1ffe08fc7ee829b01e201e42a3932b07aa410403d804d1bae050c80c8973096a0812078d027001a026402e8fff1d820a6c0048003201a12540428141137225cc05bc5b704090266813812f1d8101760068ec125623e7402e8003201a125404280091ec600fc048877b2322337405a4085801a3b040048f6303ba07447ff92b11f390036001900d00123d8c01f86651b0a0d0c7ee800d1e36021479c80991e723c6c81381210006403405b8633056e243409f82b50f120a3c3f58fff1a1649bc24890308133132499c903d0132406427a812681330af4001900d007e3484486847f0f1640c43dc8721049e4112042c6650a8e410435a902709924ce4226402f8e420ff4822400d800640346c283431fba18cc03991cd0cca4c1c20d835900123d8c021802f001a151c17081310bd24de483180a9203211ec26581a520623e740358084805f132499f400d9e72010c0398665260e0024813802f001a406499e84b9015e0eb496f400d9f3a018c001900d1b0a0d0c7ee86330cca4c1c1ac807300123d8c230847d010a40c426580ef001a02ba042c72f10a100366c283431fba00247b18fff03fe0034153402f8086000c8068d8506863f74332930700e600247b192b11ffe505480c847d010a07c401740858086000c80680af099600be818828f27350036001900d08fa0a3c07940098cca08f4006855d00123b041a28073260e011499e9031239a106c39781e9069e336c199914c801302648138003201a36140428035092a00bc7ce805d01e23f749e7800926923ffc03c904503ae24a4317809126e21dea078c02f1f3a026481380f1011f023c7ff40f18006403424a803501ea00e2017c099204e199411e8003201a36140a592b100fa391c7ff800905a20a6c7ee802f203249e481881e301e23ce45a484af1e3503c6001900d092a00d402d812516d2025478d877900961e34976802a805f361403e80091fba4ac47ff829b0296000c8068099204e125401a8085047a11840308b6902c63c6c79c8929009600bc04984cf0ef607b44114099801a000c80680f11d82026426284b120624064397806125623ffc14d82eb007103d63cb82950f6502661dc80f11d82000c806800d0aba32d480c84830cca4ce481e823d1b0a1cbc958807d1c8e3ffc00480990536078c7ee8f39174205ea078c00d0aba0d14264933d2062156c39740c78006403439687232062338482240b58e464112006c00d011f1ca4824402fa04e04940768003201a12540428141137100360478f39005e00347608fff0cca02648e98e4704e640647ce81d70536000c80684831706079451740998cca4ce481e8fff000640346c28d870536026480c8081196a4b84004841b1fba02d424c903124f232e439085670a864eac1e083d1064e411410c83351e360b3457440b5a67240f402d80031526403204cc665267240f4001900d090600d4514877b0ef246dc900826525923f749ff9040811f00bc0068ec11ffe1994001900d1b0a01e42a3932b0012410414d8fdd00f6409c27b9339203240f424180610caa0994901846880f7) (ReplayFast.packedGroup 6 0x3ba474b86b50d5e337476f8ee509b2420a016c55f033200b488190670d6a43ac358933f1e7e3264793402da54e1fd48c8802d015e073c3b685330a7214d422f8f72805b00b494b8060833301bc03882ef0afa2f92030c04700924172028c28303a100ee29c83370b21002e0e8800b050600ec0f4800b0e361ca439381d10cca197c028806d050a09ec7708ee71dd221dc95386b50d5e1afc0fb87f51dbe3b94197882909b21b4484140518076002c0f487290e4e074433d86610cca197c331855b070615f40d7819904c655b47d7855f0d6a07cc7d5403b801607a4394872703a219ec33086650cbe198c14190f7220a0c0c14286b51dd643b42ad81f30ac23ec2005c1e90e521c9c0e8867b0cc2199432f8663001642ec86290930d6a0c0c14d90af1db207cc2ad85611f51002e0f4871b0e521c9c0e8867b0cc2199432f86630c06192c10b800b0ab60e0c0d7836306063e9c7d286b50abe07cc7d1400b80c20a6c7688ed70abe0a3c35a86af1d8a3b3c769805109b2202c10c90831d1218bc01d8f31072a002a10bd0892122423c181855f0d6a1abc843908d03e63b2c96187f509b24644670908283e7156c022857d03e60bbc5f24061a11e431485b90c3042e3b5403081e30eda14cc29a93db21350866299853508be3b3210bd08f1daa0a5482a41f780a2545a0f6c38d28f907a633286631fca07a439481d10cc63fd41448eb683d31c6c394872703a21984332865f0cc607b484290a721424294854828f0d7e1ad4357904d213e428c19f84d910160cbc84b81e91e4507b6141827b21ba436486f90e120be1ad435786bf067e435c86d832f09b2202c8668f2503d318bc29a86d10ee22d520e8c67b0cc2197c0e88b8503d22e1c6e985d715d907a633d881303a3197c33181d0835f19ec5b981af063230520e8c51309f906be33d8b730cbe19940d788b906062f420d7c67b16e60c3c5d3419986ca306c2b1856521b1063e0c78199141e0584535419982b20574567418f957a29540ad8c0482f716ec278401982624e7a00bc0170031030e00b80c282db005c5a4409f802e027a0b5c017035d05a600b895082c7005c5b5414b802e1bea0a4c017113104de00b8908825f005c4ab4005802e0012093c0170fed049600b876e8243005c3aa4115802e1b4a087c0170df9042e00b86e681eb005c36140f3802e0bc2078c017081d03be00b869e81d7005c33740d9802e194a068c01702d5032e00b8642818f005c31f40c5802e0cea05ac0170229026600b83ba812b005c0854093802e187a048c0170c2d023e00b84bc810b005c8e0407b802e0d2a032c01702d1018e00b816c80bf005c06c405d802e07da015c0170055015610d83bf045d005e02a830f002d016e3798dd280ab015447980eb0566005a02ac313002d01361fc89888083037c2e88107044100fe28a80df258d00f61fb935c8073489c2e240378a4a166494992f30af100d6292859908e241f2019c8bf0e523b0c1428ff0806316742f6400d8cee022c252400986f20ddc1ee4003801240e4001900d001a124c813848104824062006c003201a00c476080350072002481c803310362084900878114523ce400684f909ee410480c864d1a59003601c80311d82000c8068035006620843c08a291e7200340049039018a1342019c039001200cc81c4031801a002481c80310ca240642598374806300e4001900d001240e431380310d661af4820902709ea00dc001900d001240e4313881d2322112c299881b240200e400684c7096640c480c826b19fe4c0c8228f631f3a07a42a4814b0f763f72018c003201a002481c803b1e3601040184039807a00e4760403d80120a7c81c4039801240e401e8039207a01347f78073007e410400490391b0a361c4058641008e55a478d825d120a0b0415f829d0ce23ffc80c82d306da32646f082e51e7101360048287207100fe00490391b0a361c14f828705260a747608fef1fba3ffc02382c104e900e60048054801b002481c800d1d820a7c0049039007200ce01983748073000c806800d1d8200d4004839f207100ce001900d001240e431392590cf2406400490390c9a092a006c03f001a3fbc03992ef1ec600e40199019001240e4001900d1e0220748c88cdd208a1c74824403fa06200e40049039006640643288003201a182c2ad93191ec500e60049039007200f61498fdc807300cc0068fef00e6002481c8003008e0a740328fff206210d48ef87ed0e5e155c336857d187500ce0068fef00e6002481c803300720a4c03280471fb900e60068fef196a00cc2b7807325c2474c01c8fdd008e3c1413b80ef0212034445d8256807300cc0068fef00e64bbc7b191d325c232d42b780391e36010c0778fff27564f1a01cc0031ab24032019d031006600347f78cb50aba01cc11e8003201a002481c86271b0a361c97091d306b2106c05780ad03664a5445d81091f3a15ec79c80630a5a21440158f63042e043a019c0092072000c8068043008a011c78d8f631fba14dc2df4019808a156c015814d0af500360049039050e003480c801925a23ce200cc009019500360048269207100260048fef053200cc818872d001a3b04019903127663e7401c8f63028e000c806803f00323ffc0e9874b054d00e60068ec1006640c49d98f9d099600640048fef279e))) (q (q (ReplayFast.packedGroup 6 0x1c743958350885f3bf41fd8a972219103e0de83bd00f50f861f08a5f07162962203d46f14e90ff63d0809887f319ec33e805c87eb11c437b857c87d7163c2c68c3e87c30e4c1cc8bfa87bf05740d743d98c061b721eac525022a0ad422c95ac877b0b5c05f43bb8e621cd431b867e877317047e18000876f14acaa1857a870b0f841c2437983620de21cfc3b7200108a629285cd04510e36239857c86f3069c0154377834e05940ff43758b4a00ac04f94a486db0e3c2f2423fa9760f24a5e81ad021a042c11f949c86bf29e42c68c4886bb006c23c434182a250d2182c2cd060a0c6c18a8b50860b0c141f9834104420b34184831b16bd0c16166831d060a0b321adc607266d06ae398859503561cda1a7c68b24ad0d26201834885a32c6c3678b3a84db1ce48bf85290b421094136422d87e608861da923880a308742e88051045a0b44110434ba71613ca071c17101c63bd20a6c14d238d0d1e0a9802a851b0a3464f42cf859e117a1a0c34701a3034403482f114c903461a580d0867715048bf42fb94e251948d542498d9e1cfa068c06901a22cbc19d8b2f0eb20d0460b81c70885034603482cd05f62b2406882090b92144c12481171936327c016846f1b522ebc1a780c101ce0354417802b0d16054427584e508a21cec075434f8a2646ac2568f1485f70bec1a5c2f100d10bee03482fb01a22cbc16a833b8bba30da182c31b16f50bee0a48069859a0cec03482fb060a53bc134430585f601a461a82cd060a2fba1a4c40117a50bee1a3806906760beca7794c08687000492a42fb80d203461a78bdc812b0254a7440cb88061f2a034c0cb00d22fbc1668301171d01a603480cb84620cea034c33b01a20b3417580690612292a034c2cd0eb6479471b86f1287a1f8420b82fb0686032c34e806906960d3c5e58bd32a720c7c1c7869306922fa21a7c30905990d261a49548869736a41848b9a8693045422c82430c910d0e1848ab485f71d6c23140d18676034413ac5d514f1034616680d104ea1ea428785d515be304448e834a84eb0b3420b834905f60fd413a42fb8baa36a456f40d18a1e105c17d93a301a10bee1d883f106860bec1a5880f0f4a2114655892b22f253721a5c5e10baa16342c78c49057a310a1a4c5d517850d0e2ea8ade86770b3419d8343186a0c5c5c7434386760d0cac285d7165e288c35492fd0396372c59287130e1e0e4c7fe86b31ff50d1e18e82cc86870b342eb8b2f060a2c3a19dc33b06863134166875b07510d0e2ee8b408677175c166833b2b0a0d1c1a18a8a868f36a458083458eb6514219dc2cd0bae0cea1a1c3f528750cee1848b0e866710643ad948a85f70bec5cd830d16bd0bee17d830116a10bae3ad935e85a71d6ca2542cf802a14c2166c2cd13520b4c50082cf132a17544ff82eb13da101c2e488690a260ccc4c085b50bd90cce17589ed073a26f2175c2eb05e31d7c46042eb93fe175450082cd13520b4ea7782d285c3270c42542d181a603d2167c7a9059d0b362eb89ff059a0b444f6830705c10b960768dcb0d525022168c2d10eb60b32168c2cd05a2072c4ea42e193aa0b563ac81ca85a72754168c30313790b3e4e4830f13790b362ee8a0085830ec4a7b42bf9ba613ec49342bd8a2208da15dc63902c50ade36d94aa856b1bdc376805c854f041c01342a587e6452a150c52b1c7d0a662cd824e84db116422d816304da031ca768dd2849f173412740218ba2147c1038c590042171407e81030a5a00aa148c5111b610236379808d124d05b62928c59089e05b48f1428784be15da140c6f303a109de1fa841704eb1fec028914c84df1b3c30c40bb817607f4942804300550146086805084971bac061820d04163594081824a833303fc20e85cf045606d409b819904d503fe07f94b684db45fc294809884d7018c96a42698ec20ea2133c0752b024832132c075260109862cf887284bf475c27d9560849f46fc292820d0416093c0d88473289d093e032802b08b6154a125c45b005509262e482091936045c64f802d0d4e3c242b8824780021712120c759118108fe0b2810a847b0e4c2d4423b86424b6211bcdb10d16211c8f1423580ea00aa112c6f324d50866053813a842f205c12f41f398962b84a9c8c1283d309bc54141d18b9e081c2cc852524d600048df41af8b1a51e20ccc13726b202fa030c5d50bae2cfa028c5d1013201441e783c7045e00148a14051840e27d42e2403b994a163446b402d8a2613fa005c00b03d21c6c394872703a219ec33086650cbe198c0168319061e0c0c01d908921223dac84785390d6a1abc843908d00a213642ab405198522f8c45c8bb480770c0c18c8051051e0a6c0cc80611dae00ec74a4199a16e42e47b686b50d5e39c485690b509b24262030c55f033201847b3803b20ad018619f9419008e0fdc0578351079245dc8b78bd880a342ec86290931ee2432435a86af06060a6c1478539215e40f476c805120b100b6005871b0e521c9c0e8867b0cc2199432f802d06060a14141827b1dd63dec87b9105221241a429c86b50d5e43b481e80518d621364177855717c500b60f4806d00161c6c394872703a219ec33086650cbe198c3018051050a09ec0168f771dc243cc83090f50d6a1abc19f86bf21ca43c4197883509b24342016c303254e1fd48c8802d1dce) (ReplayFast.packedGroup 6 0x35478e811d0a2204b4814411d801e02ac052837901aa3c740d381b100da04a48d38ec2814b003c055811d0256144422980a5099d04ae3d4800f0156039c78e811d2036362c6c4903302561bcc2b985c503d6403c23f85d5166904ae00780ab01ce3c7408e940502523b0c0f781f907b206aa08ec1b1034e15d42368471023a01b427b8122823b039c78e81f91d8604740958f3b09ee40a20fcc1ef077507ae26b80491be240a2055c00f0bbe02ac0d041e984161e820d0c17b0afa0fd40bd857b0a56110c2e184471a5211b42398001034201b405a84f707fa491c27841a182f60fd4073805302a7111c2bd84f30a56110a029c04900a607f2055c5df001e06b4055846d18b21444a02815306f203543b08225033f16ec0e140ab8bbe1ea400781ad0362069c0cf80ab2626054c05a92470316469c0d041c389fa325c0b141a1840a1c4c2bb95410b761d8427c834b0eae0efc162415382a60462055c50509fe02ac3b0419f8002177c00781ad036215c40cf80ad008e054c073811923d2001c16484dd0b89067e0d681b1034e067c1bc806d01aa13dcaa0419f82a6039c08c8e8680d711b480d9033280a11ec2ae87470de61d44001869d07f201ac39a81eb1ec905ee379876082a752a43b041478bae2ce202cc38b0bc5003e3d485df030e003c0cf80590bbe003c3b085110247143c814406b8cb248143fa87f923221e1c37185f70d7e33fc823929d201d016600787a9030e177c0cf817b06b2003c3d481870bbe157402c86f900061d847b2818f0a1640a40918f9f028e054c80d806b0c361fe43cd878703421774372417b801e1ea40c385df02f6067e04187611ec905ee000800f0f52061c2ef855d00b21d8428790291eca36240c781231f3e054c80d817b20921c542b4903b0b8a120426b900e82f701ac30d87f90f36067c1cf41539b1200049ec84f709be3cec78e811d257d048e6c480010ade4a7c80d84d7201e120c95f4059801e177c3b09033063a565a007c7a9001e0164236847b0e06000c95e869d298654ac1ac8747030e15742d18d99280a1b941fc816310721f640a98c5902324d8c09181f882a73d749038f5682470dc49bf843d04fe113c3f988d102c2281a03cd24729d501663d4800f298601642eb8987133e54e44d34059801e47843d481530e561c743938703000615743a383590dca20e43ec883b0f3a4af4351841f298654ac0e185eb07060e0419384430336016427d84f900f215fc923817a80b3061c2ae806d00b211cc03981231eae186c7a24123831e24040cf8f2f02463a8a0e1d1e10e561c743938703000615743a383590dca20c48db92bd0d46530c2b7856b038206e40e18443033647dc015806d01aa13e42eb84ef27b61f54933850b120240941b78eb883870ca4aa1419b8d46058c221845d04aa19220a9c18702a625f40418f5a82a71c0c95e86a302a615ec2be84470a5614b423984f509f6058c221806d08ba13aa0a9d2bd0e06530ca9581c1037202ac0a984fb248e50142bb81630b76325a0a9c06d01ce02c478a40ab89ea13e4233806d877a0354015400f801e11b437985a329523664935940502a231644278dd3013213e434e816308ae0fe4266400f8e8e1ea40c3855d0de652a4001800f12fa020c7ad8f650e4e1c743958f5d1ec23d4c32786bf0dc620ec41c87c50fb201b47a2861b259e3d5c8cd8f5080db3d6c2ae856f0bae3d5c137846b106e01b47a8408392de264c4bf815913b9003e37987a9030e143c12f800f0b02178440787a5108a02ac0a9857f0b76066c04184f90eae0efc1e585d703d20fbc3a1892b0d160304a9e4083830e054c379857f0a5a14aca5485050d46110c0e180d501ce00ac05882730105070e2dd92b50591066e27f92bb0335054ea5486f30e72466c23884730ace066c27b84f5147e1d5c19e87270e3a0f241e68153076e4f64477844300ba137c32482550779066e8148f591fce3e54393871d0e56407c8128cf71fed02ae00787a9030e143c12f94a90e72213c93b856f0ad647dc27f80ab0b8a362467d8d6918be1c9c0c7848f1ae902ae93b91f7109e137c743400f8f52061c287825f0de6000ca5487470aba003c2bd857d0a56466c2388443015611847cb901d1fd240b427b84f506ca196c79b902f0dca1a0416f869b106502ae8cd8187031e3d647a28f5109ee13d41b28f2d1ebe0b7c5e8400f8a1e52a43798739030e213c93b819b1e6e40747ad818f015615dc0a881c300e23aec007811d09b63c5a055cd7100fe46f405584df1d15066e93b94a9109e143c37980030e72061c230818f1eb23cb419b85771eae054403392a703861ff403e80710f8a3d440cd8e92866f33ec03f91bd0156137c749811d1e15097e37980032952475c4b28837021a374c12f92a500f6119c38e872b09f23f9c7ac90251fee0cdc1b08bc7060e2fd2233c0e70d461bcca02857702c6110c22e925688c3162c2c785d71441114615682ca86e71ce41548372857711b49cb92a305761352226c44d1b3909be13789a2889f175c577444d840e174407486a4870f151c1c3444b934a162c4d3423b874e08ea137c9a7134209bc4cf4449930a16344fe44478b7615ea0d7c98513fa27840ae898513fa06bc4f0438786420e1a221c6930d2201721dec3bd00550d2ea29834a887b545c9c584d2886b)) (q (ReplayFast.packedGroup 6 0x2320fcc009003e07e4658831b2b0d0896030858b028f17540a341f98002002400f83f301623cd40fc81eb0a0a52c4331867f267218ec16482c701ce137c0f482d683f30024058801f07e607e48a58cc9258a07f6845958683f3007c1d58cc9259622fcac341eb8c0a4fba0dec1ab22561acc89841ab8d5e1ae489641a1811a0c040cfc5d5149d066e524858b148d0616a6686aa80e711dc03880730afa1c9c339418185063b6a0beced105063b820bdd24700ee0e320b7c5d71431054e1658641058904a695086ab0886114203dc11f24d601ec00083dc82431754513411f8b820cb41ee40c78afe1c442bc40aba3a61c9c3328e4725b502362ea8a3680f70cb42bb857b08e605f2036d19b0e4e1c3c33294e10af9003e2d28c0a80130024035807b00da003c2ea89f0801f003c7038009015501b6004807b001e1ea40fe806d0b02169c28785e1101e1e942ea8c33159a3294534406d801e01ec00481fd0a1e447400481a1001201ec0369597206501b63d4800f1c0e01ec1fb93a5076606b404683f50af2047c06383c90baa2b34abf8cab103d00269aa94a900f6177c3b0800900da04a44bd8955024104a603d800f0f52263c01d89eb035604862eb89a280db01ec0078509024227a2004c5df001201b43b0895500f6175caa84009801e06ac004406d8bbe003c3b0806d0243168c0cf406d8a1e177c007876102a601ecacb817b0f52178440787a502421c9c395871d0006381c1fb812903d601b419c857f03f214b408c84f9030a1d5c1e4843480db01b427c92bd109d01b6703816f0a0a066c03641299c0e35b47fb812906723e540de8363284e04644bc8a5b030a316a094c3f70ade13fc427931326b904860588ebb13a604a4044892b141901ee119807b030252bc0078e071b1636243d4831d0dd604840c08d8b1b121bac03d94af001e381c154831d07ee1ea416382cb04a60354075825e82431a4c22180eb08e253d428284fd044a048426c85a70bae22744d3425fa9ea08941548255274a00ac05a94b084ab0fdc8b04233846201ea0c0d355295201ea036c1c1037201b203dc1810f520c7400785990b4e168c03d81fd044b17544c2899713fa00ec28489f883fb381c055c6f30ea21d4c1e58b6302c6110c129914480f7177c007876103021cac0bd8e07015601ec2ef800f0ec20604393872b0e3a05ec2d185a70b321ea418e81f9284e25e442781190bae06144b8953f11f107e62d385991c0e06f40b781eb0a0a15fc0cd81632af645620f5c47109ea0cf43ab805d04a655f20b7c5a70b32381c2b7816f0a0a45640b141bd89fe140c238816308864c2a03dc5df001e01ec3b04181863a003c2ef8181037a0ecc3b0900103ca4b147f88283060e26c20dec181063a177c3b08d892066362c37585d50891067e3798e0700f631642888d99044a11b403b9247033d0606007807b0bae2672055c321015505be93b91e6815746ec078408d88e602ac0fc406b9b1601aa004c599001e1b6c29283f70bbe08a4a5592f503020234000816f02f61d84204857700fe0b5c0158179041a002443e41ab8412166436d852529564bd41a195ac811b003c36d94ab01190686288902882a7003c03dce070de6475c6e9810d09f21a8c0b184430db24a946d0807a824710043e5411d8b324a4c2cc86f707a903be93882c8814b15b415f4083830e020c7b24067824627f2029cb3f163e0f7c513400f801e149429987a90aba1664029808d08f611b49358c0b0df20294819901b00ce1fe48d68593039e49dc077925b1ec9019e2329235240a019c7f886551e764da482140ef8ff246b42c981e1073d0296292859924d61be4605846d08f600d4299855d278a06dc0de90330462406c8d18ff1246a1fe48d68593073e07840f18f652a163b0a046c00100d736243754053801e166429285df00a608943b040538bbe003c03585990f520004029824f0002166429285df0ec20d5c37585cd07a60f342aa923f0eae1b5c0b1406b88121d82029c5990a4a1d843798286801f0474236808d0f5203bc80d800f0b4e40cc5ac940508f602940e7855d04de53d462c93691fe248d43fc91ad0b2601ac1fa8c0b088616ec29680531b7e062c05d406b8b4e01ac2ee8123932e54e44f040ef801e047423685a7035a03ba08ec08d001e169c052811d2066175c225411d814a1ea409185090f520294091800f0b4e06b41fa9253011a259408e858b225203bc23984f509ee44e413c8f43217a0b7c4c59539139d02362ef808d001e169c05281a10366175c1374123932227cca9c89da811b003c2d381ad0bbe02343b0411d8baa27f2052c00f0b4e0292055c0e708e2110c0d581ea814b0294055800f039e1ea41fa811d280a15f42bc84430a5a40cc7cf901b00a6062c7b281ff0e1a1c5c823903b0a72122c328938080a7039c029925681df15e4296940507ea003c077811f8b76110c07381eb24ae53ac0a9411d814a0fd4055800f0f5211b42398001023a07f469481e90dda110c08f84df0245047e78e811f1e7613dc11984ee83fb062c03691a703f908ce9ed82c883f30264036411d87ea039c08e86ed03563c7408f8f3a83d704ac11941ab8886039c27b84fb09de054e19e845d00b904ae1df9386823b039c223857b02a614ac22e844300ba13c427a833c814b02ac00780a506f2) (q (ReplayFast.packedGroup 6 0xf441928496820b0aa40824285820600aa13ccc6f18a20f2c0d181a901ea017ca34426f83664ca2136cc51020e068c0d4805f027100160028202820b1d8c082426b8b621f1a133c41f06d5097e04d802a84b7058c3ab4251883e47249df8e4d0ead02de05380b682cf059c0bb802a8433146410c424f82960a82119c319044b0c1c5b04201855651a20fec4f90eb907e6128802a83cb0c1c0dbc2fd147506660cc839123690666515839714a104de1f78b7881ff0c4c18e897481f31ad481b40f3941a298c0b08a5281af035c522831d12ed035e1838093861225ea048c3890e6100f61d383210412024c01e82ad23761b54079406381fe066407c809104d6018c1e080d7026e043ca2e41b186262bda049c209007a0e9c0498e42835f0fcca1d40938e720fdc6dd82ab083e0c8410491f104a60944049810f1ba60e1c493416f855e05ba082c421020906ae1d59332820b0414a478c248343027409e419b874e48da0c7c5090bc1061e20085a88303462c1f6417d914a17820bdc31915c505be20d923082db0c645484169967e2c7c1b68b28825b143c17083ec8253289c2c78b38824f066c2c7858d17c502ae1f58a6f0b1629d2036c0ab00d901ce37b8072823f165c0b6400d8a1a0032012c399004901e618e807880174a8400541198d7606aa052c56f0149045e104826c81df1cec2d040e78b0a21e206ac0090609031e2568266818b0fc419940bd87de2e22058c3e30b7902b60e788d08113056c5ff40878a32536203cc309062a2e5a01bce070db20172005c60502d10026004803728a2002c01b822d0011002e0058009006e14941f98599006a4ccc8a5841505521c4c0448e210aee13ec360400b801200dc1608079001617540d740838b1e27e201bc00b001200dc658956700f3007c004406b80d642541428eec80d70a6c0c04037806e01ac01b800907e601e401b800b00120fcc00f80bd1fe2021c04184312002105c144936f1d85020e004803700160ec43d48082810f0024005801f1992559a01bc009003e002c0438525006a166401b80ad24d61c1ca5540ad816202f401980c4810f002400f800b07e6021c2d1914b2596175405640878016002400f83f3016225f405e914b259600cc8458727010d031605880c5017900de7238036818b422c8ec9356817b17544e040ad93b211244e089e704c63fa2054c73d237d003e1bc800e81331a0c32f86aa81170cd44a340879fd20a0c7fc407b845606dc20740198d66408a005c0090016514400c4079a8724b2a00cc009003201e4005872d016501e6004800b016600642d385a3001202c41d883ab0b32002c3d4801f25960684287807b0baa01e203dc08727ad01e68ca8b6f153a14745c691948033002c00480b300f200241da83b100160fcc3d48433079a0f3c28886eb003101e600483b50762002c1f99439003e01e423694f518b25014302952d0866046442783cb04ba0fd422182c680f3002c00483f328724b141da850f00f2149401a807b1ada45fa03dc73b088616e203cc0b1225242c477f82852b190066058818720663b0c7b2958d0116063a005c00900161cac999800900161c9c39585a30b4e007c1f98019229602c496581fc8033002420b800b0e5645c2005c0090016006403c807a811b0aa41f99457230901ee20a82c105520fcc99983ab0e260ed493585c300f501e600c811701310066005847b00120fcc213855d011a006408c846d280a01e40379225017a02a492382c5039e0ed40f29453258a0cbc288869108860fe43259545018a143c05640c587421f449009205202204b478940798016023400c846d0012007c1f994f50a221354387867b02f604a200cc009001632c404683f308da044ca028079003250fc05482c500920ab41fc8511099901e620b8078815b407c7fb828b1fcd01e6236940529ea144495184d508a61c3c33d926b1b320ee422185bb0a5a01dc062807881333324004408d98b2002e00487a907e6000400582a90582105404683b5015a026407380d5018e13e4710907d0b86047a073c2a90df206cc6948201016a012ca9b40c78012002c3d48001011a0fcc20a80ad0132035406383b50a1e501407382e909f9039e45c8881211618ec07540d589f62162063c009011a32c400f9586815b0aa49f880ad008e4c9a04cd243076a105416082a9013213d45ac824f276e51cc0d8820081330ed420a8f1501321be40d98d290402012c8e740998d824b8427f408d8012002c20a82c10552007c1f980b1011a10b48a5871304620264ac3803305d24b8427e409989ee01ec2e18576811b490c360866b266602261d5871323a24a0a005c0010012007c0fc808919620ed40f2936b258a561c287808d09ee093c845870f02f615dc0779339044a002c045817c811b07949628ff71d720a247f3408983f2002400f83f30162023427b9405011205bc8ee83f50afa031ca2784430e1e48b4077908b01ce0264ac34089801202340fc84f90162007c1d592cb00660222046c0b103f200241f980d5024e05bc287808c82df10b48a58417109d049e06a80b100120fcc287842d1fee407475c841703c605ba06ac0b10012007c1d58729258a22fcaa080e701aa049cac3408d811a47cc962408da1162204387863b278215f2044c0010162561c10486eb2b1a3aec817825b0112) (ReplayFast.packedGroup 6 0xee1b1832f06b200ec0d0c5d32b0a009c182403b8bae00ea080c16d154500ee19783590baa52a41b1803b068d03ee1b88a0e819f147c0d040bf855e03ec06780be8147147c051814102860404097428782020a1a1b8c10918b10dbe093830486d716b4a4f436585520fdca7d4363865e08c41ac429b8c0e180c38240fd8b9a040c07e812f053600aa1b0c4371d550d662e9800484c7175c50f40a588322182002c037014a00142eb826286af5204182434f85fa2aa2131c5d5018a2d0a114c51506ad00162eb80a5006e001413140098baa2a3a002c0090b4e007c11480050a2a17541a7435781c2050c100825f8142097a1a7cb3f1672162c284901c80134dcc004801f06910cf61e48e3a856f04b44c34263814a00dc19e801f2902175401dca27151e00ec094858d056e2cfa01dc03b04c62cfa01dcca502b600ec3d387ab0a0e2004426853d07da53742228b050d164e9a19ec01f00120cf41a4c5d5068f26b45478da916090cf6004817f0baa289c59f8b050b1a0cf2125c7390a2a173412580c3024e07a42228103025e47f219ec5d5025a26b2155cad70b1a284a145c5d1007e037ca3340a5814a01a401b85d7060e2cba052c069060e00dc03485d70149098e36d82b70a4a16642e685510002111412540a5847a447428a8e0701262bac9658b2104c60a2c2d38fe70a120294595428b943e3fc46ae8395024e3f84596872b0b1a3fa213fc5152935067e18382fd15f505de07082d6822f09fc39488a8814b029c15d4005814e0ebc0528c590b4a05dc07e8004814b16943e3406980d200dc2eb8b06804300846ce4069806e02942eb80c500d1029601b85d716120c64572407ba9ce1a2c01f40698baa2c4a02dc207024d01361898a38806f01340d4804d00f600dc02d8bc91962174c5e5405ba8364dcc559825513a236a45cb404d806e01ec034804d232e2f22026d197009a17545f0404d809a2acc0528b970ba6016c5ee40a5948a0fb44258775022e22b45ed406980f601a4052807b00d2273c15582eb155e09546d48b9480d30aac03d833d033e01a414542bf8bb20c12034c27704aa08242ef82bf0b121634034803d024e36a45cc42bf857e182440787a5242217545cf433d818a0aaa15fc12d153d0aae03d803713a20c6c5ad428b8baa276203dc07b0f920a2a03dc28b232e01ec01b85d518050a2e03d8309060626ca043c8a126fa422a03dc0870f920a2a02dc42500b6381c03d86d902c5045e39c82090dd6045a145c087018a0a2a150c92b29ba03041a7428b84aa26ba049c3a70679021e04381a9010e506c04380370baa27c40498da917660024a60425580120d02049d41b26e62b344c79573001217645644087806e021c0499197009a08ee2ea8acc8127021c01b81850126175411d423d801226ba11dc185159a27c4a60800902fe2ecc61982178b1a04b20dfc583142106d63d48a42830b0ec48a34087830a00dc04385d50123465c5344087830a00dc2ea8209232e041c28a800b012213fc30286690d561a1c0da8333274e095422f85d3010e30da0dac515012206d41f6868f109620bc3ba80c1194a0cb461941b5a32e2eca0c2c3410412049c00485d5030a2efc4e68a430a1e00ea0c2c5d5030a36a44c24185861227f41f691751159049e375811f8002008e288811f0045043e2c4858314e900de1a387c9060e00dc052c5d5179d02460838502806f0d1c0d48347009a0c1c01b8a0b0122174c55a4091809a08ec7038ab10726024421283130bde2a7c363807a8123013401ec5d5157100de1838347006e024408b810f014a00f42e98be91736500c8ba83ec821f174c52540a58ba62f4c1a4823d17d1024604880a5083a041c28a800b09fe0afc281866918ba06d478486ab025e1a1c277946908a6043a052d58f06ad024636d85cd084e08242ef81070a2a002c27f80ef05560a8428194250cd21c14060958f030a1d849e98541012100de183834706b206fc41b84250e72013410481070a2a13fc62c828b0dd60afc40a847108e6029463586ff024e00dc703812f06c201ec09e8a3106a61ca410b8313168d01ee083851509fe11c4221807a86c3479c022813c86b3530c104810718b2563c00086eb06af17545278bd7047a2fb2145c425020e145427f82bf18b24bda0c7c58b031d01ee07081070a2a368403d42378a3e08da08bc4250e72173408b828a837f109463b92bd0e0606fc1c34219820e52120d4c10729a631440d181a90a2a13fc097850304324c021a3c31d060e0c644d8434392aa0d062e98304867b1bd412843378b1e3152176d25b0096011409c418983120bb20fac0a103ea0d1a199c7cf01de110a196c5cd2396492427641a5834a54c209dc51528d20a1409d43298ba23362051c0a3013a00aa119c23317be0c0c5be43278392496a0c1c01103050c9608480eb05dd0b861bc857e85bf01f410142d7814e5402164c1e9025d0afe083822a84df49849be813883770eb41374117884a041c1158117037606d4097400b820e145400542ab820e145462b800b8a06002c27f42a1883a041c11585150a0606ec0da84ff025e002c62b429b88b613b2145c209020e08ac28a85c5068213fa08bc515022e13b213cc5dd2a4d009e08480268043037c103851500421a92013c6a9004d09b613c80a104d90a260539150850f))))) (q (q (q (ReplayFast.packedGroup 6 0xd42928599023a04542aa416787ce0cbc121938b2b6a03cea8294d6811303cc044815d82b20574563411f865a047c0b34165861628da0b1c01300120fcc1da842d079603841658221058a08a400a809f28a504162e683f3076a10b41e48105079603841628229002a0d2a004c5d7001101a6034953917d903d607085150b9a1f3c08f8c970d2203f404785030d46058c19983d3247d00260098181002609b400480f502ca027c0b84165802609b407a80e12b32049c0bd40f5802603d4004826d060e08ec03440f580260384acc826d024e174c18380f4820b0fdc10740e386322bba01ec6bd20750026082801307e600240b980dd0436038c09c816500ae0a12004c013020a0fcca2c82d3007a00242ee8303153900f608282d3007a004c1168104801f14b4007410580261ea408281a9034504162eb810503520c1c5404105802604140b7418b860e01a20c0c0e10a2a456a0b7c31914f904861d2812082ab181c12741538a36564a08fc5cd02a5034e081827e819b175c13c40bb80d22f3205bc1cf0055027e1978358800b0cbc0024057819a080200bd2ef002d007608f82988027175c04f801d002602ec02b82bd15f9027e009809f08f6000414c8340813f175c05d8057003a004c11b80010ba60a64580401d80ae027c00984270176175c00e40578bae004c0b782bd00ae027c009821f01760c544c34057813e02dc00980bb001a05bc2d780a700ae087c1da875b01a609ac8008fdf048a055419a8e6b14f905be05b809f002602ec00683b50b62007c3ad9033014606847ef81ed048a161c578405784ae4984a108056816f02ec05b40d3846e2a0a05bc30f2b0d004e2eb80128097012c91c40138176004c04f85d302dd004e009809f0176175c2e98061003e2cea009c09f002602dc05d83b50b6e2514ac2837701a5051e1da84150871034e10e918901a60dd2009c013013e02ec0c0812d803e0d0205bc0bb016e162c096809f128a051a096c0bb016e00342c5812d0bae063a096c5d7162d02de00980b7013e251405d812d2acd06062ea85d7068d02de0098341001a02ec009809f003e169c1da958701463fe47e9829504fa0a5c75d8fe92056526448c86e8814750849be82048027027ca40801280970f0c0cf40138bae06ec04f80bb0026007c2ea8b3e802702ec04f81bb009606042c5818f014e0ed405b800d0386069c0c5801301460ada0f6d54f15d906ee2eb809f05a602ec025818107da212c3ba81bb1676176459f41bb8376162c10a818f01820b5a0ddca8b0b062a22025c00d0176027c0c085d716320ed42c58583162e2c6c05b8289034e012a0c0c09f0302007c04f948103d906ce2d383b5037606cc37c8413123202840d291ce83db175c1578181013e02ec0f682b7861e0bf457241ed876a105491c83c11a2e17545478b3f16522bd40b081ec855f175c05d800d0baa2c7a0e1c3b52651067e084942e8303027ca4085d70301012e0c5804b05ad060605d800d03020fb442488010ba62a2c59d82d10a7d063e3848a868303174c58d417b8ba6175c597409f856e027c05d819e813f05ec10382af024e02ec0bd82b7057e0abc0c087390ba2081c458852b031e07a42d2846d0a220aec0e180d3013d063e2eb8b2d031e2caa157c2af06810afe05d911d056f0c7415783130176175c4cd42af827605ea145cb0d28de01a209dc9890786252c0b2821d01be321428a94690276027c14542878bae05c207ec51501f908eea9c8b0c833f175c57d417b8bae05ec05d899882f7175c05d819f02f61754599824b0ba62cba0d0cb170b0e2c6a0cfc5d7034202ec0cf41a18bae02ec1898027055d05ee0bd81a08347175c542417b8bae02ec189817a833f067c0d841a1817600342eb8a8502e32c54a9c8b2c81eb0684587405788aa155c9f980568177174c0d4823b04120dba02ac01502e202ec02a4095843a326c0d1809501e908ee028823b03520d0a11dc23b056e32c411885d5050e30ca15bc23b03520afc2e98c48850f2efc17c8bec847708ec1189539006d08ee14382b7196208ea15bc5d50ba62b7a143c231084e06a4ab983071315085e1c28bd305f22ea2106c997061a2a720bfc1090271059e07e850282a7082c29488b0801b0cbc0068358803b29fc10f8afa801b00ac00e800d26e600aa006c00d02a6175c11882af0462009c4cd41538bae0034118802b02a6524418985d5004e2cca0a9c9a707da212c2ea87db135a174c0c786a9059a53d44d2400d8bae046c118800d02a6059c57f858302df2c0400f82ae82a700ac08d83b3001a08c46d483490b022a242c1858b060a2a1c70386f302de38a2006c231001a0adc53f400d9b5200ac1d9823115fe143c2f0880f10221e9442287cd1946054c0aa853b0d8e0d4c5718cbd001a2bf42db900682df3f6406c4167846226620a9d32f2b1229fa090c321249e059c01dc20d02dd00ae1978359007604840a98739084645541fb80e1005656641b9415384aa00ea015c3f70552038405f83650596054c143802a824304841b183192b0d0486197835905820d8c88e410f821e0d7a01dc5d706c600ec197835903420d8c197835902421754a548b04824352a4189911c80770d8c19783590076521c090403b807605fc2e9835682ff52041b1801f02fe085c157c5d51609085eab3821700c1) (ReplayFast.packedGroup 6 0x254598803b108651bc39f8c310d8e05d42d88ddd233a191461685271966116428680d923b61c4c04782b109b2018201dc40b08461eb43eb868905460b9201bc00513de09a46e58020806b00140ab402b8bb2304a010c05110ba00140108df710ba001401089d700470bfc4df402190ba00140108bdf128a17645f94021861200142ed89aa801b00140ce400b800a0ea44f740098a2a042406982c9027d001600280d7005500160058009285a0012005c00b00d100262ea800b001a00244f08ac11b5209545d2400b8046008400580350b12163c01b823700a600242ea8c42806f00d40058021006e1754002800906e20faa01bc163001217540874035804200d402981630012045201ac0232a7200840b180090baa29d2011c0210016008c2c7858d0b12003401a803700a62b4201bc053001a2a646e180e1061e2aa201ac163001a001401b803a8047002c010800d02c6008c01a8a0f0b0e020a01ac163001a281c6e180e1061e2822011c163001a00145088035007500862ea80d700160084a9c80230ba60354182800900820af46d48bba8083001400480ab29e60102011c00b01ae0084006800900ce008c4c24021801a0024ab78a170b12163c010830480770aac2c481be806f0dc456740358b1603ea005c5d50bae002c0028009006a50b405a40358016175c0b18005001250b4513400b8baa002c06b800d006e174c18285d7006a00ea01bc00d0012174c06a820d1559004e18b8a3680171754031800d000a0024033800b01ae174c18280130bae1e943d5880f109a178401b850b02d253cc59a40638baa035c00580050ba60c1400985d70f56213401b953300c500de0048406801700340048adb07be174c0058a168027035400580091a3602a44c2400d801a004c05b803700d3175400485d7163d018e004808a806f17540048013006e109c1cc80690122177c3b08063040e049c04f406380c6252ca689000813f0024ac1409180d2081c0b740698baa01a2045c3df167d01a601b800900d21ea41898bbe80d30f7c009406181163f4201bc5d5006e520400983df039e081c2e980d104ee049c020c00900c100de00983df0012073c1038c33017a0014004942d2225004e2ea800902e6175c513800d84620012005c01302c60352002c5d5000a002c1048009001a2ae42e98bf1024e01a2006c0090082276413b800c80171754184800b000a00dc04883df0012027c21381cf0412465c05ec1270ba6034204fd19713f9002e05e8005006e024404f8005006e02441ef80cb0012001401b8107054e002c28a805309fe0a443348f0904560ffc2e98adf0f9630da065c0091866032c56d40bd817a0014104804102dd02f6002803701220f7c004804113f9027e0048997019627c2048c005006e0824004809f01ae285ca9c8a7501fa157406b8009017a02444c285df06020932048c0090122001207ec12714f102f600480d7000a00dc04f8a172a7229d42e68403022a001401b83e9065e002429280bd0b321f7ca6783e10851035e0b1811e813f0014004817304ee29a417c81b4800b17542eb800502c6027c0048b1f144e02d61ef8b3f00a655e2041ca1300a7049c10583db01fa030a01dc009135a289c58f8d1b07be1e9459f880f057a0cdc59c4023857a020a002c5d50ba6035400980050076175c0048b43160a016c2878009151e05f40118128800b17542e980d5002600142eb800900a500ee00495668043008c56a400d863a2f82004c0090056008439c800d0846455401d82a903964bf435483b30de21c1c3888f1f016a0bd48d29307040500ee1fb83a50076048419092f1249e07e2004c021004e002406b802104aa0474a7780ff133d047601094a90bb60c1206bc009023a175c06b8b1481ff0c4457c4021804200240c54021801200dc08e809f0bae2c52004c171004e05c43e480ff004200243e584030bae346c3d5884d02e20a2c07a81b081ff05c43e480ff0012008468d87ab109a174c0b8811d07da03d41258bae81ff0084197811d050d008606b8171004e008400485d302e203fc07a824b069e2ad207fc3df0bae2a2206bc7c902e10026004823101fd002607f87c90012047406b4009823a002408fc255002503fe07f81630042174c2eb8a05144654e41258a2081ff047c2e980d5002603fa08fc021023a174c0968163141a54e408f412d81aa004c131411f94c6058c08e802701ea06dc522402182e2037c08f85d302e2174406f81630042081c1978027007e04b4a59868b1b3a4924a73817b04ce21343798777042d00860a68281029a1bcc0b88163065e00840bdc5d101be081c01f812d2966088c924955a804305340b885d10e7200820a6c1710f92053208fc51501ea047a0b9c7a9002505c608e8341295208f20a6c11d02f504b6a59814d11610476a43809f023a00dc00f85d30bae2c6a08ec12d2902174c08e9197003e175c545411d823a04b4a4081cf013e05643ad801f02e24c1495283271ec905c600f811d1a361eac42695390ba604b48b985d7167603d4580411d835e0474175811d002605c45058a391b52465c4bb4171823a465c08e80370026082417e8a092a7228f40b7c1270681047600f811d0026175c17e8a1a823b004c50e85db149504562e9827480ab52f411f81ad00a902a69089511177d00d610485cd0152)) (q (ReplayFast.packedGroup 6 0xe6c7e58f53048a056407f4185861e08fa0b5c16b034a097c09c41518a4204fc097815102bb17242e24127824e0a3c14e907a824f43ec1499064824b106ca2d411985c64cb2089c11d025a03446f68120816b047c05d839701690226044815d157502f61c98399043d0156a61800f817a015400782090462049c184810a821b54e40b4836d0441042e1158119040903a60ad8180817b09d400780bd00aa063c10494c3047a049c1b6821480cb08c411d405584ea06141188035004101160bd80e901f9003ea5e81e7035a169c10181ff008a0434085800f024a044c032805529a652620f3c1ad0b4e534c9298cb104f2111c0f380211962494c0d682790b4e111c0f3824c84f31c4c2d381ad297a09e4a2285f30b76460213cd25329a632c413bc24d004109d68cb8231046509b60ac882c8127024c3b0426b9f3640bc0ed8ffc806349a4018845e84bb066492f8a528447088c21783fb112508b674c8e9d09263a8208bc11726ad088e2178223092a11f477c42239de61224887414d820a0c64187814c83df07bc0a68307047107d61f8842a83df0bf418980b4820f0c0c17e811c82031c6cabe40838202041c1188082820f465c083416d862601a2083c307033d040628d810718a21724a3582a709fe179c334959081ff07bc07f816d01fe167c08081f5154e039c55441f58b5603fa0b6c5b5141104060b6810083df21cc07f416d954205b453f80ff03d31d7c231416d82da1774556416d82da2a8c00f85db1551078e98382df0fdd077e3ad825483bb0ec400641c38c0618320dec8f91d4607747a241b5836a0d840f181e11d2106d67528fad03be3d22003c0070bfa0f5c1e280970d160b1ca7241778bba02a20b3c75b00190466111836d017503a6a9c8206815710540748345054a0aa405585d90386034c08493b681d308b40d180350362092c07481b7266651441c4815905520fcca9c8e6b105a083c363868b07561cac16381b5063e059a074c1a3006a0aa41f980e906ce3672082c10f06260472050c3b30081015e08c81bd0d6a1af489e4037800207a200bc05702ee014404d80a104be04143038615065600dc1bc949d056a005a01bc05700a2097c082852f02ee00dc04d832b03de1854307813b0a2a11e427e804107e60b74216410582ee09ac02880a102ee00dc070813b0c060974a5982d908be0a64082804083df07bc0fa425d80ae145402880a10b7609b407080370c06097409d804107e60b141da86c884db11c4170866709f909ae07095990a2a0ccc22180e104d613ba01bc0e10a2a00dc0a141a98bba024201bc05701c2521412f93a5021206a411982d3006d09ae9ed95a084d3026c8ea42678986012422f41fd8b8e07f2131c3cb2a3604aa002c0051cad095e002953a8467001411941f3800a07ca0cac0050329095600283a8849f0014208424d800a380a125c005144908fe0028a40847b00144f2423b800a275a11cc005173908de0028b10845700145264229800a27ba112c005188d088e0028bd484430014561421f800a2fe210ec0051839086e0028c26842f001461e4215800a27ea107c005167908360028a72841700146114207800a30c2102c00517d508060028c4a83f300145e041ed800a31020e1c005168106fe0028c348377001459b41b7800a2a320dac005164d06c60028b1c834f001459841a3800a26aa0d0c00514cd067e0028c2c833b00145d1418f800a277a0c5c00514ad06060028c0c82fb0014607417b800a30020bac005182505ce0028a7682e3001452e416f800a29ea0b4c0051429058e0028a6c82bf00145d54157800a2c0a0a6c0051761051e0028bbc825b001451a4129800a2e3a090c00516d9047e0028b60823b00145a94115800a2bca087c00516f903fe0028aaa81fb001456540fb800a2b8207ac00515a503660028abe81af001456c40d5800a2e4a068c0051535032e00289be819300145c240bd800a260a05cc005156d02de0028bee816b00145ef40b1800a30e2055c005168902a60028a02813f00145f94095800a2f12048c0051889023e00289f6811700146044083800a2f9a034c0051771018e2cf946a80bb1cec39e805c80c316c4a39405181c22562020c0050076253c01d87c9000a30d42ec8c3880770014020885d0076303c2ed8b1c8077018442e80410076046c028806728da018a033c00515ba176c5464063800a3864031838b06262eaa031c0050626018c5814051800a010442e806100a2019c00282b31c32046c0348063060e54ba034c0052a722c9c59e838b063e0d5430c85b10d8e059a030c005007621740308313060e2e8ca3680ba80c3001401d804110ba372c028806100cf0c1c55b4061800a372c72b811b00c2019c1cb822480cf0acc031c3e524124f4c05882c30fba1f7c34687a51946057c19887d7017203243c2830704710186002953901ea2cf2028c00506260c1c5ce40418f9200ee42e81a9006f0334011c005168217645a2400b800a00dc011800b060a169c439402380160c143d4802b2952008a015c00504d1008e01180051c29008e00289ef13960be44eb4021800a275c01189ee80174dcc42e800500160084600894500550086002831d13bd002e010814700160c740058005006f1ea418989ca801700143d48bb113de0fa4010826900161a3c01b8c19063e) (q (ReplayFast.packedGroup 6 0x1140348059004a035c105812303010096012821f030e036202cc16902e2083402c818a828b40448028145203d03e6178817301f2176c12540f9882e08bc178815904ea03e40e3823f00960bf4115415985e20564178823100420c2411541598042092c0ef815881f30fcc13a914b038d01360f2804d1489004e00982410197004c07c80cb03420c4c11f40f9802603e401082550eb60c740d040f9a8da04b4181822a802706ac534816f02ca290c009811b060e03e2009c1ab14d2004c4c240f981f2293a0b2c1ab02ca29a20d6d4b3192e483c0a141ab85e205ba07cc5c9130a148407081ab027a10fc64b84ff241a140c35380f8835704244c241a9877e4b4a0cfc185025903d608780f516e20e3c5b340f5a4be03d20ccc18f00ca020a0c7c31d035906362ed81b082db08c408d831d02d903562ec80d480c33784138807d03f6018410140e381c60bc410740e381c62cb20c1c6691e1105de0fc85db02ad05b60b689b7060627420b6c31b06122d6a0b3c01f03f100ae00f802a801f19dc00741638936003a0b0c495001d0556249800e82a3123c007414f8912003a0a4c487001d0516240800e826f11f400740f38942003a064c3e701e50246064809080bb01740a241218c2a055208cc63904cd04461ce839907262d92087c19904ba28b207cc0e12b320cca00dc01b0305005600a950a803f2e2c00f40bd8362092c3e581b680d302f4034401fa952007a005c00b0175007e00f823281cb095401040cb8eb6022205ac035004101360f2804c80631724018407180e20462056c0ad016a06f200ac015003602ba048d0fd0d6a439a00cc019012102b60da80e503aa076474b407980f20c6405640c98d7a1acc87440c38a5208d427f40b583a6076c0eb8e9e80331af400c40a5a0421af481a409181f2407a047c00f021e45b4370408b8ec208cca36814c811302940064083862a0c6c08e407b806a02240d8807b04aa020c02a85d902f9022603d8255006a1774041c75b02e901ee01a831d02f501e60e7808880d305c41c5818a80770a6c088401d89a2088c007c01d001e067c28985c900761844617403b803a003c01d85d9185500ee00e800f033e167c007801d10e6067a007c00f0ebe2304007c069001e023c04181bb0352003c047808303761064179803a80d3003c04780830376177403d400f80f2032c12a8da900d21d6c04882a50bb217740f6800f037501ee3ad809080f301ec03c9481011e1ea418a806880f70bc403cc01d00f62cac0cf80790a421744a5c85db185501ee00e80790236048203cc01d13d2067c289807b011630bc39c81cb089a01e2045c01d033e0524206407b803a067c0a48b2b0eb21774617401d860e007418c8b5c803b01ec16a801c80f71b2c18c80b50626020c00e85dd15fa038418381ab1615007600e808f062e032200ec01d002e05b200ec0830376007401dc5db03d9007601d82170a4a04dc048801d0e064af400085990aee13ec061403b803a04dc04892bd02c60004012808b067221f40dc81c10cd60c4c034805f2b324f9a00ec08302c601ec065803b08020e4c2d48217003a014c0f6407b82c600ec1c983e52a1a1f7c422807a826f04dc02a85d903d904de2ee81ba8243020c4f4410f845a043c7c084a11f05043e24d84951f1103d61ca8bf481e3474c1c1837f00fe053c0e240e981d20e741cd817a81d3043c1cc812081cf039c0b4818b02c20832073c25701d20362065ca95158a03d40a88a87026e03c456880cb0bb22b52065ca95158a03d40a88a87199203c4568818d0196283c07381fd159d054607885db15a104de0f48abc81e3098407a40cb842603d205ac31d137100ee0658b230076176c60d403b819608742cf80b500764ab460f40b5816a146c10e40cb810602d605a8c1505e2087205ac31d13c500ee2ee8b22803b176c0dd400b800a109c1f4832f00160814a37884d0eee02d2005c0cb0456109c1f4832f0b62173400580b9003a00ec11d81510fbe1e94422813700560a8429386f508b203c20a8c427000a02d605a84288017109c642800a819708dc00287cb0bb602e405b80250df20744102406580ca005c18d802080cb0da403280a982a20352032c75b04aa005c010c0210152019411440a98042032c0c780c50151032e1978167004202a60f380a880cb0c1c032402182ee032c11d81ff018a00820ffc167060e08a2065c177290e08a418c80ca834754448ba824882ef05dc0d140fd81c2145409f80fd02120bfc05c41e78bb2015416641ad8636043a0d5c1090809012e025875f2aa9012e0d581ad009603548cb81518bba0452025c3ab02a2012ca1180f7010e0dec612942302a20eac02580f7042a1c4411e81ad03fe079a11ec0a308763f2a10ad0ff053e0a4c776937d20d507fea11804b02a20eac07b808706f602cc21d87111f96508492e41e782b2092a0d6c6f5009505460a8876307124ccc02586f5034b06742ee8115061e055a0cec0d5061e02520b5c30f01a105461c49333082a10e402594230dea044c8cb815102b20e6c2ee817482b317740b74151836204541cd824a807b00f4814404b8756012a08cc8c3015d012e08c804a824b055c2ee809482330464092841b0872508c91c83c1078a0f1c1f9837f07020ba413780bf02a205ac1768113030a0564187819c82b3) (ReplayFast.packedGroup 6 0xfc48b7871d0679003e006800b0042007c041801b076a169c032802b00664b1403688a12116029cab4800f217e0a0c87d406d823a0bf408f40338056007c04180650b4e0ed40069491014602c404381270386078a015c01f01060194014c0350d1e049200dc013006a00aa006c03300521994005802100d601cc209804b07564754723843900fa006c00686651c8e56ac036808901f101f6366870f074501ce03580292852105417381f5005219943f7807300fa1ba4019800b0042006c0898185011201147cf40898e4e1ca40564073805219943f78011285201ac005802105820384046406b8466017e0a6805b80160084a3680828067002c0108033021200cc9958028806700a4332800b004200cc13480478a2a0502019c03300160084025805a806700a4332806700660ed439381e28067512c033402f806a0c4c0bb40298052022419f806b018a01ac0148089067e002c01081f5082a508c0198065008e00d41d880b30e4e00bc05791d924fe07ac03980f9032a1454045402f8052022419f806b0762002c01081f5079200cc1fb80b30e360d443878727082a0f2ca118065005e00d4264809d02f215f407c81950116026406782cb00be0c8c4668303016e176c11b408b84d61ad47ca408980d6022404587290019022e044803300d60fcc014800b004245c40708262811301ac0fa83b1020202ca035c03301060146005802128da08ca01fc129061e07e2002c0050ec100ce0a68029283200d4019803f0d16035c1878089024900fe0a68033289600fc07b803500a2065c00f895d032a071c5528fc480a300d40d24033820e00fc0a6802928321ca43ad803300a241940588635154a1a541878685294208e2028c1070016008434586bb01ae3f441878135104a08e2019c10700525064005802100661a2c15c86bb01ae08e413d9087026a2092019c10701620c3c13d8239211a105431a8032807f00fc0a6803529fe1c9c3ad8051051e02a2028c0292832002c0108051014e01ac6878035019602a2035c0292832002c01086bb2aa50146014941900a21a2c06b82831f9101460838029283200d40288635154a1a5434294a101c9014604980cb20ee04b40f0882c807f00a40058021007e1744005802101be18d40e1867f0992130c276403383862a941ad8188805300a4019872903b900ce01981ef0016014401040338016008422086a9006a00cc054402980d600cc01a800b004200a44058139017a022c8b88419015102f60058021021208ca014c06b0c6a00cc05e810500161a2c0108029012620bc060817f046500a6005802110a60ab401440bd8066022c8b884190161022e01980bc80d700cc04580d7019201ac05ec11d0016008417e811f017a48e2064c0330116002c01080c901af002c010868f2b420472045c00b0042014400580210a2a035a035c00b00424e2406080dd105e024a019c117006601ac18187270e3600d4045875b01b253dc072c23701c7177404f40d9a716507c0fb933300ca0a942ab810a8117002c045802081ab1bbcaa340d38126081c0d1817a810702c418c8082816300d40544083806a069c2ee80b080cf002c010805b802e053202cd57100ab012406c4035801609d4010400b831e002c0cc80f900260154015c5dd0495002e08d800b02360394015830506361d6c06a402b80aa00ac01a831502ad00d608d80e5003e1d8402c802b805600d41d58413085a0fcc0414035805600d42ee801f02ea086c18f838f0326093c1b683e90402016c16d87d7013e0a8c20a8d3880b71e8c68d805b00cd00de2e480d3042200dc09740d9809e050a067c0cf0a323eea067c0cf0eb61d6404540cf81c6039c06c8761082a012c35d8fc122f6042415480e1019e4eda06cc0e701c6141c6a280d922f6042407580ef01c210fc08c813c81cf039c04c80d881cf1d6c3ac823281c718d406cc6bb1f81035e707814281a3044407a40cb85060a3c82940c9811640fa05ec109035102d675a81551d7902ae05a80ab02c2055477140b5a19e3b7c0b190e681573b7407990d280d33ef40b08fb680774df4a0c803b282d01060a28041201204dc80a404182aa05248014005800a01046e586f5075a0942020c0050016007c020400b831e0082002cdcb00d200143a380e901950016002827504ed0016055801f0016069c00280bc801702d4183800a816b176c0df40ab812602d400f8275015602e60df85db034d02ae1f7800508521f7c0cd81ee812705ac07f80c900ce03f40684069812652d2033c067017208c40db94870bba03ea033c06700d203fa033c0ab004209d403380d701f5019e3ad801f2a5a019a06bc5dd036d032601080ab86360342034c2f701a101660558309046d011613a8045039e0164034802501c6056c416868b0d1e055c07093a900f70454181823680d309d40e780530329016613a8045039e06540c9805902b6014c1054059832609d402281cf032a20b4345868f02be03842dc959900b21bac0124059905a1a3c0af868b01c204acad08e6b0d8e0fdc12982cb055a177410d81210296096a022c221032606da012c02502d20834a9c818a804b009403d802104ea06c40c685dd02fa007c0f9402581ce009408680d704160604416831f071e0324345868f0486051cad0802104aa1d6c0f985d90bba089402a80e2804b)))) (q (q (ReplayFast.packedGroup 5 0x3402a845e803f003400f80208013040c004403f802a0014027845f0c0e180c1ae8530807b448c0798efa80773aa475381551d5900160ae8004806f054c002403585f60012019c611000900b6016800480632304002402f8b560012015c59f00090096289800480471d7c00240218be2001200fc5cb0009006e2e48004803316d40024017800a006c2908019000a14842e4801f09d629c400b813128d600dc27f84c104c9005e002801f14e2011c0848025002d007e00285210b921a2c04b8021192e52cc0a180050a420124011802d020651ac01884c1003d008e334805c8043001427380230056008403a8037003d00ae002801b09ce14840154023800a006c27380290a42008c015d221003900a64398004804b009407c4027803e01d4010402580c6001200fc005000221cc00f91ab004204c40124009800a148400085c9021200241464025a602327a011c4b7004300142e494b3026200b200fc0050a42172400f802d026204cc19d81ac803f01d406380850675006e002946b0e4e20fa00bc0e1009900565388004801f16cc002400d8a360012005c0d1021d0016002806b001a003c0e7800b0042520400a82a500490056005802100a600540668015006a008a00ac005035e0144002400d801a08cc1d8800b00421454a408093000a0384006800f006a45c409f942307920ffc076804500f600141fb87af044d0036160805e800b002c01080050036009c0144005803e006c00580210212003c0e7800d0a2a005400b80df000a020c1d882592926044c3538141260e47fa00bc00b004214548ad801a802b002c01085150036042409f801f00360054a7b8082800b003400580210096001401e40158016008401581c30a2a006c084800f001a005417780910a020204074804b0fdd0056005802101be005c06d802b09ce13a428a801b017e042400781cf22f600bc31e80c306d600542ac40178036005c00781cf00160084069804b004900ae00580210a2a00aa017c00b25720082015c00d0149007e00d800b004e008200dc1ef003600d408382370d1e038c00784190eb64664430809304da02ea00dc03502ae177404a803502ae176c0b34017884e0532007c00f002e002c1948020802f067c007800b02760082007c00f0036019c0058021009606cc1698065002e027c17e8094802f0b4c01a85dd0045003e0078017002603e43a38082802f005c1698065007e17640ce4017802e00d402d802f0171005e0058021002e0ed405040178016008400b823300da0034005802128960b4c00f80871142422c1f8916f014e026c01d83c925de10d200fc2731bc2522403086030406) (ReplayFast.packedGroup 4 0xc14007800100621c9c38880050006002c2b29011202a03cc75b804914c200b2005cf931f3205247ca4009801e00bc00d803300aa519400680590002015c302800900590006007802b003232d400083d3079a33941be800a800300ac017800f002a0044a328001007d0056015802f001e006c23c860f0c060b3c123400b801e00bc9ed801919120f141e9834d000e002c6b04007804600c2002c02b007a060c00f931f000a1cac0104005800200bc01e8183003e001400d802d00ee00e2002c01f000a00dc017803d003200040c1802d002a00d403b80070a8e230c271841d01aa489a01cc04f08be239c3038038807b00bc00f84fd19a249ec0c88044806f00ac01b801f005e00640e49465002900de00f802f009e117c3039227000200ac27282090079001600f931f005e050c027845f0c0e489c0a0800100ee239c002401f805e011c020801d0ade4bdc784927b00fe32d401b81cd0c06489c192804300324934047804b19221cac1d5801f00f2005a025c03701e20f3c0024043808200742b78047006e00f2020c04703e249fc021821903e201c42b78040808f48bc017801d0ade4bdc93d8cb5039a01169138001000900f600c81c6807700ec034816301e63ed2010c045007a00840a78f02808b44bc88f81511dfd00860a4803c801b)) (q (ReplayFast.packedGroup 2 0x64007800700020024055802b003a32d40058013001a0044007802b0002002400e8cb52115004600c816d12e500369a585dd1431002e00780010012006400f8017000600ea004c00900ea01bc016400980320004007802b0012009c9c840098036000427640038156075c05a8eb88003009400c80090056) (q (ReplayFast.packedGroup 1 0xac0178003205240ec0aa80f3201e031c7614003804a0004395872d001e40a481d81492035000601280010e4e00c2000c001001e0024002803b0006) (ReplayFast.packedGroup 0 0x29004a0004395872d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31948 : (runProg 6 (evenMask 217) (s31948,get4 s31948 0) p31948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h46 h47 h56 h62 h64 h80 h84 h102 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s31948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z615,Z4893,Z615,Z615⟩,⟨(R u29 Z1554 29),Z5603,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R Z6532 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z130 65),Z4052,(R Z7565 u64 64),(R u65 Z130 65)⟩,⟨Z993,Z5059,Z993,Z993⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R u49 Z2682 49),Z6704,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,(R Z4292 u84 84),(R Z7726 u64 64),Z332⟩,⟨(R u24 Z1207 24),Z5216,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6180,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z3043,(R Z6868 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z505,Z4745,Z505,Z505⟩,⟨Z1409,(R Z5375 u84 84),Z1409,Z1409⟩,⟨Z2242,(R (R Z6338 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3357,Z7249,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R (R Z7463 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z721 u80 80),Z4930,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z5687,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z6566 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z178,Z4124,Z7598,Z178⟩,⟨Z1009,Z5089,Z1009,Z1009⟩,⟨Z1837,Z6048,Z1837,Z1837⟩,⟨(R u103 Z2829 103),Z6758,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z357,Z4370,(R Z7781 u64 64),Z357⟩,⟨(R u93 Z1281 93),Z5247,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z2071 102),Z6218,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z3092 124),(R Z6958 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z538,Z4772,Z538,Z538⟩,⟨(R Z1439 u60 60),Z5436,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2275,Z6378,Z2275,Z2275⟩,⟨Z3434,(R Z7319 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R (R Z7484 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4961,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5774,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6600 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z4166,(R Z7626 u64 64),Z247⟩,⟨Z1139,Z5126,Z1139,Z1139⟩,⟨Z1859,Z6090,Z1859,Z1859⟩,⟨(R u113 Z2921 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4486,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1345,Z5298,Z1345,Z1345⟩,⟨Z2164,Z6262,Z2164,Z2164⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7127 u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z558,(R Z4798 u84 84),Z558,Z558⟩,⟨(R u93 Z1485 93),Z5494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3501,Z7378,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3988 u84 84),Z7515,(R u1 Z92 1)⟩,⟨Z936,Z5002,Z936,Z936⟩,⟨Z1765,(R (R Z5972 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6644,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4234,Z7703,(R u102 Z289 102)⟩,⟨Z1186,Z5186,Z1186,Z1186⟩,⟨(R u102 Z1966 102),Z6134,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z3018,Z6832,Z3018,Z3018⟩⟩,⟨⟨Z478,Z4652,Z478,Z478⟩,⟨Z1369,(R Z5335 u84 84),Z1369,Z1369⟩,⟨Z2198,(R (R Z6306 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7199 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z581,Z4837,Z581,Z581⟩,⟨(R u29 Z1501 29),Z5541,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6494,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3618,(R (R Z7412 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3730,(R (R Z7447 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4906,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5612,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6540,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z159,Z4066,Z7581,Z159⟩,⟨Z997,Z5066,Z997,Z997⟩,⟨Z1825,Z6018,Z1825,Z1825⟩,⟨(R Z2731 u101 101),Z6718,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4312 u84 84),Z7730,(R u103 Z336 103)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5224,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u56 Z2047 56),Z6192,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3080 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z509,(R Z4752 u84 84),Z509,Z509⟩,⟨Z1413,(R Z5397 u84 84),Z1413,Z1413⟩,⟨Z2249,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2249,Z2249⟩,⟨Z3375,Z7266,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z767,(R Z4939 u84 84),Z767,Z767⟩,⟨(R (R Z1629 u16 16) u64 64),Z5710,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6574,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4132,Z7603,(R Z188 u84 84)⟩,⟨(R u93 Z1070 93),Z5096,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z6064,Z1846,Z1846⟩,⟨(R u103 Z2833 103),Z6771,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u24 Z365 24),Z4382,(R Z7802 u64 64),(R u24 Z365 24)⟩,⟨(R u93 Z1293 93),Z5257,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3096 124),(R Z6991 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z543,Z4778,Z543,Z543⟩,⟨Z1445,Z5448,Z1445,Z1445⟩,⟨Z2279,Z6386,Z2279,Z2279⟩,⟨Z3456,Z7330,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z905,Z4972,Z905,Z905⟩,⟨(R Z1735 u38 38),Z5842,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2574,Z6608,Z2574,Z2574⟩⟩,⟨⟨(R Z270 u38 38),Z4188,Z7630,(R Z270 u38 38)⟩,⟨(R Z1144 u88 88),Z5142,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1863,(R Z6098 u64 64),Z1863,Z1863⟩,⟨(R u62 Z2952 62),(R Z6805 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z4515,(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨Z1349,(R Z5314 u84 84),Z1349,Z1349⟩,⟨Z2176,Z6270,Z2176,Z2176⟩,⟨(R (R Z3233 u61 61) u64 64),Z7177,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z562,Z4807,Z562,Z562⟩,⟨(R u93 Z1489 93),Z5510,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6424,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3563,(R (R Z7398 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3996,Z7520,(R u1 Z102 1)⟩,⟨Z959,Z5011,Z959,Z959⟩,⟨Z1789,Z5980,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6656,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4258 u84 84),Z7708,(R u102 Z293 102)⟩,⟨Z1193,(R Z5196 u84 84),Z1193,Z1193⟩,⟨(R u102 Z1970 102),Z6144,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z3024 u60 60),Z6836,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z489,Z4672,Z489,Z489⟩,⟨Z1382,(R Z5342 u84 84),Z1382,Z1382⟩,⟨Z2218,(R (R Z6314 u16 16) u80 80),Z2218,Z2218⟩,⟨Z3320,Z7212,Z3320,Z3320⟩⟩,⟨⟨Z593,Z4849,Z593,Z593⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5566,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2478,Z6502,Z2478,Z2478⟩,⟨Z3633,(R (R Z7416 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R (R Z7453 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4914,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1569 29),Z5642,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z163,Z4082,Z7585,Z163⟩,⟨(R u24 Z1001 24),(R Z5073 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1829,(R Z6026 u64 64),Z1829,Z1829⟩,⟨(R u102 Z2770 102),Z6748,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z343,Z4322,(R Z7740 u64 64),Z343⟩,⟨(R u24 Z1215 24),Z5230,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6200,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u124 Z3084 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z513,Z4758,Z513,Z513⟩,⟨Z1418,(R Z5407 u84 84),Z1418,Z1418⟩,⟨(R Z2263 u60 60),Z6358,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3385,(R (R Z7297 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3852,(R (R Z7472 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4945 u84 84),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1655 u80 80),Z5733,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),Z6584,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4140,(R Z7611 u64 64),(R Z192 u84 84)⟩,⟨(R u93 Z1083 93),Z5103,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z6074,Z1850,Z1850⟩,⟨(R u56 Z2846 56),(R (R Z6780 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z380,Z4422,Z7808,Z380⟩,⟨Z1317,Z5263,Z1317,Z1317⟩,⟨Z2133,Z6242,Z2133,Z2133⟩,⟨(R u124 Z3101 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z547,(R Z4785 u84 84),Z547,Z547⟩,⟨(R u124 Z1452 124),Z5459,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2284 124),Z6394,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3488,Z7351,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7495,(R u65 Z69 65)⟩,⟨Z926,Z4979,Z926,Z926⟩,⟨(R u102 Z1750 102),Z5956,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2578 49),Z6620,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z4196,Z7690,Z281⟩,⟨Z1148,Z5151,Z1148,Z1148⟩,⟨Z1867,(R (R Z6110 u16 16) u80 80),Z1867,Z1867⟩,⟨(R Z2970 u60 60),Z6811,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5321 u84 84),Z1356,Z1356⟩,⟨Z2183,Z6282,Z2183,Z2183⟩,⟨(R Z3258 u111 111),(R (R Z7189 u16 16) u80 80),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z567,Z4815,Z567,Z567⟩,⟨(R u93 Z1493 93),Z5522,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6432,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3581,(R (R Z7403 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4022,Z7533,(R u65 Z116 65)⟩,⟨(R Z983 u84 84),Z5036,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1808 103),Z5992,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),Z6666,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z321,(R Z4266 u84 84),Z7713,Z321⟩,⟨(R Z1198 u88 88),(R Z5202 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6156,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u124 Z3030 124),Z6840,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z496,Z4734,Z496,Z496⟩,⟨Z1394,(R Z5352 u84 84),Z1394,Z1394⟩,⟨Z2230,(R (R Z6322 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3326,Z7225,Z3326,Z3326⟩⟩,⟨⟨Z600,Z4858,Z600,Z600⟩,⟨(R u93 Z1527 93),Z5576,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6510,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3641,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R (R Z7459 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z715,(R Z4921 u84 84),Z715,Z715⟩,⟨(R u93 Z1583 93),Z5658,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z6558,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z167,Z4104,Z7590,Z167⟩,⟨Z1005,(R Z5082 u84 84),Z1005,Z1005⟩,⟨Z1833,Z6038,Z1833,Z1833⟩,⟨(R u56 Z2796 56),Z6754,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z347,Z4348,(R Z7762 u64 64),Z347⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5240,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u103 Z2063 103),Z6208,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3088 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z524,(R Z4768 u84 84),Z524,Z524⟩,⟨Z1425,Z5424,Z1425,Z1425⟩,⟨(R u124 Z2271 124),Z6366,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3422,(R (R Z7301 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3856,(R (R Z7477 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4952,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,Z5746,Z1659,Z1659⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4148,Z7615,(R u1 Z200 1)⟩,⟨(R u24 Z1108 24),Z5114,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1854,Z6082,Z1854,Z1854⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z6785 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4446,(R Z7829 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1327,Z5276,Z1327,Z1327⟩,⟨Z2152,Z6254,Z2152,Z2152⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z554,(R Z4789 u84 84),Z554,Z554⟩,⟨(R u29 Z1473 29),Z5468,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2290,Z6408,Z2290,Z2290⟩,⟨Z3495,(R Z7361 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3980,Z7499,Z88⟩,⟨(R Z931 u84 84),Z4990,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u102 Z1755 102),Z5964,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2589 49),Z6632,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z4226,Z7698,Z285⟩,⟨(R u24 Z1158 24),Z5173,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u102 Z1962 102),Z6118,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z2987 124),Z6816,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z471,Z4572,Z471,Z471⟩,⟨Z1360,(R Z5328 u84 84),Z1360,Z1360⟩,⟨Z2187,(R (R Z6294 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3296 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z574,Z4825,Z574,Z574⟩,⟨(R u93 Z1497 93),Z5532,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u47 (R u45 Z2394 45) 47),Z6440,(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,⟨Z3595,(R (R Z7407 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R Z7551 u64 64),(R u65 Z126 65)⟩,⟨Z988,Z5046,Z988,Z988⟩,⟨Z1815,Z6000,Z1815,Z1815⟩,⟨(R Z2652 u60 60),Z6680,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z328,(R Z4276 u84 84),(R Z7717 u64 64),Z328⟩,⟨(R u24 Z1203 24),Z5209,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2013 103),Z6172,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3035 124),Z6850,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z500,Z4738,Z500,Z500⟩,⟨Z1403,(R Z5363 u84 84),Z1403,Z1403⟩,⟨(R Z2237 u111 111),(R (R Z6330 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3351,Z7245,Z3351,Z3351⟩⟩,⟨⟨Z611,Z4867,Z611,Z611⟩,⟨(R u93 Z1532 93),Z5593,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),Z6520,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3647,(R (R Z7437 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R (R Z7444 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z616 u80 80),Z4897,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1555 29),Z5607,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z139,Z4054,Z7578,Z139⟩,⟨(R u24 Z994 24),Z5060,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1822,Z6012,Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z6710 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4294 u84 84),Z7727,(R u103 Z333 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5217,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),Z6182,(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,⟨Z3044,(R Z6873 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z506,Z4746,Z506,Z506⟩,⟨Z1410,(R Z5376 u84 84),Z1410,Z1410⟩,⟨Z2243,(R (R Z6340 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3359,Z7251,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R (R Z7464 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z722,Z4931,Z722,Z722⟩,⟨(R u93 Z1594 93),Z5688,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z6568 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z180,(R Z4126 u84 84),Z7600,Z180⟩,⟨Z1042,Z5091,Z1042,Z1042⟩,⟨Z1838,Z6050,Z1838,Z1838⟩,⟨(R u103 Z2830 103),(R (R Z6764 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u24 Z359 24),Z4374,(R Z7786 u64 64),(R u24 Z359 24)⟩,⟨(R u93 Z1286 93),Z5248,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2074,Z6224,Z2074,Z2074⟩,⟨(R u124 Z3093 124),Z6962,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z539,Z4773,Z539,Z539⟩,⟨Z1440,Z5438,Z1440,Z1440⟩,⟨(R u124 Z2276 124),Z6380,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3451,Z7324,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z883,Z4965,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5778,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6602,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z4168,Z7627,Z261⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨Z1860,Z6092,Z1860,Z1860⟩,⟨(R u113 Z2939 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4510,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1346,Z5302,Z1346,Z1346⟩,⟨Z2166,Z6264,Z2166,Z2166⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7157 u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z559,Z4799,Z559,Z559⟩,⟨(R u93 Z1486 93),Z5498,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6418,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,(R Z7382 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3990,Z7516,(R u1 Z99 1)⟩,⟨Z941,Z5005,Z941,Z941⟩,⟨(R Z1786 u39 39),Z5974,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),Z6648,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z4250,(R Z7704 u64 64),Z290⟩,⟨Z1187,(R Z5193 u84 84),Z1187,Z1187⟩,⟨(R u102 Z1967 102),Z6136,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z3020 u60 60),Z6833,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z483,Z4654,Z483,Z483⟩,⟨Z1370,(R Z5339 u84 84),Z1370,Z1370⟩,⟨Z2199,(R (R Z6308 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3317,(R (R Z7200 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z585,Z4839,Z585,Z585⟩,⟨(R u29 Z1503 29),Z5544,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2472,Z6496,Z2472,Z2472⟩,⟨Z3619,(R (R Z7413 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3732,(R (R Z7450 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4907,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5616,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z6542,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z160,Z4070,Z7582,Z160⟩,⟨Z998,Z5067,Z998,Z998⟩,⟨Z1826,Z6020,Z1826,Z1826⟩,⟨Z2734,Z6724,Z2734,Z2734⟩⟩,⟨⟨Z340,Z4314,(R Z7731 u64 64),Z340⟩,⟨(R u24 Z1212 24),Z5225,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2048,Z6194,Z2048,Z2048⟩,⟨(R u124 Z3081 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z510,Z4754,Z510,Z510⟩,⟨Z1414,(R Z5398 u84 84),Z1414,Z1414⟩,⟨Z2253,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2253,Z2253⟩,⟨Z3378,Z7280,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R (R Z7468 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),(R Z4940 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1645,Z5711,Z1645,Z1645⟩,⟨(R u49 Z2528 49),Z6576,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z189,Z4134,(R Z7604 u64 64),Z189⟩,⟨(R u93 Z1076 93),Z5097,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z6066,Z1847,Z1847⟩,⟨(R Z2835 u120 120),Z6772,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z366,Z4383,Z7803,Z366⟩,⟨(R u93 Z1299 93),Z5258,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3097 124),(R Z7021 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z544,Z4779,Z544,Z544⟩,⟨(R u124 Z1446 124),Z5449,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2280 124),Z6388,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3458,Z7345,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,Z7490,(R u65 Z66 65)⟩,⟨Z906,Z4973,Z906,Z906⟩,⟨Z1736,Z5846,Z1736,Z1736⟩,⟨Z2575,Z6612,Z2575,Z2575⟩⟩,⟨⟨Z275,(R Z4190 u84 84),(R Z7631 u64 64),Z275⟩,⟨(R Z1145 u88 88),Z5143,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1864,(R Z6100 u64 64),Z1864,Z1864⟩,⟨(R u62 Z2953 62),Z6807,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4516,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R Z5315 u84 84),Z1353,Z1353⟩,⟨Z2177,Z6272,Z2177,Z2177⟩,⟨Z3242,Z7180,Z3242,Z3242⟩⟩,⟨⟨Z563,Z4808,Z563,Z563⟩,⟨(R u93 Z1490 93),Z5515,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6426,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3566,(R (R Z7400 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3998,(R Z7521 u64 64),(R u1 Z103 1)⟩,⟨Z960,Z5014,Z960,Z960⟩,⟨(R Z1791 u39 39),Z5986,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z6658,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,(R Z4260 u84 84),Z7709,Z294⟩,⟨(R Z1195 u88 88),(R Z5197 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6146,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u124 Z3026 124),Z6837,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z491,Z4690,Z491,Z491⟩,⟨Z1383,(R Z5345 u84 84),Z1383,Z1383⟩,⟨Z2219,(R (R Z6316 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3323,Z7216,Z3323,Z3323⟩⟩,⟨⟨Z594,Z4852,Z594,Z594⟩,⟨(R u29 Z1508 29),Z5567,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u111 111),Z6504,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3635,(R (R Z7417 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R (R Z7454 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4915,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1580 93),Z5646,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z164,Z4084,Z7586,Z164⟩,⟨(R u24 Z1002 24),(R Z5075 u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1830,(R Z6028 u64 64),Z1830,Z1830⟩,⟨(R u102 Z2779 102),(R (R Z6749 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 Z344 103),Z4326,Z7742,(R u103 Z344 103)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5234,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6202,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u124 Z3085 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z518,Z4761,Z518,Z518⟩,⟨Z1419,(R Z5411 u84 84),Z1419,Z1419⟩,⟨(R Z2266 u60 60),Z6360,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3408,(R (R Z7298 u16 16) u80 80),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3853,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R Z776 u111 111),(R Z4946 u84 84),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5737,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6586,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4142,Z7612,(R Z193 u84 84)⟩,⟨Z1095,Z5104,Z1095,Z1095⟩,⟨Z1851,Z6076,Z1851,Z1851⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z6782 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z383,Z4426,(R Z7816 u64 64),Z383⟩,⟨Z1321,Z5267,Z1321,Z1321⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨(R u124 Z3102 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z548,(R Z4786 u84 84),Z548,Z548⟩,⟨(R u124 Z1455 124),Z5463,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2285 124),Z6396,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3489,(R Z7352 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,Z7496,(R u65 Z70 65)⟩,⟨Z927,Z4980,Z927,Z927⟩,⟨(R u102 Z1751 102),Z5958,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2579 49),Z6624,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4198,Z7691,(R u102 Z282 102)⟩,⟨(R u24 Z1149 24),Z5152,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1868,(R (R Z6112 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u124 Z2975 124),Z6813,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z455,Z4562,Z455,Z455⟩,⟨Z1357,(R Z5322 u84 84),Z1357,Z1357⟩,⟨Z2184,Z6284,Z2184,Z2184⟩,⟨(R Z3260 u111 111),(R (R Z7191 u16 16) u80 80),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z568,Z4816,Z568,Z568⟩,⟨(R u93 Z1494 93),Z5526,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u47 (R u45 Z2383 45) 47),Z6434,(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,⟨Z3582,(R (R Z7404 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R Z7538 u64 64),(R u65 Z117 65)⟩,⟨(R Z984 u84 84),Z5037,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1809 103),Z5994,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2626,Z6668,Z2626,Z2626⟩⟩,⟨⟨(R Z322 u39 39),(R Z4270 u84 84),Z7714,(R Z322 u39 39)⟩,⟨(R Z1199 u88 88),(R Z5203 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6164,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u124 Z3031 124),Z6842,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z497,(R Z4735 u84 84),Z497,Z497⟩,⟨Z1395,(R Z5353 u84 84),Z1395,Z1395⟩,⟨Z2231,(R (R Z6324 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3328,Z7238,Z3328,Z3328⟩⟩,⟨⟨Z601,Z4861,Z601,Z601⟩,⟨(R u93 Z1528 93),Z5580,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6512,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3642,(R (R Z7434 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),Z4922,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),Z5666,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z6560,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z172,Z4118,Z7593,Z172⟩,⟨(R u24 Z1006 24),(R Z5083 u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1834,(R (R Z6042 u16 16) u80 80),Z1834,Z1834⟩,⟨(R Z2813 u39 39),Z6755,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z353,Z4350,(R Z7767 u64 64),Z353⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5241,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u103 Z2065 103),Z6210,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3089 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z525,Z4769,Z525,Z525⟩,⟨Z1427,Z5425,Z1427,Z1427⟩,⟨Z2272,Z6368,Z2272,Z2272⟩,⟨Z3427,(R (R Z7303 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4955,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5768,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4152,Z7616,(R u65 Z221 65)⟩,⟨(R u24 Z1111 24),Z5116,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1856,Z6084,Z1856,Z1856⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z6786 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4450,(R Z7831 u64 64),(R Z401 u80 80)⟩,⟨Z1328,Z5292,Z1328,Z1328⟩,⟨Z2156,Z6256,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z555,(R Z4792 u84 84),Z555,Z555⟩,⟨(R u29 Z1477 29),Z5472,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6410,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3496,Z7370,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3982,(R Z7500 u64 64),(R u1 Z89 1)⟩,⟨(R Z932 u84 84),Z4991,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u102 Z1756 102),Z5966,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2590 49),Z6636,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4228,Z7700,(R u102 Z286 102)⟩,⟨Z1160,Z5177,Z1160,Z1160⟩,⟨(R u102 Z1963 102),Z6126,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2988 124),(R Z6817 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z472,Z4586,Z472,Z472⟩,⟨Z1362,(R Z5329 u84 84),Z1362,Z1362⟩,⟨Z2188,(R (R Z6296 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u124 Z3297 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z575,Z4828,Z575,Z575⟩,⟨(R u93 Z1498 93),Z5535,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u47 (R u45 Z2395 45) 47),Z6444,(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,⟨Z3613,(R (R Z7408 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,Z7552,(R u65 Z127 65)⟩,⟨(R u24 Z990 24),Z5050,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨(R u124 Z2662 124),(R Z6688 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z329,(R Z4286 u84 84),Z7718,Z329⟩,⟨(R u24 Z1204 24),Z5211,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2022 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3037,(R Z6855 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z501,Z4740,Z501,Z501⟩,⟨Z1406,(R Z5367 u84 84),Z1406,Z1406⟩,⟨(R Z2238 u111 111),(R (R Z6332 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3352,Z7246,Z3352,Z3352⟩⟩,⟨⟨(R Z612 u80 80),Z4884,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1534 93),Z5597,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),Z6524,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3649,(R (R Z7438 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R (R Z7445 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z617 u80 80),Z4904,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1556 29),Z5610,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z141,(R Z4058 u84 84),Z7579,Z141⟩,⟨(R u24 Z995 24),Z5062,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1823,Z6014,Z1823,Z1823⟩,⟨(R u113 Z2714 113),(R Z6712 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,(R Z4296 u84 84),Z7728,Z334⟩,⟨(R u24 Z1209 24),Z5221,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z6184,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨Z3051,(R Z6877 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z507,Z4750,Z507,Z507⟩,⟨Z1411,(R Z5377 u84 84),Z1411,Z1411⟩,⟨Z2246,(R (R Z6342 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3372,Z7257,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R (R Z7465 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u47 Z742 47),Z4932,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u93 Z1595 93),Z5693,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6570,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,(R Z4128 u84 84),Z7601,Z182⟩,⟨(R u29 Z1044 29),Z5092,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1844,Z6058,Z1844,Z1844⟩,⟨Z2831,Z6768,Z2831,Z2831⟩⟩,⟨⟨Z360,Z4378,(R Z7790 u64 64),Z360⟩,⟨(R u93 Z1287 93),Z5252,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6228,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3094 124),Z6983,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z541,Z4774,Z541,Z541⟩,⟨Z1442,Z5442,Z1442,Z1442⟩,⟨Z2277,Z6382,Z2277,Z2277⟩,⟨Z3452,Z7325,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R (R Z7486 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z894,Z4968,Z894,Z894⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6604,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z268,Z4172,Z7628,Z268⟩,⟨(R Z1142 u88 88),Z5138,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1861,Z6094,Z1861,Z1861⟩,⟨Z2942,Z6793,Z2942,Z2942⟩⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨Z1347,Z5306,Z1347,Z1347⟩,⟨Z2171,Z6266,Z2171,Z2171⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7173 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z560,Z4802,Z560,Z560⟩,⟨(R u93 Z1487 93),Z5502,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u111 111),Z6420,(R (R u109 (R Z2328 u101 101) 109) u111 111),(R (R u109 (R Z2328 u101 101) 109) u111 111)⟩,⟨Z3506,(R Z7391 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3991,Z7517,(R u1 Z100 1)⟩,⟨Z945,Z5006,Z945,Z945⟩,⟨(R Z1787 u39 39),Z5976,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),(R Z6650 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4254 u84 84),Z7705,(R u102 Z291 102)⟩,⟨Z1191,(R Z5194 u84 84),Z1191,Z1191⟩,⟨(R u102 Z1968 102),Z6138,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3022 u60 60),Z6834,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z486,Z4656,Z486,Z486⟩,⟨Z1380,(R Z5340 u84 84),Z1380,Z1380⟩,⟨Z2209,(R (R Z6310 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3318,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z586 u16 16),Z4844,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5545,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2473,Z6498,Z2473,Z2473⟩,⟨Z3620,(R (R Z7414 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R (R Z7451 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4910,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5633,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6544,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z161,Z4074,Z7583,Z161⟩,⟨Z999,Z5068,Z999,Z999⟩,⟨Z1827,Z6022,Z1827,Z1827⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6729,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4316,Z7733,(R u103 Z341 103)⟩,⟨(R u24 Z1213 24),Z5228,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u56 Z2049 56),Z6196,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3082 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z511,Z4755,Z511,Z511⟩,⟨Z1415,(R Z5402 u84 84),Z1415,Z1415⟩,⟨Z2255,Z6350,Z2255,Z2255⟩,⟨Z3382,(R Z7291 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3848,(R (R Z7469 u16 16) u80 80),Z35⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4941 u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5712,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6578,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4136,Z7605,(R Z190 u84 84)⟩,⟨(R u93 Z1077 93),Z5101,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z6068,Z1848,Z1848⟩,⟨(R u56 Z2841 56),Z6773,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u24 Z369 24),Z4384,Z7804,(R u24 Z369 24)⟩,⟨Z1304,Z5261,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6238,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3098 124),(R (R Z7038 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z545,Z4783,Z545,Z545⟩,⟨(R u124 Z1449 124),Z5454,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2282 124),Z6390,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3460,Z7346,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,Z7492,(R u65 Z67 65)⟩,⟨Z907,Z4974,Z907,Z907⟩,⟨(R Z1737 u38 38),Z5856,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2576 49),Z6614,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,(R Z4192 u84 84),Z7688,Z276⟩,⟨Z1146,Z5147,Z1146,Z1146⟩,⟨Z1865,Z6106,Z1865,Z1865⟩,⟨(R u62 Z2963 62),Z6808,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4526,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z5316 u84 84),Z1354,Z1354⟩,⟨Z2180,Z6276,Z2180,Z2180⟩,⟨Z3244,Z7181,Z3244,Z3244⟩⟩,⟨⟨Z564,Z4812,Z564,Z564⟩,⟨(R u93 Z1491 93),Z5516,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6428,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3572,(R (R Z7401 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R Z7530 u64 64),(R u1 Z104 1)⟩,⟨Z962,Z5016,Z962,Z962⟩,⟨(R u103 Z1796 103),Z5988,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),Z6660,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,(R Z4262 u84 84),Z7710,Z300⟩,⟨(R Z1196 u88 88),(R Z5198 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6148,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u124 Z3028 124),(R Z6838 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z492,Z4706,Z492,Z492⟩,⟨Z1388,(R Z5347 u84 84),Z1388,Z1388⟩,⟨Z2223,(R (R Z6318 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3324,Z7220,Z3324,Z3324⟩⟩,⟨⟨Z595,Z4853,Z595,Z595⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5571,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6506,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3637,(R (R Z7418 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R (R Z7455 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z696 u13 13) u46 46),Z4916,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨(R u93 Z1581 93),Z5653,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6554,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z165,Z4094,(R Z7587 u64 64),Z165⟩,⟨Z1003,(R Z5078 u84 84),Z1003,Z1003⟩,⟨Z1831,Z6030,Z1831,Z1831⟩,⟨(R (R Z2782 u120 120) u126 126),Z6751,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),Z4342,(R Z7747 u64 64),(R u103 Z345 103)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5236,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6204,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u124 Z3086 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z519,Z4762,Z519,Z519⟩,⟨Z1421,Z5418,Z1421,Z1421⟩,⟨Z2269,Z6362,Z2269,Z2269⟩,⟨Z3413,(R (R Z7299 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R (R Z7474 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4947 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5738,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6588,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z194,Z4144,Z7613,Z194⟩,⟨Z1105,Z5109,Z1105,Z1105⟩,⟨Z1852,Z6078,Z1852,Z1852⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z6783 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z386,Z4430,Z7824,Z386⟩,⟨Z1322,Z5270,Z1322,Z1322⟩,⟨Z2150,Z6250,Z2150,Z2150⟩,⟨(R u124 Z3103 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z550,(R Z4787 u84 84),Z550,Z550⟩,⟨(R u124 Z1458 124),Z5466,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2287 124),(R Z6398 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3491,Z7354,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,Z7497,(R u65 Z71 65)⟩,⟨Z928,Z4981,Z928,Z928⟩,⟨Z1753,Z5960,Z1753,Z1753⟩,⟨(R u49 Z2587 49),(R Z6626 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4202,(R Z7696 u64 64),(R u102 Z283 102)⟩,⟨(R u24 Z1154 24),Z5156,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1869,Z6114,Z1869,Z1869⟩,⟨(R u124 Z2976 124),Z6814,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z459,Z4564,Z459,Z459⟩,⟨Z1358,(R Z5326 u84 84),Z1358,Z1358⟩,⟨Z2185,Z6286,Z2185,Z2185⟩,⟨(R Z3261 u111 111),(R (R Z7192 u16 16) u80 80),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z569,Z4820,Z569,Z569⟩,⟨(R u93 Z1495 93),Z5527,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u47 (R u45 Z2385 45) 47),Z6436,(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,⟨Z3585,(R (R Z7405 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,Z7546,(R u65 Z118 65)⟩,⟨(R Z985 u84 84),Z5041,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1810 103),Z5996,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2628,(R Z6672 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z323 u39 39),(R Z4272 u84 84),Z7715,(R Z323 u39 39)⟩,⟨Z1200,(R Z5207 u84 84),Z1200,Z1200⟩,⟨(R u103 Z2009 103),(R Z6168 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z3032 124),(R Z6847 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z498,Z4736,Z498,Z498⟩,⟨Z1396,(R Z5357 u84 84),Z1396,Z1396⟩,⟨Z2235,(R (R Z6326 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3337,Z7240,Z3337,Z3337⟩⟩,⟨⟨Z605,Z4862,Z605,Z605⟩,⟨(R u93 Z1529 93),Z5587,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),Z6516,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3644,(R (R Z7435 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R (R Z7461 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z719 u80 80),Z4923,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),Z5667,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6562,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z174,Z4120,(R Z7596 u64 64),Z174⟩,⟨(R u24 Z1007 24),(R Z5087 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1835,(R (R Z6044 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u103 Z2827 103),Z6756,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z354,Z4352,Z7770,Z354⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5242,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u102 Z2067 102),Z6212,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3090 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z531,Z4770,Z531,Z531⟩,⟨Z1430,Z5426,Z1430,Z1430⟩,⟨Z2273,Z6374,Z2273,Z2273⟩,⟨Z3430,(R (R Z7305 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R (R Z7481 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4959,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5769,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4162,(R Z7617 u64 64),(R u65 Z232 65)⟩,⟨Z1114,Z5117,Z1114,Z1114⟩,⟨Z1857,Z6086,Z1857,Z1857⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z6787 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4452,Z7833,(R Z402 u88 88)⟩,⟨Z1330,Z5293,Z1330,Z1330⟩,⟨(R (R Z2158 u41 41) u46 46),Z6258,(R (R Z2158 u41 41) u46 46),(R (R Z2158 u41 41) u46 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7094 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,(R Z4793 u84 84),Z556,Z556⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5489,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2316 109),Z6412,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3498,Z7371,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3984,Z7512,(R u1 Z90 1)⟩,⟨(R Z933 u84 84),Z4997,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u102 Z1757 102),Z5968,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2591 49),Z6638,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,Z4230,Z7701,Z287⟩,⟨Z1161,Z5178,Z1161,Z1161⟩,⟨(R u102 Z1964 102),Z6130,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2997 u126 126),Z6829,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z475,Z4588,Z475,Z475⟩,⟨Z1365,(R Z5330 u84 84),Z1365,Z1365⟩,⟨Z2189,(R (R Z6298 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3300,(R (R Z7196 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z579,Z4831,Z579,Z579⟩,⟨(R u93 Z1499 93),Z5536,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u47 (R u45 Z2398 45) 47),(R Z6446 u64 64),(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,⟨Z3614,(R (R Z7409 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R Z7560 u64 64),(R u65 Z128 65)⟩,⟨Z991,(R Z5057 u84 84),Z991,Z991⟩,⟨Z1819,Z6004,Z1819,Z1819⟩,⟨(R u124 Z2668 124),Z6692,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4288 u84 84),Z7719,(R u103 Z330 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5212,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R Z6176 u16 16) u80 80),(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨Z3038,Z6857,Z3038,Z3038⟩⟩,⟨⟨Z503,Z4741,Z503,Z503⟩,⟨Z1407,(R Z5368 u84 84),Z1407,Z1407⟩,⟨(R Z2240 u111 111),(R (R Z6334 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3353,(R Z7247 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z613 u80 80),Z4888,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1552 u126 126),Z5598,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2497 49),Z6528,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3651,(R (R Z7440 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R (R Z7446 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4905 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z5611,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6538,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z158,Z4062,Z7580,Z158⟩,⟨(R u24 Z996 24),Z5063,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1824,Z6016,Z1824,Z1824⟩,⟨(R u113 Z2720 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4310 u84 84),(R Z7729 u64 64),(R u103 Z335 103)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5222,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2030,Z6190,Z2030,Z2030⟩,⟨(R u124 Z3079 124),(R Z6882 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z508,Z4751,Z508,Z508⟩,⟨Z1412,(R Z5381 u84 84),Z1412,Z1412⟩,⟨Z2247,(R (R Z6344 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3373,Z7265,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7466 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4936,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1606,Z5701,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6572,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z185,Z4130,Z7602,Z185⟩,⟨Z1065,Z5095,Z1065,Z1065⟩,⟨Z1845,Z6062,Z1845,Z1845⟩,⟨(R u103 Z2832 103),Z6769,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 Z363 24),Z4381,(R Z7795 u64 64),(R u24 Z363 24)⟩,⟨(R u93 Z1292 93),Z5253,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R Z6230 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3095 124),Z6989,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z542,Z4777,Z542,Z542⟩,⟨(R u124 Z1443 124),Z5444,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2278 124),Z6384,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3454,Z7328,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z904,Z4969,Z904,Z904⟩,⟨(R Z1734 u38 38),Z5838,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2558 113),Z6606,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4186,(R Z7629 u64 64),(R Z269 u38 38)⟩,⟨(R Z1143 u88 88),Z5141,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1862,Z6096,Z1862,Z1862⟩,⟨Z2946,Z6795,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4513,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,(R Z5313 u84 84),Z1348,Z1348⟩,⟨Z2175,Z6268,Z2175,Z2175⟩,⟨Z3211,Z7175,Z3211,Z3211⟩⟩,⟨⟨Z561,Z4803,Z561,Z561⟩,⟨(R u93 Z1488 93),Z5509,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6422,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3517,(R Z7394 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3994,Z7519,(R u1 Z101 1)⟩,⟨Z957,Z5007,Z957,Z957⟩,⟨(R Z1788 u39 39),Z5978,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6652 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4256 u84 84),Z7706,(R u102 Z292 102)⟩,⟨Z1192,(R Z5195 u84 84),Z1192,Z1192⟩,⟨(R u102 Z1969 102),Z6142,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z3023 u60 60),Z6835,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z488,Z4670,Z488,Z488⟩,⟨Z1381,(R Z5341 u84 84),Z1381,Z1381⟩,⟨Z2217,(R (R Z6312 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3319,Z7202,Z3319,Z3319⟩⟩,⟨⟨(R Z588 u16 16),Z4848,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1506 29),Z5546,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,Z6500,Z2475,Z2475⟩,⟨Z3632,(R (R Z7415 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z671,Z4911,Z671,Z671⟩,⟨(R u29 Z1568 29),Z5638,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6546,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z162,Z4078,Z7584,Z162⟩,⟨(R u24 Z1000 24),Z5072,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1828,Z6024,Z1828,Z1828⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z6733 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u103 Z342 103),Z4318,Z7735,(R u103 Z342 103)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5229,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u56 Z2050 56),Z6198,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3083 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z512,Z4757,Z512,Z512⟩,⟨Z1416,(R Z5403 u84 84),Z1416,Z1416⟩,⟨Z2260,Z6352,Z2260,Z2260⟩,⟨Z3384,(R (R Z7296 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R (R Z7470 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4942 u84 84),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1654 u88 88),Z5716,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2530 49),Z6580,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4138,Z7610,(R Z191 u84 84)⟩,⟨(R u93 Z1082 93),Z5102,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,Z6070,Z1849,Z1849⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z6779 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u24 Z372 24),Z4402,(R Z7807 u64 64),(R u24 Z372 24)⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6240,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3099 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z546,(R Z4784 u84 84),Z546,Z546⟩,⟨Z1451,Z5458,Z1451,Z1451⟩,⟨Z2283,Z6392,Z2283,Z2283⟩,⟨Z3462,Z7349,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,Z7494,(R u65 Z68 65)⟩,⟨Z908,Z4978,Z908,Z908⟩,⟨(R u102 Z1749 102),Z5954,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2577 49),Z6616,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4194,Z7689,(R u102 Z277 102)⟩,⟨(R Z1147 u88 88),Z5150,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1866,Z6108,Z1866,Z1866⟩,⟨(R u62 Z2965 62),Z6810,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5317 u84 84),Z1355,Z1355⟩,⟨Z2182,Z6278,Z2182,Z2182⟩,⟨Z3246,(R (R Z7188 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z565,Z4813,Z565,Z565⟩,⟨(R u93 Z1492 93),Z5520,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6430,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3574,(R (R Z7402 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4012,Z7532,(R u65 Z115 65)⟩,⟨Z979,Z5020,Z979,Z979⟩,⟨(R u103 Z1798 103),Z5990,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2616 113),Z6664,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z308,(R Z4265 u84 84),(R Z7711 u64 64),Z308⟩,⟨(R Z1197 u88 88),(R Z5201 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6154,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u124 Z3029 124),Z6839,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z495,Z4733,Z495,Z495⟩,⟨Z1391,(R Z5351 u84 84),Z1391,Z1391⟩,⟨Z2224,(R (R Z6320 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3325,Z7224,Z3325,Z3325⟩⟩,⟨⟨Z599,Z4854,Z599,Z599⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5572,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6508,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3639,(R (R Z7421 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R (R Z7458 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z714,Z4920,Z714,Z714⟩,⟨(R u93 Z1582 93),Z5657,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6556,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z166,Z4098,Z7588,Z166⟩,⟨Z1004,(R Z5081 u84 84),Z1004,Z1004⟩,⟨Z1832,Z6034,Z1832,Z1832⟩,⟨Z2787,Z6753,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z346 103),Z4346,(R Z7753 u64 64),(R u103 Z346 103)⟩,⟨(R u24 Z1218 24),Z5237,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 Z2061 103),Z6206,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3087 124),(R (R Z6939 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z522,Z4767,Z522,Z522⟩,⟨Z1424,Z5420,Z1424,Z1424⟩,⟨Z2270,Z6364,Z2270,Z2270⟩,⟨Z3417,(R (R Z7300 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3855,(R (R Z7475 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4951 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5742,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z6590,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4146,Z7614,(R u1 Z195 1)⟩,⟨(R u24 Z1107 24),Z5110,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1853,Z6080,Z1853,Z1853⟩,⟨(R u56 Z2852 56),(R (R Z6784 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z392,Z4442,(R Z7826 u64 64),Z392⟩,⟨Z1323,Z5272,Z1323,Z1323⟩,⟨Z2151,Z6252,Z2151,Z2151⟩,⟨(R u124 Z3104 124),(R (R Z7075 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z551,(R Z4788 u84 84),Z551,Z551⟩,⟨(R Z1460 u84 84),Z5467,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u124 Z2288 124),Z6406,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3493,Z7356,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,Z3978,Z7498,Z87⟩,⟨(R Z930 u84 84),Z4986,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1754,Z5962,Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6630,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z284,Z4216,Z7697,Z284⟩,⟨(R u24 Z1155 24),Z5172,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u102 Z1961 102),Z6116,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u124 Z2986 124),Z6815,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z460,Z4568,Z460,Z460⟩,⟨Z1359,(R Z5327 u84 84),Z1359,Z1359⟩,⟨Z2186,Z6288,Z2186,Z2186⟩,⟨(R Z3263 u111 111),(R (R Z7193 u16 16) u80 80),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z573,Z4821,Z573,Z573⟩,⟨(R u93 Z1496 93),Z5531,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u47 (R u45 Z2386 45) 47),Z6438,(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,⟨Z3589,(R (R Z7406 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4028,Z7547,(R u65 Z125 65)⟩,⟨(R Z986 u84 84),Z5042,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1811,Z5998,Z1811,Z1811⟩,⟨(R u56 Z2647 56),Z6676,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4274 u84 84),Z7716,(R Z326 u39 39)⟩,⟨(R u24 Z1202 24),Z5208,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2010 103),Z6170,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3033 124),Z6848,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z499,Z4737,Z499,Z499⟩,⟨Z1400,(R Z5358 u84 84),Z1400,Z1400⟩,⟨(R Z2236 u111 111),(R (R Z6328 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3339,Z7241,Z3339,Z3339⟩⟩,⟨⟨Z606,Z4863,Z606,Z606⟩,⟨(R u93 Z1531 93),Z5588,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z6518,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3645,(R (R Z7436 u16 16) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,(R (R Z7462 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z720 u80 80),Z4926,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),Z5671,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6564,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z176,Z4122,Z7597,Z176⟩,⟨(R u24 Z1008 24),Z5088,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1836,Z6046,Z1836,Z1836⟩,⟨Z2828,Z6757,Z2828,Z2828⟩⟩,⟨⟨(R u24 Z356 24),Z4366,(R Z7775 u64 64),(R u24 Z356 24)⟩,⟨(R u29 Z1255 29),Z5246,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z2069 102),Z6216,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z3091 124),Z6951,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z536,Z4771,Z536,Z536⟩,⟨(R Z1437 u60 60),Z5430,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 Z2274 124),Z6376,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3433,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4960,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5773,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6598 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4164,Z7618,(R Z244 u101 101)⟩,⟨Z1128,Z5122,Z1128,Z1128⟩,⟨Z1858,Z6088,Z1858,Z1858⟩,⟨(R u49 Z2895 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4466,(R Z7847 u64 64),(R (R Z403 u80 80) u88 88)⟩,⟨Z1335,Z5297,Z1335,Z1335⟩,⟨(R (R Z2159 u41 41) u46 46),Z6260,(R (R Z2159 u41 41) u46 46),(R (R Z2159 u41 41) u46 46)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7125,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z557,(R Z4794 u84 84),Z557,Z557⟩,⟨(R u93 Z1484 93),Z5493,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3500,(R Z7376 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u84 84),Z7513,(R u1 Z91 1)⟩,⟨Z934,Z5001,Z934,Z934⟩,⟨Z1762,(R (R Z5970 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z6640,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4232,Z7702,(R u102 Z288 102)⟩,⟨Z1167,Z5182,Z1167,Z1167⟩,⟨(R u102 Z1965 102),Z6132,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2999,Z6831,Z2999,Z2999⟩⟩,⟨⟨Z476,Z4650,Z476,Z476⟩,⟨Z1368,(R Z5334 u84 84),Z1368,Z1368⟩,⟨Z2197,(R (R Z6300 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z3309 124),(R (R Z7198 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z580,Z4833,Z580,Z580⟩,⟨Z1500,Z5537,Z1500,Z1500⟩,⟨Z2435,(R Z6448 u64 64),Z2435,Z2435⟩,⟨Z3615,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R Z7563 u64 64),(R u65 Z129 65)⟩,⟨Z992,Z5058,Z992,Z992⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6700 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z331,(R Z4290 u84 84),(R Z7722 u64 64),Z331⟩,⟨(R u24 Z1206 24),Z5215,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),Z6178,(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨Z3042,(R Z6862 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z504,Z4744,Z504,Z504⟩,⟨Z1408,(R Z5372 u84 84),Z1408,Z1408⟩,⟨(R Z2241 u111 111),(R (R Z6336 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3355,Z7248,Z3355,Z3355⟩⟩,⟨⟨(R Z614 u80 80),Z4889,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1553,Z5601,Z1553,Z1553⟩,⟨(R u49 Z2498 49),(R Z6530 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3656,(R (R Z7442 u16 16) u80 80),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31948 ok31948)
