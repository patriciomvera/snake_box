import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s24378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008918479804039244) (lf 57349) (lf 57349)) (node (lf 12282405043) (lf 7896107283534492270646) (lf 12282405043) (lf 12282405043)) (node (lf 1728667) (lf 129752774836272) (lf 1728667) (lf 1728667)) (lf 1153061709118554302)) (node (node (lf 1234013787166769171) (lf 774706002561171486) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 8389140541) (lf 138554572243022) (lf 8389140541) (lf 8389140541)) (node (lf 15638241445) (lf 1130537662727225452) (lf 15638241445) (lf 15638241445)) (lf 3440955)) (node (node (lf 1279055281468375052) (lf 7896017203845363302440) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 98531217821732469624815622) (lf 138004279394316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 1071984262045827080) (lf 139104127639725) (lf 139104127639725)) (lf 878297595318222876)) (node (node (lf 26940786663433) (lf 1008900880974069804) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135043605) (lf 1130511268676403222) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 1153040263003439142) (lf 139104664461525) (lf 139104664461525)) (lf 954870334929666092))) (node (node (node (lf 1204363) (lf 1144037461594194016) (lf 1204363) (lf 1204363)) (node (lf 1098981675319574692) (lf 8265042170506912530496) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794655) (lf 1062957274601717828) (lf 794655) (lf 794655)) (lf 9482770506746634698944)) (node (node (lf 117108525670533) (lf 7822239229252087496734) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592311) (lf 10401988616) (lf 4362592311) (lf 4362592311)) (node (lf 7986798663) (lf 107756703039496) (lf 7986798663) (lf 7986798663)) (lf 3342663)) (node (node (lf 1368227) (lf 7896107275837910876200) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 137999849668622) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291503) (lf 140751984590862) (lf 69826438291503) (lf 69826438291503)) (lf 900806791724818462)) (node (node (lf 11342758052) (lf 1080963977804431406) (lf 11342758052) (lf 11342758052)) (node (lf 8117540287063797563540) (lf 1130494776941264932) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 1108015258624950320) (lf 16577880247) (lf 16577880247)) (lf 900815587818102830))) (node (node (node (lf 13221666949) (lf 7527046286976412385308) (lf 13221666949) (lf 13221666949)) (node (lf 9076653868811560468630) (lf 9371954901322555981888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827427) (lf 1071965573368102982) (lf 827427) (lf 827427)) (lf 3195149)) (node (node (lf 47830836371475) (lf 954849988058923038) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187619047702576) (lf 118757658394632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1621353597059760168) (lf 1044925280483049480) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3211625)) (node (node (lf 125906229502117) (lf 9371954888128416448552) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053954476615417994) (lf 17181138958) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 141303419363565) (lf 7969876227838769135638) (lf 141303419363565) (lf 141303419363565)) (lf 819747494782369827)) (node (node (lf 59926403915789) (lf 1080987067548958766) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211661586583) (lf 1107975678689460260) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001689) (lf 9076770970644182138950) (lf 17249001689) (lf 17249001689)) (lf 954870335466537012))) (node (node (node (lf 108862792450183) (lf 131951864954908) (lf 108862792450183) (lf 108862792450183)) (node (lf 1548443) (lf 1080980472492359756) (lf 1548443) (lf 1548443)) (node (lf 1990851) (lf 1130538760896692312) (lf 1990851) (lf 1990851)) (lf 3260709)) (node (node (lf 5972877333) (lf 6641602578033813061672) (lf 5972877333) (lf 5972877333)) (node (lf 97926681115943859833552900) (lf 85222083428364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8855486620552901755048) (lf 891820483057057800) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3252619)) (node (node (lf 127004935774343) (lf 7896026213243641315372) (lf 127004935774343) (lf 127004935774343)) (node (lf 1974477) (lf 1130531059751780372) (lf 1974477) (lf 1974477)) (node (lf 2007157) (lf 7969885242734605287460) (lf 2007157) (lf 2007157)) (lf 131954482937896)) (node (node (lf 131403384971431) (lf 1080976072835170356) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510288969) (lf 1071947981182058534) (lf 6510288969) (lf 6510288969)) (lf 2072701) (lf 963875884313002048)))) (node (node (node (node (lf 286727) (lf 117660831105102) (lf 286727) (lf 286727)) (node (lf 16308953267) (lf 7896125297933001785398) (lf 16308953267) (lf 16308953267)) (node (lf 15101305045) (lf 134150821412912) (lf 15101305045) (lf 15101305045)) (lf 141304359002337)) (node (node (lf 14161207443) (lf 9371720695450234617886) (lf 14161207443) (lf 14161207443)) (node (lf 4094009373) (lf 9298167936022699835476) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 1099009161364930670) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 1302685) (lf 7084369471799921393704) (lf 1302685) (lf 1302685)) (node (lf 1035937878814244998) (lf 138004682096652) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104396091565) (lf 140753863868424) (lf 139104396091565) (lf 139104396091565)) (lf 900827138327379996)) (node (node (lf 57727112241161) (lf 8265105209906579554348) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307530437) (lf 1130522263792844822) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298262528114529304756) (lf 891820483057057840) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 131952938418211))) (node (node (node (lf 7158066364012550996100) (lf 139654084190334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098981675319459988) (lf 1080976073640476736) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1040463) (lf 1098986071620747332) (lf 1040463) (lf 1040463)) (lf 3219847)) (node (node (lf 954848892909928580) (lf 864777995108745246) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8523341871) (lf 85222217662472) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 675621309442588680) (lf 16577798375) (lf 16577798375)) (lf 3424597)) (node (node (lf 29140078370853) (lf 8265060171711282511912) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 138001863180302) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203907735783) (lf 7969669061156398088212) (lf 140203907735783) (lf 140203907735783)) (lf 1008895937332641822)) (node (node (lf 15570641062) (lf 900815588220796974) (lf 15570641062) (lf 15570641062)) (node (lf 9003002018649834291348) (lf 1130511269615927332) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 9002902928456405270596) (lf 16577781975) (lf 16577781975)) (lf 1008913530592428078))) (node (node (node (lf 1006706695) (lf 1080959578549895196) (lf 1006706695) (lf 1006706695)) (node (lf 4362526761) (lf 1008916274136858696) (lf 4362526761) (lf 4362526761)) (node (lf 1892581) (lf 1107994370387132486) (lf 1892581) (lf 1892581)) (lf 3293455)) (node (node (lf 118209782145171) (lf 1144001175227056158) (lf 118209782145171) (lf 118209782145171)) (node (lf 565315) (lf 129752774836232) (lf 565315) (lf 565315)) (node (lf 1621353596925313064) (lf 882796790993436680) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3342697)) (node (node (lf 8412526037914533249156) (lf 7379481350381815316524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 182524098150412) (lf 738675560972320788) (lf 182524098150412) (lf 182524098150412)) (node (lf 17248952559) (lf 9076861016248450646038) (lf 17248952559) (lf 17248952559)) (lf 900812295390167080)) (node (node (lf 129753983303844) (lf 7896026217641687826484) (lf 129753983303844) (lf 129753983303844)) (node (lf 1108004270019068054) (lf 91269867372582) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443580633) (lf 9076861042636729712710) (lf 16443580633) (lf 16443580633)) (lf 131953476263988))) (node (node (node (lf 111062084173963) (lf 1080981568782778396) (lf 111062084173963) (lf 111062084173963)) (node (lf 1564827) (lf 9298167931624653324364) (lf 1564827) (lf 1564827)) (node (lf 7315726437) (lf 1130533264412213352) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 172041) (lf 8264916056523206393896) (lf 172041) (lf 172041)) (node (lf 117111747289221) (lf 90170355646476) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726091) (lf 140750642249736) (lf 15906726091) (lf 15906726091)) (lf 3449251)) (node (node (lf 127005875298439) (lf 1080969475228434476) (lf 127005875298439) (lf 127005875298439)) (node (lf 1974497) (lf 1130534358286712852) (lf 1974497) (lf 1974497)) (node (lf 13724904574675183108148) (lf 9076861023945032040484) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 783720897659125804)) (node (node (lf 130854635823274) (lf 7896161325630509187124) (lf 130854635823274) (lf 130854635823274)) (node (lf 15101272279) (lf 1107976778201088038) (lf 15101272279) (lf 15101272279)) (lf 141304224719085) (lf 1135012670153392192)))) (node (node (node (node (lf 1138821) (lf 963886881576763476) (lf 1138821) (lf 1138821)) (node (lf 7852171301) (lf 1008906378532208694) (lf 7852171301) (lf 7852171301)) (node (lf 16980353237) (lf 17181138992) (lf 16980353237) (lf 16980353237)) (lf 17249067201)) (node (node (lf 29139004465171) (lf 9371729702649489375262) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559213) (lf 9298167937122211463254) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 140754334629998) (lf 1892455) (lf 1892455)) (lf 3227973)) (node (node (lf 1843359) (lf 8264961092519480180776) (lf 1843359) (lf 1843359)) (node (lf 48933166964805) (lf 138005219033100) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127393965) (lf 1062968266563715084) (lf 139104127393965) (lf 139104127393965)) (lf 131952335355932)) (node (node (lf 2751766537) (lf 9371954890327439704108) (lf 2751766537) (lf 2751766537)) (node (lf 121510599237781) (lf 1130533258909286422) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975162423) (lf 972886377069330480) (lf 69826975162423) (lf 69826975162423)) (lf 1144008874291871788))) (node (node (node (lf 2483101701) (lf 8264852999531353325596) (lf 2483101701) (lf 2483101701)) (node (lf 7986405399) (lf 1144019866924728384) (lf 7986405399) (lf 7986405399)) (node (lf 23623114840) (lf 140750642962500) (lf 23623114840) (lf 23623114840)) (lf 3514795)) (node (node (lf 954862087519248516) (lf 9371810767442782191646) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 17114341567) (lf 91269867290632) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 140747420631048) (lf 16040911047) (lf 16040911047)) (lf 3408225)) (node (node (lf 88255274414894044026257412) (lf 131952670261288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906183) (lf 138004279394318) (lf 128107668906183) (lf 128107668906183)) (node (lf 140203773452463) (lf 1153029266679037972) (lf 140203773452463) (lf 140203773452463)) (lf 1144021518340046878)) (node (node (lf 11611234443) (lf 1080973873409228846) (lf 11611234443) (lf 11611234443)) (node (lf 7986667591) (lf 1130522264732368932) (lf 7986667591) (lf 7986667591)) (node (lf 140204310421687) (lf 9002983993249698086980) (lf 140204310421687) (lf 140204310421687)) (lf 1135014320159031342))) (node (node (node (lf 2617368583) (lf 8264961085922410414108) (lf 2617368583) (lf 2617368583)) (node (lf 532533) (lf 9371900862525073948744) (lf 532533) (lf 532533)) (node (lf 1876131) (lf 1044953871208480856) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 118209782145159) (lf 1080981568916996126) (lf 118209782145159) (lf 118209782145159)) (node (lf 1663171) (lf 134150821412872) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 140748628738056) (lf 16175145189) (lf 16175145189)) (lf 3285391)) (node (node (lf 88859811084653856798556166) (lf 8264925065921484406828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738501) (lf 85222083657748) (lf 14832738501) (lf 14832738501)) (node (lf 17248952553) (lf 1153012775078117412) (lf 17248952553) (lf 17248952553)) (lf 92369916117032)) (node (node (lf 1433647) (lf 1080969475765305396) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 891803996086911014) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753999134936) (lf 1153051261475323992) (lf 140753999134936) (lf 140753999134936)) (lf 900827140072210486))) (node (node (node (lf 9887797112474035109892) (lf 6346436652957855711262) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 2056371) (lf 131955623100494) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 1130537662458789992) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 1261056275651919880) (lf 7084333443002902364200) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8412634141899923931268) (lf 10402267148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234301610) (lf 1071965570347876360) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391869)) (node (node (lf 8486322021408760414342) (lf 1080973873275011116) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295916691) (lf 140747891441684) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 1044926379994775590) (lf 16443662517) (lf 16443662517)) (lf 819749701120606252)) (node (node (lf 35737416622125) (lf 1080981570393391156) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368585) (lf 107762541953072) (lf 14564368585) (lf 14564368585)) (lf 9445872513899808129212) (lf 963880284506996808)))) (node (node (node (node (lf 1138823) (lf 131955758227542) (lf 1138823) (lf 1138823)) (node (lf 103915996881045) (lf 8265105215404137693238) (lf 103915996881045) (lf 103915996881045)) (node (lf 9298167940976408625308) (lf 972885282054144068) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17249050817)) (node (node (lf 46732801187861) (lf 1080962877219045406) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 1144046261780856928) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 107756703023112) (lf 7047274535) (lf 7047274535)) (lf 3162439)) (node (node (lf 123158188507292) (lf 8265006128515753967656) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933166964745) (lf 85222217662478) (lf 48933166964745) (lf 48933166964745)) (node (lf 9298240007368015970476) (lf 140748628738062) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 774708756708950046)) (node (node (lf 7046832169) (lf 7822230230848925761582) (lf 7046832169) (lf 7046832169)) (node (lf 134705007206597) (lf 1130538756467507222) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798700558169410289718) (lf 1062968266563715120) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 864786796906020910))) (node (node (node (lf 2483200005) (lf 7379454319987958022172) (lf 2483200005) (lf 2483200005)) (node (lf 1107989974220161190) (lf 8265105220901695832128) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843417) (lf 1044943975603830854) (lf 1843417) (lf 1843417)) (lf 3227913)) (node (node (lf 3691241495) (lf 7896125284738862252062) (lf 3691241495) (lf 3691241495)) (node (lf 12819226783) (lf 107762541953032) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 140747554865160) (lf 15503777959) (lf 15503777959)) (lf 3162467)) (node (node (lf 99517145063557) (lf 1080981569588084776) (lf 99517145063557) (lf 99517145063557)) (node (lf 15638143177) (lf 138004682096654) (lf 15638143177) (lf 15638143177)) (node (lf 1144046262788374702) (lf 1153040261795479572) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 783718705078321192)) (node (node (lf 1417261) (lf 131953072914478) (lf 1417261) (lf 1417261)) (node (lf 135804250415303) (lf 1130533259848810532) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001717) (lf 9076861041537218084932) (lf 17249001717) (lf 17249001717)) (lf 918841538447507508))) (node (node (node (lf 4765048839) (lf 1080969474154692636) (lf 4765048839) (lf 4765048839)) (node (lf 1414164371881738282) (lf 9371954905720602493000) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1892515) (lf 1071975468972752984) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 963870385950048390) (lf 1135039058096914462) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943860034904130) (lf 17181138952) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16175145161) (lf 127550328537096) (lf 16175145161) (lf 16175145161)) (lf 3277173)) (node (node (lf 96218610196615) (lf 7822230229749414133804) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197523471) (lf 1130512368053829652) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577896691) (lf 140748494602276) (lf 16577896691) (lf 16577896691)) (lf 1008898686447255592)) (node (node (lf 25841409253391) (lf 1080973873811882036) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973401673) (lf 1044926383417786406) (lf 5973401673) (lf 5973401673)) (node (lf 2072827) (lf 9076870070726705397868) (lf 2072827) (lf 2072827)) (lf 1135007172595253302))) (node (node (node (lf 43433863667727) (lf 1080956280149180446) (lf 43433863667727) (lf 43433863667727)) (node (lf 9224227824150015983770) (lf 1144031961552699470) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 140754334580840) (lf 6778560549) (lf 6778560549)) (lf 3211569)) (node (node (lf 1269899) (lf 8264925063722461151272) (lf 1269899) (lf 1269899)) (node (lf 47834058006599) (lf 138001997414412) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429720636300764741676) (lf 1071975465952673800) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3539325)) (node (node (lf 2751782949) (lf 1080976072298299436) (lf 2751782949) (lf 2751782949)) (node (lf 1744981) (lf 747682760361295894) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 7969876236634862157862) (lf 16980549813) (lf 16980549813)) (lf 918828892922937388)) (node (node (lf 1369129474381430828) (lf 9371954894725486215220) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 2056413) (lf 118757658394672) (lf 2056413) (lf 2056413)) (lf 141304358953199) (lf 1135017070347386952))))) (node (node (node (node (node (lf 155653) (lf 131955087138892) (lf 155653) (lf 155653)) (node (lf 12148170899) (lf 8265042165009354391606) (lf 12148170899) (lf 12148170899)) (node (lf 2056395) (lf 138004547862576) (lf 2056395) (lf 2056395)) (lf 1148555360443678910)) (node (node (lf 10134659219) (lf 7895981169550786134046) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 139654083887182) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 1108015261108060268) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 990895282651873428) (lf 8264952085320225423400) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821735768159698950) (lf 129752774836236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 140753058463752) (lf 139104396091621) (lf 139104396091621)) (lf 810737553593761820)) (node (node (lf 57727649128487) (lf 131952938696748) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531272257522401300) (lf 891797948437413910) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 139104664461493) (lf 1153049059096592422) (lf 139104664461493) (lf 139104664461493)) (lf 963864889196724268))) (node (node (node (lf 1597579) (lf 138554572242979) (lf 1597579) (lf 1597579)) (node (lf 1098981675319574676) (lf 1080973874617188416) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 712783) (lf 1130533261996294212) (lf 712783) (lf 712783)) (lf 3162371)) (node (node (lf 117110136348821) (lf 8264961087021922041886) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592303) (lf 16844439560) (lf 4362592303) (lf 4362592303)) (node (lf 7986798631) (lf 118753161494536) (lf 7986798631) (lf 7986798631)) (lf 3457353)) (node (node (lf 1400995) (lf 1080973873006575656) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 10402267150) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438094895) (lf 1108015258624950286) (lf 69826438094895) (lf 69826438094895)) (lf 900827138461597726)) (node (node (lf 127554691580068) (lf 8265006131814288850990) (lf 127554691580068) (lf 127554691580068)) (node (lf 9003002018649834406036) (lf 90170355744804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 140753461166128) (lf 17114783975) (lf 17114783975)) (lf 900827139535339566))) (node (node (node (lf 13221798021) (lf 8264916049926136627228) (lf 13221798021) (lf 13221798021)) (node (lf 4362526773) (lf 1135039060378615872) (lf 4362526773) (lf 4362526773)) (node (lf 843843) (lf 1130534361642156102) (lf 843843) (lf 843843)) (lf 3244301)) (node (node (lf 47832447049751) (lf 963857187447881758) (lf 47832447049751) (lf 47832447049751)) (node (lf 17248559295) (lf 138003205521416) (lf 17248559295) (lf 17248559295)) (node (lf 13282128667113555558440) (lf 1098968476816801800) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3228009)) (node (node (lf 125906229436549) (lf 1135039058768003112) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 17181925390) (lf 1679437) (lf 1679437)) (node (lf 16175194349) (lf 7969885235038023893014) (lf 16175194349) (lf 16175194349)) (lf 819747502097350696)) (node (node (lf 90671650296583557193433100) (lf 9298167915131978907694) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 135804116066455) (lf 1130538757407031332) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798361) (lf 1153040265150922822) (lf 16577798361) (lf 16577798361)) (lf 963869287243235380))) (node (node (node (lf 4899282953) (lf 1144000075715428380) (lf 4899282953) (lf 4899282953)) (node (lf 2056381) (lf 8265105227498765598796) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 140751985139800) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 188425) (lf 7379472340983537303592) (lf 188425) (lf 188425)) (node (lf 117111747322053) (lf 137998641561612) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 972885277557686280) (lf 1925227) (lf 1925227)) (lf 3277175)) (node (node (lf 100617059360903) (lf 8264961094718503436332) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079625) (lf 1062934734143586324) (lf 16175079625) (lf 16175079625)) (node (lf 68727329169461) (lf 8707836070477622345764) (lf 68727329169461) (lf 68727329169461)) (lf 1134999476013858856)) (node (node (lf 104465350082726) (lf 1008905279020580916) (lf 104465350082726) (lf 104465350082726)) (node (lf 123709622509781) (lf 1130534359494672422) (lf 123709622509781) (lf 123709622509781)) (lf 208915598835772) (lf 1008913531800387648)))) (node (node (node (node (lf 548871) (lf 123158389325902) (lf 548871) (lf 548871)) (node (lf 16308920467) (lf 8265060179407863906358) (lf 16308920467) (lf 16308920467)) (node (lf 16980386013) (lf 138005084799024) (lf 16980386013) (lf 16980386013)) (lf 141304359002305)) (node (node (lf 7748434236364146507923) (lf 6715398556030482104350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 9371954912317672259668) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 1130537662861443182) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 12953313437) (lf 7379517376979811090472) (lf 12953313437) (lf 12953313437)) (node (lf 8486466154191170060422) (lf 134150821412876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057627309) (lf 972867685371379724) (lf 132507057627309) (lf 132507057627309)) (lf 107212853329948)) (node (node (lf 3288670245) (lf 1080981569856520236) (lf 3288670245) (lf 3288670245)) (node (lf 119311307530389) (lf 1044920335768289302) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 972885277557686320) (lf 2023543) (lf 2023543)) (lf 131952939393068))) (node (node (node (lf 1089541) (lf 139654084452478) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 963875879145553984) (lf 1499191) (lf 1499191)) (node (lf 647199) (lf 1130537660042870852) (lf 647199) (lf 647199)) (lf 3293443)) (node (node (lf 954862087519248530) (lf 7822284265248361283614) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953575607) (lf 137998775795720) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 81367081844744) (lf 15638257863) (lf 15638257863)) (lf 3539285)) (node (node (lf 88253503491431971867082756) (lf 1080976072029863976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 108862053597198) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192058031) (lf 1153003977911222292) (lf 132507192058031) (lf 132507192058031)) (lf 131952335372318)) (node (node (lf 15570641060) (lf 7822320302841473335342) (lf 15570641060) (lf 15570641060)) (node (lf 1761367) (lf 891802896575283236) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 9076689904751377694788) (lf 16577781943) (lf 16577781943)) (lf 131953072652323))) (node (node (node (lf 1543577607) (lf 8264952078723155656732) (lf 1543577607) (lf 1543577607)) (node (lf 532535) (lf 7896161336625625464904) (lf 532535) (lf 532535)) (node (lf 1925349) (lf 1130538759688732742) (lf 1925349) (lf 1925349)) (lf 3424531)) (node (node (lf 100615985488007) (lf 8265096195010743402526) (lf 100615985488007) (lf 100615985488007)) (node (lf 581699) (lf 138004547862536) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 1044926379994693640) (lf 16175145191) (lf 16175145191)) (lf 3195245)) (node (node (lf 8412526040113556504708) (lf 7527055302971760164908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 182526178598924) (lf 1130493676355878932) (lf 182526178598924) (lf 182526178598924)) (node (lf 141303419347177) (lf 747687701318516772) (lf 141303419347177) (lf 141303419347177)) (lf 900827139132686376)) (node (node (lf 129754989961386) (lf 8264961099116549947444) (lf 129754989961386) (lf 129754989961386)) (node (lf 1108004270018969750) (lf 137999849750566) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17248887001) (lf 8707908156658962727000) (lf 17248887001) (lf 17248887001)) (lf 1135006073083625524))) (node (node (node (lf 42333143932939) (lf 1080987066340999196) (lf 42333143932939) (lf 42333143932939)) (node (lf 2056383) (lf 9371954907919625748556) (lf 2056383) (lf 2056383)) (node (lf 7852597349) (lf 1071984265065775208) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 5972860937) (lf 1080958479843557416) (lf 5972860937) (lf 5972860937)) (node (lf 125907840311429) (lf 137999715434508) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726059) (lf 972886377069330440) (lf 15906726059) (lf 15906726059)) (lf 3187075)) (node (node (lf 6715398561535624495238) (lf 9298023798844391161900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131956429390024) (lf 1098963531162615828) (lf 131956429390024) (lf 131956429390024)) (node (lf 112434676543674628493180980) (lf 1153051257985663012) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 878297596391964716)) (node (node (lf 130854635823270) (lf 8265096207105371308084) (lf 130854635823270) (lf 130854635823270)) (node (lf 14564384969) (lf 1130538757541249062) (lf 14564384969) (lf 14564384969)) (lf 9445872513900345131228) (lf 109962102161480)))) (node (node (node (node (lf 1204357) (lf 1008922877850550356) (lf 1204357) (lf 1204357)) (node (lf 7852171285) (lf 131953609785398) (lf 7852171285) (lf 7852171285)) (node (lf 14832803997) (lf 17181925424) (lf 14832803997) (lf 14832803997)) (lf 141304358904001)) (node (node (lf 3557007381) (lf 6715425577628246376478) (lf 3557007381) (lf 3557007381)) (node (lf 16980123837) (lf 9371954913417183887446) (lf 16980123837) (lf 16980123837)) (node (lf 7449944167) (lf 1130538762775740532) (lf 7449944167) (lf 7449944167)) (lf 3260741)) (node (node (lf 1581213) (lf 1080963977401778216) (lf 1581213) (lf 1581213)) (node (lf 57729259987013) (lf 17181138956) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298240007368016167116) (lf 140751984590860) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 131954482839580)) (node (node (lf 7046766629) (lf 1144046258291195948) (lf 7046766629) (lf 7046766629)) (node (lf 134704738771141) (lf 1071941933532561430) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 1044943972181000240) (lf 69826975031351) (lf 69826975031351)) (lf 878300895061114926))) (node (node (node (lf 4630585349) (lf 9371657643955939688476) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 7896161332227578953792) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305049) (lf 140754334285892) (lf 15101305049) (lf 15101305049)) (lf 3547567)) (node (node (lf 1237015) (lf 8265042151815214858270) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 137999849668616) (lf 12819292335) (lf 12819292335)) (node (lf 16040911015) (lf 82466593488904) (lf 16040911015) (lf 16040911015)) (lf 3473761)) (node (node (lf 99517413531813) (lf 1144006672785195048) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 129752774836238) (lf 14564270277) (lf 14564270277)) (node (lf 1144046262788374758) (lf 7969885233938512265236) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 774711505823563816)) (node (node (lf 15772000427) (lf 8265060175009817395246) (lf 15772000427) (lf 15772000427)) (node (lf 65426780905495) (lf 1044925283906158628) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323415) (lf 9076770969544670511172) (lf 140204310323415) (lf 140204310323415)) (lf 819754099167117364))) (node (node (node (lf 4764852231) (lf 9371765730346996776988) (lf 4764852231) (lf 4764852231)) (node (lf 434217) (lf 1080981571735568456) (lf 434217) (lf 434217)) (node (lf 1925351) (lf 1130531064315183192) (lf 1925351) (lf 1925351)) (lf 3440925)) (node (node (lf 819742003734659206) (lf 1080987066475216926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1728707) (lf 138005084798984) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 107756703318024) (lf 132506789388457) (lf 132506789388457)) (lf 3482023)) (node (node (lf 88859811120682653817520134) (lf 1080959579623637036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906480325) (lf 882790749048438804) (lf 15906480325) (lf 15906480325)) (node (lf 1153054011731837160) (lf 972867685371478052) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 107213658636328)) (node (node (lf 26941189316623) (lf 7822320306140008218676) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973401685) (lf 1130512369261789222) (lf 5973401685) (lf 5973401685)) (node (lf 135256306680024) (lf 1153055659521900632) (lf 135256306680024) (lf 135256306680024)) (lf 1008913531129298998))) (node (node (node (lf 9887797121270128132100) (lf 6420223629252828135454) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1400987) (lf 1008923970718318670) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 1108013062084804712) (lf 7315693605) (lf 7315693605)) (lf 3457325)) (node (node (lf 1286299) (lf 7379481348182792060968) (lf 1286299) (lf 1286299)) (node (lf 8412670170696942895236) (lf 16844718092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 140750776483848) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 918828887218683948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309215443) (lf 140754333892628) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 1098969576328527910) (lf 139104664576181) (lf 139104664576181)) (lf 864785697394393132)) (node (node (lf 35737416622121) (lf 9298122882434240004148) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008925627905638600) (lf 138001863180336) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 9335178535360133824700) (lf 1008916280780783688)))) (node (node (node (node (lf 1204359) (lf 131956429054048) (lf 1204359) (lf 1204359)) (node (lf 134702859460773) (lf 1080987068085829686) (lf 134702859460773) (lf 134702859460773)) (node (lf 794711) (lf 1130522266879852612) (lf 794711) (lf 794711)) (lf 141304224686273)) (node (node (lf 117108525670547) (lf 9371756724247253647390) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 9372081019704308629600) (lf 12684992669) (lf 12684992669)) (node (lf 7986864231) (lf 108856348868616) (lf 7986864231) (lf 7986864231)) (lf 3211591)) (node (node (lf 303139) (lf 1080969474959999016) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 90170355646478) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298226494919463764140) (lf 118753161773070) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 878296495940796446)) (node (node (lf 57727649128457) (lf 8264952088618760306734) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510330671253) (lf 140747891458070) (lf 121510330671253) (lf 121510330671253)) (node (lf 113039213249465437307715638) (lf 1071975465952673840) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 878307492130979886))) (node (node (node (lf 4630683653) (lf 8264898035527627112476) (lf 4630683653) (lf 4630683653)) (node (lf 1107989974220161174) (lf 1080981571198697536) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17248821465) (lf 1130531063107223622) (lf 17248821465) (lf 17248821465)) (lf 3293449)) (node (node (lf 5838725143) (lf 8265060166213724373022) (lf 5838725143) (lf 5838725143)) (node (lf 17114325167) (lf 138001863180296) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 747687700647411720) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195235)) (node (node (lf 125906229469349) (lf 9298122875837170237480) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044953874296258756) (lf 134150821412878) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1144046262788341934) (lf 9076861015148939018260) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 783718698635870248)) (node (node (lf 26941055082509) (lf 7896161322331974303790) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 1071946881670430756) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896681) (lf 8560262136579375169606) (lf 16577896681) (lf 16577896681)) (lf 98966985883700))) (node (node (node (lf 11208417415) (lf 1080976071224557596) (lf 11208417415) (lf 11208417415)) (node (lf 1564861) (lf 1144046260170244168) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 1130534362850115672) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 963870386419851398) (lf 1144046257351671838) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926090784102505085681668) (lf 17181925384) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175145129) (lf 130849266073608) (lf 16175145129) (lf 16175145129)) (lf 3309941)) (node (node (lf 127005338443943) (lf 8264952087519248678956) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679561) (lf 972862741596012564) (lf 1679561) (lf 1679561)) (node (lf 16443662547) (lf 7305793448880598712356) (lf 16443662547) (lf 16443662547)) (lf 1008913530189774888)) (node (node (lf 34637770711055) (lf 9298059832039456702516) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332287332425) (lf 1130531060959739942) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 9076897092324469669996) (lf 2089211) (lf 2089211)) (lf 900827140743299136))) (node (node (node (lf 9961448981879698046982) (lf 9371702681051725103134) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548349) (lf 131956428505166) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 1071986464089030764) (lf 15906709733) (lf 15906709733)) (lf 3244337)) (node (node (lf 1286173) (lf 1080959579355201576) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 118757658394636) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091627) (lf 1108004263508508680) (lf 139104396091627) (lf 139104396091627)) (lf 3383707)) (node (node (lf 22542605918217) (lf 9298077842039919706156) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610181) (lf 1130494776001740822) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443547861) (lf 7969885243834116915238) (lf 16443547861) (lf 16443547861)) (lf 918841537910636588)) (node (node (lf 1369129474381430824) (lf 1144046258828066868) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1810587) (lf 138003205521456) (lf 1810587) (lf 1810587)) (lf 1153061709118619886) (lf 1144024269602144328))))) (node (node (node (node (node (lf 286725) (lf 1135019267223158860) (lf 286725) (lf 286725)) (node (lf 16308936883) (lf 1080973873946099766) (lf 16308936883) (lf 16308936883)) (node (lf 1663131) (lf 130852286480432) (lf 1663131) (lf 1663131)) (lf 17249067261)) (node (node (lf 14161191059) (lf 8264916051025648255006) (lf 14161191059) (lf 14161191059)) (node (lf 4094074909) (lf 8265105231896812109908) (lf 4094074909) (lf 4094074909)) (node (lf 15906676933) (lf 1130538762238869612) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 1302559) (lf 1080962877890134056) (lf 1302559) (lf 1302559)) (node (lf 1035945575462789314) (lf 138004547862540) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132507057823917) (lf 1108015258624950280) (lf 132507057823917) (lf 132507057823917)) (lf 819744752848519196)) (node (node (lf 2751782921) (lf 8265096202707324796972) (lf 2751782921) (lf 2751782921)) (node (lf 1531287650886656020) (lf 1130512368188047382) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 139104664330421) (lf 9076861025044543668262) (lf 139104664330421) (lf 139104664330421)) (lf 1008900885470511148))) (node (node (node (lf 1335443) (lf 138554572562556) (lf 1335443) (lf 1335443)) (node (lf 1098977826827436180) (lf 7896125303430559924288) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1040471) (lf 1071964473856475204) (lf 1040471) (lf 1040471)) (lf 3187075)) (node (node (lf 117110136283269) (lf 1080963976730689566) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592287) (lf 85222083428360) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 127550328258568) (lf 6912794663) (lf 6912794663)) (lf 3457357)) (node (node (lf 1466531) (lf 9298059825442386935848) (lf 1466531) (lf 1466531)) (node (lf 12101532535098123517960) (lf 16844718094) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 140203907735787) (lf 140753461166094) (lf 140203907735787) (lf 140203907735787)) (lf 918841536971112478)) (node (node (lf 127554691580068) (lf 1080969475362652206) (lf 127554691580068) (lf 127554691580068)) (node (lf 9002984002601856041108) (lf 137999715532836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783959) (lf 7969885260326791331908) (lf 17114783959) (lf 17114783959)) (lf 918841538044854318))) (node (node (node (lf 107763146588293) (lf 1080958479038251036) (lf 107763146588293) (lf 107763146588293)) (node (lf 3691421737) (lf 1144046259633373248) (lf 3691421737) (lf 3691421737)) (node (lf 843811) (lf 1098987171132375110) (lf 843811) (lf 843811)) (lf 3162383)) (node (node (lf 100615985488019) (lf 131951999172638) (lf 100615985488019) (lf 100615985488019)) (node (lf 17248559293) (lf 127553751547912) (lf 17248559293) (lf 17248559293)) (node (lf 13282128667113555558440) (lf 140748494503944) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260777)) (node (node (lf 8412526040113757855906) (lf 1144046258022760488) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928551661581) (lf 698140415546802196) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419363561) (lf 8781623039076013375510) (lf 141303419363561) (lf 141303419363561)) (lf 864783498371137576)) (node (node (lf 103365704237220) (lf 9371954891426951331886) (lf 103365704237220) (lf 103365704237220)) (node (lf 1108004270019068102) (lf 140748495478820) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17248985321) (lf 8707908146763358076998) (lf 17248985321) (lf 17248985321)) (lf 1008905283517022260))) (node (node (node (lf 9740205152082650513412) (lf 7896161312436369653788) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564851) (lf 1080981572004003916) (lf 1564851) (lf 1564851)) (node (lf 8929278100447367282850) (lf 140754334449752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 5972877321) (lf 7527046293573482151976) (lf 5972877321) (lf 5972877321)) (node (lf 112713432342661) (lf 85222217662476) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449976939) (lf 1044942872669356040) (lf 7449976939) (lf 7449976939)) (lf 3309943)) (node (node (lf 127005875364007) (lf 1080963977670213676) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843401) (lf 1130533258775068692) (lf 1843401) (lf 1843401)) (node (lf 13724936101522781798484) (lf 1153040262869221412) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 783720896249823267)) (node (node (lf 1071961176664260774) (lf 131953475567668) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441764553) (lf 1098969578946330662) (lf 119311441764553) (lf 119311441764553)) (lf 208915598770236) (lf 131954281570368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344142) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 1080976072969388086) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 135250333057072) (lf 15101304989) (lf 15101304989)) (lf 17249067249)) (node (node (lf 1220629) (lf 783713201815928862) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 1135039061720793172) (lf 8389107741) (lf 8389107741)) (node (lf 15369543845) (lf 1108016360619688046) (lf 15369543845) (lf 15369543845)) (lf 3178821)) (node (node (lf 15100797085) (lf 7822239234749645635624) (lf 15100797085) (lf 15100797085)) (node (lf 1035945575395639430) (lf 138005084798988) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590605) (lf 118753161773068) (lf 139104127590605) (lf 139104127590605)) (lf 1008895937198424092)) (node (node (lf 26940786647049) (lf 1080987067414741036) (lf 26940786647049) (lf 26940786647049)) (node (lf 134704470319301) (lf 1130531059885998102) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 1044942872669356080) (lf 69826975260759) (lf 69826975260759)) (lf 131954482970668))) (node (node (node (lf 872488965) (lf 1144052854756982908) (lf 872488965) (lf 872488965)) (node (lf 3691307031) (lf 1008911876090347584) (lf 3691307031) (lf 3691307031)) (node (lf 1040415) (lf 1107993270875504708) (lf 1040415) (lf 1040415)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 8265006123018195828766) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575599) (lf 90170355646472) (lf 12953575599) (lf 12953575599)) (node (lf 15638257831) (lf 972858889278226440) (lf 15638257831) (lf 15638257831)) (lf 3359063)) (node (node (lf 88255274378863047984037892) (lf 963862685006020648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 118757658394638) (lf 14564270279) (lf 14564270279)) (node (lf 140203907735727) (lf 972858889278455828) (lf 140203907735727) (lf 140203907735727)) (lf 1134996726899245086)) (node (node (lf 3154485291) (lf 7896107279136445759534) (lf 3154485291) (lf 3154485291)) (node (lf 65426915254343) (lf 1130512369127571492) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 1153030369411907652) (lf 16577650871) (lf 16577650871)) (lf 131953073610798))) (node (node (node (lf 2617319431) (lf 7379517370382741323804) (lf 2617319431) (lf 2617319431)) (node (lf 450601) (lf 1080980472223924296) (lf 450601) (lf 450601)) (node (lf 1990885) (lf 140750777180230) (lf 1990885) (lf 1990885)) (lf 3424537)) (node (node (lf 118208171532423) (lf 9371900839435329765406) (lf 118208171532423) (lf 118208171532423)) (node (lf 1614019) (lf 130852286480392) (lf 1614019) (lf 1614019)) (node (lf 15638257865) (lf 1071947978161569800) (lf 15638257865) (lf 15638257865)) (lf 3244397)) (node (node (lf 1368103) (lf 783720898397323308) (lf 1368103) (lf 1368103)) (node (lf 1495254455082844172) (lf 747682760227078164) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16175177961) (lf 8560036937906308562980) (lf 16175177961) (lf 16175177961)) (lf 918826693899681832)) (node (node (lf 1062952877763674276) (lf 1080963978207084596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1108003719927611542) (lf 882796796832153638) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153056760913527000) (lf 1153049062452035672) (lf 1153056760913527000) (lf 1153056760913527000)) (lf 1144013272338382900))) (node (node (node (lf 42334217805837) (lf 9371954881531346681884) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466539) (lf 1144046260438679628) (lf 1466539) (lf 1466539)) (node (lf 7047258181) (lf 1130534363923857512) (lf 7047258181) (lf 7047258181)) (lf 3260711)) (node (node (lf 729109) (lf 6641611585233067819048) (lf 729109) (lf 729109)) (node (lf 8412670172896167502018) (lf 91269867290636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943819) (lf 1044943972181000200) (lf 16040943819) (lf 16040943819)) (lf 3219847)) (node (node (lf 8486322024707362447522) (lf 7527172396562072010796) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430150867) (lf 1130537656821645332) (lf 14430150867) (lf 14430150867)) (node (lf 16980549875) (lf 1153055656032239652) (lf 16980549875) (lf 16980549875)) (lf 810742501865848876)) (node (node (lf 1071961176664260774) (lf 1080980470881746996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709622493385) (lf 140748629696550) (lf 123709622493385) (lf 123709622493385)) (lf 9445872513900345131196) (lf 109964249645128)))) (node (node (node (node (lf 1335429) (lf 131955624009812) (lf 1335429) (lf 1335429)) (node (lf 64324987297813) (lf 1144014369366589494) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353229) (lf 891820488761327684) (lf 16980353229) (lf 16980353229)) (lf 17249050865)) (node (node (lf 5704491029) (lf 810734799580200990) (lf 5704491029) (lf 5704491029)) (node (lf 12685058221) (lf 1135039061855010902) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 140754334679156) (lf 7986815079) (lf 7986815079)) (lf 3293509)) (node (node (lf 1843357) (lf 9297978760649094119464) (lf 1843357) (lf 1843357)) (node (lf 40136939708425) (lf 17181925388) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167084) (lf 1108015258624950284) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1144003926019784732)) (node (node (lf 57727112224777) (lf 7379508373079091216430) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311307415701) (lf 1130534358420930582) (lf 119311307415701) (lf 119311307415701)) (node (lf 13798732086116386390102) (lf 140750776483888) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 819750800632234030))) (node (node (node (lf 2483134469) (lf 6346436651858344083484) (lf 2483134469) (lf 2483134469)) (node (lf 135801968320663) (lf 8265096213702441074752) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 972886381565771846) (lf 1843421) (lf 1843421)) (lf 3178761)) (node (node (lf 2080563219) (lf 1080973872335487006) (lf 2080563219) (lf 2080563219)) (node (lf 12819292319) (lf 10402267144) (lf 12819292319) (lf 12819292319)) (node (lf 16577781959) (lf 972859988789870600) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 95119098552453) (lf 1080980470076440616) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638012101) (lf 138004547862542) (lf 15638012101) (lf 15638012101)) (node (lf 9372026984762366017710) (lf 1153030366190682132) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 774711499381112872)) (node (node (lf 11745452171) (lf 1080976072432517166) (lf 11745452171) (lf 11745452171)) (node (lf 12618104419557713690646) (lf 1130531060825522212) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140204310192311) (lf 1153040265016705092) (lf 140204310192311) (lf 140204310192311)) (lf 864790095440904244))) (node (node (node (lf 2617434119) (lf 7379562406379015110684) (lf 2617434119) (lf 2617434119)) (node (lf 532521) (lf 9298122893429356281928) (lf 532521) (lf 532521)) (node (lf 1990887) (lf 1062968269717995608) (lf 1990887) (lf 1990887)) (lf 3473693)) (node (node (lf 963857191810515078) (lf 9298167906335885885470) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1613893) (lf 135250333057032) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 108856349163528) (lf 15638241481) (lf 15638241481)) (lf 3178869)) (node (node (lf 88859811120685952352403462) (lf 7379508371979579588652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097464516) (lf 1130511268542185492) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1990771) (lf 1044925280483147812) (lf 1990771) (lf 1990771)) (lf 954870334661230632)) (node (node (lf 61026184060967) (lf 7896107282434980642868) (lf 61026184060967) (lf 61026184060967)) (node (lf 53332287348809) (lf 972868789379727398) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753999036632) (lf 1153056759033544792) (lf 140753999036632) (lf 140753999036632)) (lf 131953610481718))) (node (node (node (lf 25840603750411) (lf 6715371534432717832222) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056363) (lf 131955757334606) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 1130538761970434152) (lf 7852564549) (lf 7852564549)) (lf 3359023)) (node (node (lf 1302683) (lf 7527055300772736909352) (lf 1302683) (lf 1302683)) (node (lf 8412670172895966150788) (lf 107762541953036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792478797) (lf 1044953867785797640) (lf 68726792478797) (lf 68726792478797)) (lf 3473789)) (node (node (lf 1384489) (lf 7822338316140471222316) (lf 1384489) (lf 1384489)) (node (lf 16309182611) (lf 738675561106538518) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 140748628820006) (lf 16980549861) (lf 16980549861)) (lf 900814494413422636)) (node (node (lf 35737416605737) (lf 1080987067951611956) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810643) (lf 108862053597232) (lf 1810643) (lf 1810643)) (lf 2089087) (lf 131954817695779)))) (node (node (node (node (lf 1335431) (lf 131956429316192) (lf 1335431) (lf 1335431)) (node (lf 134702322458773) (lf 9298167919530025418806) (lf 134702322458773) (lf 134702322458773)) (node (lf 794703) (lf 1044942876092203076) (lf 794703) (lf 794703)) (lf 17248952545)) (node (node (lf 117110136283283) (lf 7379517371482252951582) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 10401972232) (lf 16980091053) (lf 16980091053)) (node (lf 7449927751) (lf 127550328242184) (lf 7449927751) (lf 7449927751)) (lf 3227975)) (node (node (lf 319523) (lf 900812289685913640) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 137999715434510) (lf 57730333745221) (lf 57730333745221)) (node (lf 9298240007367613317292) (lf 17180262414) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 810737553727979550)) (node (node (lf 7046766601) (lf 1080962878292787246) (lf 7046766601) (lf 7046766601)) (node (lf 134704470204565) (lf 140754333909014) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 140751984590896) (lf 17114783987) (lf 17114783987)) (lf 900815587817930787))) (node (node (node (lf 4630814725) (lf 1080956280014962716) (lf 4630814725) (lf 4630814725)) (node (lf 1107986125593821334) (lf 1080987068756918336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2105569) (lf 1062958374113345606) (lf 2105569) (lf 2105569)) (lf 3326217)) (node (node (lf 5838921751) (lf 1080976071358775326) (lf 5838921751) (lf 5838921751)) (node (lf 17114325151) (lf 108862053597192) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 90163174998024) (lf 1908841) (lf 1908841)) (lf 3342691)) (node (node (lf 125905424130181) (lf 1080987067146305576) (lf 125905424130181) (lf 125905424130181)) (node (lf 15772262603) (lf 138005084798990) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 1153055654958497812) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 878297596123529256)) (node (node (lf 59926672416805) (lf 1080980470479093806) (lf 59926672416805) (lf 59926672416805)) (node (lf 135804250415255) (lf 1098968479434702884) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896665) (lf 8707836089169320017990) (lf 16577896665) (lf 16577896665)) (lf 107214463942708))) (node (node (node (lf 13355901063) (lf 963856087936253980) (lf 13355901063) (lf 13355901063)) (node (lf 1548467) (lf 1008918473160114252) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 1130537661385048152) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 1543675913) (lf 9372080983420424912926) (lf 1543675913) (lf 1543675913)) (node (lf 97926681079912863791333380) (lf 10401988620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789159081) (lf 134148203610120) (lf 132506789159081) (lf 132506789159081)) (lf 3162487)) (node (node (lf 100616656707719) (lf 1080962878158569516) (lf 100616656707719) (lf 100616656707719)) (node (lf 16175079629) (lf 1130522263658627092) (lf 16175079629) (lf 16175079629)) (node (lf 16577880275) (lf 7969876235535350530084) (lf 16577880275) (lf 16577880275)) (lf 131952669949987)) (node (node (lf 61026049777679) (lf 9371846808334429126708) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510288981) (lf 1062940781927301158) (lf 6510288981) (lf 6510288981)) (lf 2056435) (lf 918841539252813888))) (node (node (node (lf 9961593105863866925062) (lf 6715389548831227346974) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362575917) (lf 1135030259721961550) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 1130534364192292972) (lf 16443580645) (lf 16443580645)) (lf 3309873)) (node (node (lf 156134677913620) (lf 6715425583125804515368) (lf 156134677913620) (lf 156134677913620)) (node (lf 98530627489893313900199942) (lf 138003205521420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057873069) (lf 140751984590856) (lf 132507057873069) (lf 132507057873069)) (lf 734173611149213724)) (node (node (lf 57727112241189) (lf 9371864818334892130348) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972254741) (lf 85222217875478) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 8560181054193896308774) (lf 16443547829) (lf 16443547829)) (lf 94568939372588)) (node (node (lf 1369129474381414440) (lf 8265006136212335362102) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1728715) (lf 127553751547952) (lf 1728715) (lf 1728715)) (lf 9445881521099734106302) (lf 112163272900684))))) (node (node (node (node (node (lf 90119) (lf 1144026466477916236) (lf 90119) (lf 90119)) (node (lf 12282388627) (lf 9371846809433940754486) (lf 12282388627) (lf 12282388627)) (node (lf 1126020867216195738) (lf 138004682096688) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 141304359002353)) (node (node (lf 12013723795) (lf 1080958479172468766) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 1080987070099095636) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 140754334613612) (lf 15906676901) (lf 15906676901)) (lf 3408193)) (node (node (lf 104464276209814) (lf 9371756729744811786280) (lf 104464276209814) (lf 104464276209814)) (node (lf 963880284776317062) (lf 130852286480396) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091597) (lf 140753326931976) (lf 139104396091597) (lf 139104396091597)) (lf 864780749122306076)) (node (node (lf 7046766631) (lf 1080980470344876076) (lf 7046766631) (lf 7046766631)) (node (lf 12544308436063486509076) (lf 972862741730230294) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 134705544077493) (lf 1153052357631524902) (lf 134705544077493) (lf 134705544077493)) (lf 1008913530458210348))) (node (node (node (lf 1597587) (lf 139654083887139) (lf 1597587) (lf 1597587)) (node (lf 9002857884217955877012) (lf 8265060184905422045248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 712735) (lf 1130534361507938372) (lf 712735) (lf 712735)) (lf 3195139)) (node (node (lf 810733704834072708) (lf 9297978755151535980574) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523358271) (lf 137998641561608) (lf 8523358271) (lf 8523358271)) (node (lf 16040927463) (lf 130849265795080) (lf 16040927463) (lf 16040927463)) (lf 3490125)) (node (node (lf 1351717) (lf 9371846801737359360040) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 107762541953038) (lf 13490512069) (lf 13490512069)) (node (lf 132507192090799) (lf 675621311187435540) (lf 132507192090799) (lf 132507192090799)) (lf 107212987547678)) (node (node (lf 127554691580068) (lf 7527172397661583638574) (lf 127554691580068) (lf 127554691580068)) (node (lf 9003002017000365523092) (lf 882795697320525860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 8560181070686570725444) (lf 17114783927) (lf 17114783927)) (lf 107214061289518))) (node (node (node (lf 1105927) (lf 7379481341585722294300) (lf 1105927) (lf 1105927)) (node (lf 450613) (lf 963880277192065096) (lf 450613) (lf 450613)) (node (lf 106994141370981130044981282) (lf 1130537660177088582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244303)) (node (node (lf 118208171532435) (lf 1134993975838097438) (lf 118208171532435) (lf 118208171532435)) (node (lf 140750441922748) (lf 138004279394312) (lf 140750441922748) (lf 140750441922748)) (node (lf 1621353597059530792) (lf 91262686642184) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3309929)) (node (node (lf 8412490009117514285188) (lf 6641611587432091074604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 182526178598980) (lf 1130485979774369812) (lf 182526178598980) (lf 182526178598980)) (node (lf 16175194345) (lf 1153040261929697302) (lf 16175194345) (lf 16175194345)) (lf 900812289282998307)) (node (node (lf 1062952877763674276) (lf 7379517383576880857140) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 972895731106496662) (lf 140754334023716) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17248985305) (lf 1153049061244076102) (lf 17248985305) (lf 17248985305)) (lf 1008913530995081268))) (node (node (node (lf 1006739467) (lf 8265096193911231774748) (lf 1006739467) (lf 1006739467)) (node (lf 1564843) (lf 1080987069562224716) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 1062977065811017832) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 729111) (lf 774711500119310376) (lf 729111) (lf 729111)) (node (lf 117111478853765) (lf 137998775795724) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 1071964470836232200) (lf 16040960235) (lf 16040960235)) (lf 3342711)) (node (node (lf 127005338427527) (lf 8265006130714777223212) (lf 127005338427527) (lf 127005338427527)) (node (lf 1974473) (lf 1071941933398343700) (lf 1974473) (lf 1974473)) (node (lf 13724936101522781798452) (lf 1153049058962374692) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 783720904101576748)) (node (node (lf 130853629149350) (lf 1144013269854961716) (lf 130853629149350) (lf 130853629149350)) (node (lf 14564384981) (lf 1130537658029604902) (lf 14564384981) (lf 14564384981)) (lf 1711436585663037500) (lf 131954483134528)))) (node (node (node (node (lf 1106053) (lf 139651063988302) (lf 1106053) (lf 1106053)) (node (lf 3557072917) (lf 963870381587415094) (lf 3557072917) (lf 3557072917)) (node (lf 14832804045) (lf 138005219033136) (lf 14832804045) (lf 14832804045)) (lf 17249067233)) (node (node (lf 1946329107) (lf 1080959578684112926) (lf 1946329107) (lf 1946329107)) (node (lf 12953559221) (lf 1080987070233313366) (lf 12953559221) (lf 12953559221)) (node (lf 9003074085041038983332) (lf 1130538762373087342) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195205)) (node (node (lf 1581215) (lf 7896026211044618059816) (lf 1581215) (lf 1581215)) (node (lf 1646665) (lf 135250333057036) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 972885277557686284) (lf 139104127590573) (lf 139104127590573)) (lf 1008913529384468508)) (node (node (lf 57727649128485) (lf 9298167914032467279916) (lf 57727649128485) (lf 57727649128485)) (node (lf 117112149942421) (lf 1062934734277804054) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260727) (lf 140750642249776) (lf 69826975260727) (lf 69826975260727)) (lf 1135001675037114412))) (node (node (node (lf 1409359877) (lf 711654508266242076) (lf 1409359877) (lf 1409359877)) (node (lf 7986405415) (lf 131954280874048) (lf 7986405415) (lf 7986405415)) (node (lf 1843297) (lf 1130538759554515012) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 1080969474288910366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953575583) (lf 137999715434504) (lf 12953575583) (lf 12953575583)) (node (lf 16577847527) (lf 1071938082556772360) (lf 16577847527) (lf 16577847527)) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 1008898681950814248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 127553751547918) (lf 15638012103) (lf 15638012103)) (node (lf 140203773485231) (lf 7969876226739257507860) (lf 140203773485231) (lf 140203773485231)) (lf 1144003926154002462)) (node (node (lf 11745468587) (lf 8265042160611307880494) (lf 11745468587) (lf 11745468587)) (node (lf 48934106488855) (lf 972867689868099620) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310421719) (lf 8560262135479863541828) (lf 140204310421719) (lf 140204310421719)) (lf 131954482987054))) (node (node (node (lf 4764803079) (lf 7896026204447548293148) (lf 4764803079) (lf 4764803079)) (node (lf 4362510377) (lf 9298113886230101524552) (lf 4362510377) (lf 4362510377)) (node (lf 1876163) (lf 140754334302278) (lf 1876163) (lf 1876163)) (lf 3375389)) (node (node (lf 118209782210711) (lf 8265105202209998159902) (lf 118209782210711) (lf 118209782210711)) (node (lf 1630403) (lf 138004682096648) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 1098969576328445960) (lf 15638257833) (lf 15638257833)) (lf 3309933)) (node (node (lf 88858040197222780681601030) (lf 7895990184446622285868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980293) (lf 1130494775867523092) (lf 13758980293) (lf 13758980293)) (node (lf 17248952557) (lf 9002758795676143108132) (lf 17248952557) (lf 17248952557)) (lf 918841537642201128)) (node (node (lf 129754989961380) (lf 8265006135112823734324) (lf 129754989961380) (lf 129754989961380)) (node (lf 1777753) (lf 1130511269750145062) (lf 1777753) (lf 1777753)) (node (lf 140753999134952) (lf 9076861052532334362712) (lf 140753999134952) (lf 140753999134952)) (lf 864791194952532022))) (node (node (node (lf 9887652997285959254020) (lf 1135039057962696732) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466523) (lf 1008922871206674510) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 1099005862830047336) (lf 7047258149) (lf 7047258149)) (lf 3309863)) (node (node (lf 729097) (lf 6715398561528040243240) (lf 729097) (lf 729097)) (node (lf 7822338331541218279556) (lf 137999849668620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943787) (lf 1062958370958917640) (lf 16040943787) (lf 16040943787)) (lf 3375485)) (node (node (lf 8486285992611741450374) (lf 7896107278036934131756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309199059) (lf 1130538756333289492) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 972868784883105830) (lf 16443662549) (lf 16443662549)) (lf 810742495423397932)) (node (node (lf 26941189365801) (lf 8265105214304626065460) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101272277) (lf 140754334040102) (lf 15101272277) (lf 15101272277)) (lf 9445872513900345000124) (lf 954873085252239432)))) (node (node (node (node (lf 1597573) (lf 131955757965398) (lf 1597573) (lf 1597573)) (node (lf 99517816152213) (lf 8265096208204882935862) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980353181) (lf 1130512371275055172) (lf 16980353181) (lf 16980353181)) (lf 17249050849)) (node (node (lf 5704687637) (lf 8264952079822667284510) (lf 5704687637) (lf 5704687637)) (node (lf 12685058205) (lf 1135039062526099552) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 140754334695542) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 1843393) (lf 7379562412976084877352) (lf 1843393) (lf 1843393)) (node (lf 57730333745223) (lf 85222083428366) (lf 57730333745223) (lf 57730333745223)) (node (lf 8855504637150434525356) (lf 972868784883023886) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 756694358199435294)) (node (node (lf 3288670217) (lf 7527082325669036064814) (lf 3288670217) (lf 3288670217)) (node (lf 134704738771093) (lf 1130537656955863062) (lf 134704738771093) (lf 134704738771093)) (node (lf 13798732086116386390070) (lf 1044953867785797680) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 878301994572759086))) (node (node (node (lf 4630618117) (lf 6420223628153316507676) (lf 4630618117) (lf 4630618117)) (node (lf 855784546461073558) (lf 1080980471687053376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17248821465) (lf 1130522267014070342) (lf 17248821465) (lf 17248821465)) (lf 3211529)) (node (node (lf 3691175955) (lf 9371846796239801221150) (lf 3691175955) (lf 3691175955)) (node (lf 17114325175) (lf 16844718088) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 1071939182068416520) (lf 16577781927) (lf 16577781927)) (lf 3539297)) (node (node (lf 125905692598437) (lf 8265105207707556298792) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906181) (lf 130852286480398) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080995317913796782) (lf 8781623037976501747732) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 783718697226534947)) (node (node (lf 15772016811) (lf 963865983540903982) (lf 15772016811) (lf 15772016811)) (node (lf 119311441748167) (lf 1062939682415673380) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372058511608756486326) (lf 1153049061109858372) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 900827139937992756))) (node (node (node (lf 4764917767) (lf 8265006121918684200988) (lf 4764917767) (lf 4764917767)) (node (lf 1405158271735988264) (lf 9371909869724328706120) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1892547) (lf 1130533263338471512) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 963870386419851410) (lf 9371954882630858309662) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 46734412161093) (lf 138005219033096) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241449) (lf 118753161773064) (lf 15638241449) (lf 15638241449)) (lf 3195253)) (node (node (lf 100617059377319) (lf 7527082324569524437036) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302181903) (lf 891797948303196180) (lf 5302181903) (lf 5302181903)) (node (lf 7986913395) (lf 1098968476816900132) (lf 7986913395) (lf 7986913395)) (lf 963877533915988008)) (node (node (lf 61026184060943) (lf 8265042163909842763828) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510288983) (lf 1130522264866586662) (lf 6510288983) (lf 6510288983)) (node (lf 140753864818904) (lf 9076861061328427384936) (lf 140753864818904) (lf 140753864818904)) (lf 131954483052598))) (node (node (node (lf 25840603750407) (lf 8264898036627138740254) (lf 25840603750407) (lf 25840603750407)) (node (lf 2056347) (lf 1135024762163740750) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 140753058881640) (lf 7852564517) (lf 7852564517)) (lf 3178801)) (node (node (lf 1269907) (lf 7822203205952626606120) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 108862053597196) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1062968266563715080) (lf 68726792233005) (lf 68726792233005)) (lf 3506557)) (node (node (lf 26940786663461) (lf 8265060173910305767468) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929188018558074372242) (lf 1130493676490096662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549845) (lf 7305793449980110340134) (lf 16980549845) (lf 16980549845)) (lf 900827139401121836)) (node (node (lf 1369121227842879528) (lf 9298167918430513791028) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1810635) (lf 138001997414448) (lf 1810635) (lf 1810635)) (lf 8523800687) (lf 131954818703432)))) (node (node (node (node (lf 1597575) (lf 1135030264486920288) (lf 1597575) (lf 1597575)) (node (lf 846776247694688404) (lf 9371954895824997842998) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1040481) (lf 1130531062973005892) (lf 1040481) (lf 1040481)) (lf 17248952513)) (node (node (lf 99516339626117) (lf 819741998834958366) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091037) (lf 16844423176) (lf 16980091037) (lf 16980091037)) (node (lf 7449927719) (lf 17179967496) (lf 7449927719) (lf 7449927719)) (lf 3293511)) (node (node (lf 1351843) (lf 7822320299542938452008) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 91269867290638) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 1071975465952673806) (lf 1957999) (lf 1957999)) (lf 864780749256523806)) (node (node (lf 128104447402149) (lf 7379517380278345973806) (lf 128104447402149) (lf 128104447402149)) (node (lf 9003002018649834406084) (lf 747687708499165220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880279) (lf 140753058463792) (lf 16577880279) (lf 16577880279)) (lf 900815593925050414))) (node (node (node (lf 11074183301) (lf 6641602571436743295004) (lf 11074183301) (lf 11074183301)) (node (lf 1107989974220062870) (lf 9298167925027583557696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 843877) (lf 1130533262130511942) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 30238650327059) (lf 9371864810638310735902) (lf 30238650327059) (lf 30238650327059)) (node (lf 1581121) (lf 138001997414408) (lf 1581121) (lf 1581121)) (node (lf 1621353597059760200) (lf 972867685371379720) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3178857)) (node (node (lf 99517413499013) (lf 9298167911833444024360) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 138005219033102) (lf 13758980235) (lf 13758980235)) (node (lf 132507192107241) (lf 972859988790083606) (lf 132507192107241) (lf 132507192107241)) (lf 810740302842593320)) (node (node (lf 59926672416781) (lf 1080981569990737966) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804116164807) (lf 1130537657895387172) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001705) (lf 9002983994349209714758) (lf 17249001705) (lf 17249001705)) (lf 954862087988478004))) (node (node (node (lf 13356032135) (lf 1008892084881047580) (lf 13356032135) (lf 13356032135)) (node (lf 1548459) (lf 131955086180428) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 1108004265991782488) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 188437) (lf 6420241649148895789096) (lf 188437) (lf 188437)) (node (lf 97926681115941660810297348) (lf 16844439564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638012073) (lf 17180262408) (lf 15638012073) (lf 15638012073)) (lf 3211639)) (node (node (lf 127005875314855) (lf 9371756731943835041836) (lf 127005875314855) (lf 127005875314855)) (node (lf 1843405) (lf 1044920335634071572) (lf 1843405) (lf 1843405)) (node (lf 9224480056519836713138) (lf 1153029267752779812) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 131952670957608)) (node (node (lf 91277957943850287122169894) (lf 8265060178308352278580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973385289) (lf 1130533259983028262) (lf 5973385289) (lf 5973385289)) (lf 2056427) (lf 954868685058244672))) (node (node (node (lf 1543675923) (lf 7527046288075924013086) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 1144037459110920270) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 1099008061853302892) (lf 15638241477) (lf 15638241477)) (lf 3277113)) (node (node (lf 156134677913612) (lf 7379508369780556333096) (lf 156134677913612) (lf 156134677913612)) (node (lf 98531217785703672605851654) (lf 127553751547916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127639757) (lf 1062977062656868360) (lf 139104127639757) (lf 139104127639757)) (lf 756694358065217564)) (node (node (lf 3288670247) (lf 963864884029276204) (lf 3288670247) (lf 3288670247)) (node (lf 64327403610133) (lf 137998776008726) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443416757) (lf 8781623047872106397734) (lf 16443416757) (lf 16443416757)) (lf 107213927071788)) (node (node (lf 3691405331) (lf 1080969475899523126) (lf 3691405331) (lf 3691405331)) (node (lf 2056403) (lf 138004279394352) (lf 2056403) (lf 2056403)) (lf 1153061709118619838) (lf 1008918477656555596))))))
set_option maxRecDepth 524288 in
private def p24378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec7514e7b830639ea78cc4b11c3d3c5e27385129bcb0acc6f24f158d821302787c0831e1d19c634186709e2706642614ed7830e3b5a788c3ab01b13c3e11a80d89cf3060c08e8e4d03aa39e273dc11d03aa39ea732c03b1cca37ec7514f0d830e3a2473bce770989385609082351c293a8e164846d1d453c261658f0886ef156c203808906ed3a561cd8e9485bf0b2416f4f0b823a054a76bc11d09323b5a75fc11d1dd2077475f4f09875e0c02756c11d1d593c1e24c8ec09e0b11b4781c49309853c062358e989dff139c2fc853289d313a42034efd8d8e18ee357863b00c9382e02f8e0a9df717a42894e918c7a3a442614ef99d2218f277bc63b03ee1abc33e4e9d80ba3a721c5c38b080d3bd62558309859e0c221e1c2cf00ba0f0c1854ef3881e0e8a184c30f06111aee0c2804d09461aea365c6ed0d953bc623a83810ad1191637586449ddf06fc23883451da9199e33381f683f704740fd433788fe0e5419b4eed89ae1192760c11d03023b02775c47b09ce14fc28b4ee9893a0d6417f4ee780f239d222dc45b0a6d036e09080da9c471b8403e46bb9d12155c2cc86bb0ce108f62d6823c8753048471143a5874a0fd41d44eb580b23ad2772c29103893b8e2d683ca85e70b341794ee185fe3b7e03e86470d393b7622585369db70ff41e2467784da078a0fdc15103f6199e33b86669db3097c0f14ed7845a054a75acebd1d6a3a2608e8e889dab139427c4e9d89560b3c1988e9c9da7115c22c80289d6b3ad434f43bf877e101a723c2cf09520cc47234ed18a661b9e2ce84648dcb013c75e46bb8d061b9a34ac6ed0d76111a2cdc4a105963a841d9869f0b361abc3724171824205c2316c62d0d291b7637586dc9d9f04740268e8989463a22766c4e70a2d3b2e164803305bd3b2627385369d8f14fc2538536866f0b3419b4e7d836e09e2347ce7d0d1d3b160198eaa866f010419b4ec3823a12940a94337866e0bca760c1d302a13afe34f8eb502a13af616584a1075a0c0275dc00f003e12241c982f29d73003c00d8eb7872a02a275ac6af0cdd3ace23484c49d5f3abc2624eb1898a0bfc757ce710d7d3ab60ea81509d570b2423a837b05bd3aa602f8e169d4f0db41e44ea58ab212242324ea386fa0b7a35cc2cd0d710c1611983049d4312841d98300847f1abc31d423d847a099411f4e678236399a182c11d06093a7e03d86e18cd6191e37086469d3b0eec1854e9b8026003c06946fb801e0352182c49900aa054a114c2cf06090896114825d0449036e02f86fa81af036c00d80d69c93169c724451d8106029a28cc51d08961462339c6d30ce53a6624b84c49d2f12340a54e95871e101a749c2b3046d3a4634186c8825b046c01a81c102593a3e04180ac82e7048425b81729d1b0dbc2af46d78dda1b5a745c123036200a273ac04f1ce93a2611781529d0f074429b456b803a119217fc2cb05fd04c623b81310ad63a1633086d98da21b62741c26104e60712740c121096611926bec04d009e35f273fc53b0c691976032865d1cfb1bb431b467b8dc219ea73dc4c31cf3054473bc53b0d7d19de37586769ceb0b2c17f869980ca1a6437586349ce706bc0f14b6d841e2db2354c6e90d51157623285dd0aba101a16ec2c905b939c637586989cdf08bc4854e6d823604b2735c1e30a6d156e2ee855a9cd3190c32f455b8ab6101a733c20f08de00e40974e6588da0c742624e638b0a17ba730c0830151397e15e86009cbb176c2da85fe9cb70a2c27b85e49cb3176420885770be517c620a85f0816317642f785f10ab2120c23240ab8156004c058462980820bba313c00d0c52189a72bc4ed06810c3602e830c9cab176c2ce85fe8c9b1ba4326430d859e0f0c25a830c9ca70aec3014e5188fe0bb2727c481033e1382726c493098d392e237812c9c4f0b3c7134e49856e17f2723c3b9061539161c68399080d388e25681708017002c0008e229c87082413c4e418afe174a71fc201047138f602080ac9c77008406a4e3981060362301c5db0c0519fe368867e860f0b3c1834e37859a047c02180288db70db4203462d8c5a1b6a71acb39166e101a719ce2d0d8138c6246804305e138be35786949c5b1bb432e430787760cb41834e2b865e38a62558e1e9c4f0eec196830a9c4b020c332c03f043a02b2317c62f0cc901a607c80689c4711b42628dfb05bd388616783069c3f0b3c1844e17859e385a70ec4210856260270dc4e70a6538662ed8173096612dc3014e1789720c2270ac4b702e1384e09081728137028404d80289c2306bc0f44e0f881e0e82706c2cf0619382e16784b90619382609084b902e5381e34886438dc2190a366c6e10d9938162ec85f09c071bb434746fb897205c2356c6fb0d59380632886b09bff1a5435786629bfb10541aa45fd8bb617f26fdc68f0dda1b026fcc4af0a6537de22a845b0a6537d6224844b0a6537ce31886f683db090413681ec9be3048c09282789bdf06bc0e54ded8bb20a7428885f28de71a1c328c6f30ca137ae0998295038937a616882d3080d379e16784b100ba0c226f2c2011bc706bc14a82789bc3195c34346b989120bca344c65b0a771bac33345398a72114c29d46338c661a22312c6250d72111a33ac6fb0ce91bc61b683a28caf1bcc37846318c62195a6efc27f01f937762788273080d) (q (ReplayFast.packedGroup 6 0x3c946e483190652361425282cb08fe0edc2538d2300ce00b4020808d023a012417883430a8e13840ba84c70c6e18d431186270a7639c4039807102a23b0c784828903b2076c0ff808104b13c9669d832b066e373c6828e2900ba03946a44d3b9ede3412642c02f063e3d42095c20f0255320e2468f8a865334146d08197190635a401883291bae348c0248f810c6e38b407780e91b9e34ec19b8db908f23d8468a4c839a0a0ca46eb8c851906067c7b38f911ed13a8e00781489bb3067c0a44665807e122c10e8148865334146d0819b1a460edc25980491bb2372402f8309065236e401980650c6e380c7168e0d1c3e0cb46e78ea31d5634ec6ed8665010602141e4466588da341401982df06f2066c3328d691f323452194cdd91b9234146918da100920edc259805f061234140cd8f931a0a00ac018802f1ad234ec2468f8d06523c926eccd051b42066c6918dd91b9e3e847cd8db89f43341418d8da10336348c02480331f3f11b47cec065047e1b1c74c4f9b9a0a01247c38d69008612347cd833305e53e6e68283951edd3e662378f609f2f123402182f49f2b0cb470f4f939ea601927c8c03f1edd3d4e11f8f529f0f125c18d803108de3e1a7b3cf671a913e3e23784931eaa3d82263c02d009201921dbc4c71a0a0edc0248d229f1b37646e74f7187760ca41854dd981de34121dbc3b71a0a34540168f6300c9131e1db8dd91ee2375c2498f63047e1b1c2634f8b80860bca7c4c02d09263e1e7488064876f3e1c1db8d489f0f3dc46eb8d050636372419183071b9d0ede1878f711bae341418d8dc90646373c1908db9190a320c06e8d3b072a10e431483f3069e0d441db84069f0b0ccc19f4f8380820cfa7a7c19f1e9d3ab624f8eac9ee3348c7b88d149eff127c35a4f7984223de27b8cd051b4237640eb80491ec600b40338f810c6a191403e83591ee23dfa7c0cd0500ca03bc07180e91b9e352469d8e9d066e372418a8db89eff34146ec835901c637246a48f7d80ba38a27bdc47905b93db624f802d1ed93de623b812e9eef0cd42704f75867a13c27b9c6970c7a01927b8c32f1b913dbe0748d3a9edb07740328f6b9cfe05427b4c05b1e9d3d9e0718d049ecb12e40b74f639a0a065c6d04f61806a06ec736430387560c0a02ac055045a3c2a7afc491098138ce01e8313025e38cc74c4f5d84020acc11d4f5b8892387a7acc2951bdd3d5e24081469eab38b436084c29ea71b1c2644f5186fa0b7a0fdc05103a612640fd4f4f895a12040b8816f029237940a34f4d891a05227a5c26703953d2624681469e8f12640c4815085b700ec16d4391856a08ea1c5c39107153d1610680aa9e13015c7844f43820a0462349c6c1099116662ab8eab0b3219043494f4185560b1a76fc0531dd2075c76f4f3f896e05ba362c5990c821b1279ec1b708c93ac624b846d1d613cee22985129bf737ec25f4f398afe0e7a79bc0b50c4d381e2388067006e06fc0398e0705b93c9e3228f269e6b10bc08c42db86fa0b6a799c2b704f13cc66fb85b69e5f102c2f54ed780aa3b5a357c4e70d5d3cb62368152811702740454f2b88d61312794c47505bd3c9e05a807a9e4b0e541794f1b83a60542711c4a503a6388a370c1d30dc13c4e05d83029e1f10fc16e44c9899210fc263439d8d7e12fa19fc39d0d7101a619f8068975b2eac5d6840683db0acc0f64f0d8b920e9a783c49705fd3b0602881d30932054275fc46d098515662eb85590ba93a964e7824b13953a8623584c89cf712141784e7989ae170c2e4855f08c91b8603e86e102a135366aa817f1a99388e71181549cc708ac06b430b89720c2a1bbcde906ed04c608d81309c97126473d4e1988d23c4a6eec4991cf11bb624c8f0c8dd7127475f459b80ae166a374c1211c311b8e2ef8ddc8da7016c78746d1862e3c0235ec0491e0d1aee11786ba8d6b013476046af859a3a92353c2cb1d411a9608d8e4a8d471764731412b823604aa097c11b025d0b6616482d885b70b2416d42e185920b820aac11d02a9053e08e814e86030b2c1804151823a054217ec2cb05f90c0e16583028d170c7478d46598d161962341c6b50d4d18f6341863c8c571abc315469f8d5e1a7a324c6af0c911a0636986a48c971b4c35140818dd20202320c6d10dc5188e3768640801b1bac00644478d7a111a12cc68104b102063258080801b188c006462b8c560032791c4b104513ba60298ee89d87016476146e586321b9274bc11f1d2d3a362ee8e8c825b11cc0964e5785a2395a2f8c5d90be1399e0c98e668c530b34314430780ba0c1a728c2cd1ca1389e02e8e269c9f12b4727408b81ee022a2afc5dd0abd17ee2ed85fa8bff176c2ff46018bb618020b7c12102dd05b6090816c86830b441a0410381e6040a0a5c11f0295052608f8148828b047c0a24147823e051a0b5c12102d50bbe16682ee85eb0b3417a44f18bbe13c22f7c5d90bdd17b62ec85ec8bd717642f5430b859e0c2a083c0f5020d17ce2ec85f29e430a342f142f1859a0bc2176c2cd05d9385602d8e14878712d41e14e5d856e397272fc5db1cbd382602f8e089c630b347184ded882a37b278fc26d04ce08e2757c02908ae05ba17dc49705963abc17d4f1d86da0f12732c31d1cc9073e2bb862082a7126408e8e7702a507260e4825f039d3a8e18e8ea29e37) (ReplayFast.packedGroup 6 0x3e46008af1180a2e8c3bc81c106aa0b34014812103ca2f243b3871983ba2c8a195c26104e6072c20280f707f603e407a877518022bc43d88ba303821de41aa82cd0052048422c87191792392c0ba832b025a2fd432d84a500b214ec0a8877d00f22c8a725c12117921164228873302fa2ff42a38f768ef32e8c0e080f701f21de41a28bf1059a00a4090845117920bc419a8ab5034a05ec39947b195e230041308273039603dc07c811f1c6e1e0c0148bf102ea0b3c1a28471006e2fd43d882dd0d2e2ad431e8e4a8f630c5455a478d95da2b7457481d3037a1d9a3c1c0f701f23f423bac77504c209cc0e5878d01ee03e43c181bd037e2ba408f8029037e03e407b81bd15d238dc1fd840506aa2bb4139826903c62b743d881d309ee1e923d8c45d08ae2bb4139826104d20fec0f18add0a6e074c2a48e050f613f460a3811f089e00a23c1c26104e6072c3c687750f060fec20283551fa11de607b80f90ef21dec0144fd184e603dc13480f901ea078c3b3871b00521df438c8fd10ef11c6e07a877f0ef61c6c7e8c079164e0d1456e478384c209cc0e5878d01ee03e41668e3700521e0c7e48fd10e653f267e48177031a2ac27e4cb9f03022ab23c1c26104e6072c07c80f7059a00a43c68fc90f0611642288175031e05dc19f8bd89f9303e407b8e37173e03e407b82cd005238dc1348fc91636074c3b3478381f203dc16680290e6638dc0d2845f08b209cc13485471cd51dd6130827303961e3407b826901f22c0c5ee8fe10052047c22c845f176e06ec0bb87331fca30841958c3d0efa3f9c3ba82f91fbe1e0c3348e2d1f323d8463384770a8e31fc29985a50b8a17fa7f3c26104e6072c7e8c45f08b2118c07b80f91fa21e2a195ce1f065606927f2c26104e6072c5ee811f176e05dc58181bb0e66352432d853b1fbe30f471581a49fbf129402c8fde9fc3098413981cb0f1a2f7458182cd059e308461e8037094a01647f28bb7037611e40bb8e6d1fc2196a7f2cbdd059e30f402c84a5059a308401b844f028e05d456483151fc7019431a8fe18a763f7e78d8b329fbb12f40d4478d81ee03e40908029059a0b3c227878d1606308461e80371fba2edc0a38175033e2b2463383211f3f013c7cf4fdd9fb206345644fd9859a308423c8037059e30f456483151fb1392e02780648f1b0fec20282cd06aa0b3c3bb81bd08e61dec7258af515ee00f43c68aff092e0c4c0c78f550d491e360de878c9fb703bc57d4e4b868a392a3c6c5470f193f66027863a9c9706f4166878d0a9230c23bbc44f059e0b3472581bf0ef60d145d38c15028e067c55c8c1d06361ddc1b3878c9c9703dc0798af515ee2ba4238814702ea067c54e8aff00660c8424b84c30d82380c16f837901d202a4570476b960e2c0c234826104e6072c57880f704d203e457681e503aa1d9c0de8ae9023e38dc0148af5059e2bdc02c83131c951d9e07b80f90ed61d9c0144fd7837a2ba27eac03f153a03a457046a388220a643514fd380da03fa7e8c4dd034a047c014813d08c90d2e036834b01fd3f3e2428483073d3e9e30a8fa69f9b16b406783c89f97177c27684069f93048c09081e29f8f02942bf83a49f8b031c06680289f6f08747db4fc3836a07a22c1c50309f611922b9c5730b0611927e0c3fd079122c620f842111613b362a18ecc9f7f0a7c2f74fbd87a60e127ddc4171f4d3ee612f825b02b2078a7dbc48b02953ed615d81eb8b4a17fa0f3c1eb04ce079a7d9c2b302ae3c7c0f24fb1852638127d7c3c3061608e27d6c487028d3d460468f509f57169c2ff4fa98916121c2f94fa7853e38127d2c6171f4715e42f74fa182c63a4a27ec50509fa1192143c2870ac6178a7cdc20104453e4e2bb8f8c9f2337842f24f8d853a185c7c5c40b0bdd3e0634183469edf12cc0b646ab8cb21aaa7b4c28d09e617927b3c13304413d8e1b683c69ea315841114f31895e3cc2794c4b504513c9604980fc9cf709b40e34dd784ce071a437c4f710dd0406036810085070ab40f4410185ae04046eb834c82030a0c0368099020138866fa84a709c1376e256816c86970d2c6ebc6810ca91a0e34186f69b9f13dc72d806d0dea1a041a54dc9808239ea6dcc15703c5264e4a985231325368624081449b0b260c52f806d10c124c6498807911f535a602e8e209a9311e47b04d3b83163452691c18b1ec1345601e8f791bfe3aaa682c0850051197625281508c7719747b0445b806601921dbc0310cba3e6219fc54709c10ca61c08f28810318ec33740719ec60ca46c28f6700e2129424c8dc91bae0174715407181023414691804900e236e401980650c6a14ec1948d851e363682040c0810c6a191429d86371a0a01c46dc83211bae0c7c6e783151b923a746a4803305920ca46c2811d1a4601246d08d1503a60966033814f03b701ec05f8626810301c46dc8d050642375c0198d2300923e02038cd151a7601041948d851a4634140408dd7031212640ed833f1bb611ac0388dcf0646076674884c680e302046eb8d3b0082076c19f8ddb08d60ca46c284991a0a06246918067072a0bcc177848d068635a4038866903b101c6682802d0c4638b4038812f01f63d120edc30f03b507fe22a845a83b70ca46c28d051a4602046eb84990312131c31a853b03b31ad46d04081866a34ec19b8dcf1a0a))) (q (ReplayFast.packedGroup 6 0x1d4195802b03fa25e457b84b112f62bfc234819b13261dbc7168e1f0d820c3c2644993807e2b842588e1f065a03ac57d497b83fa25e47158af692f307f4195802b12f62bfc0cb897906322bec2e58b1292f300ac4bd8aff009e019431b8e031c5a25e457484730edd25e601580f701f238dc01f8af515c211c4642832915f61724585476f8efa39b457441fd80ea0cac015826104e6072c0fe876f12f22cbc4bdc04f08d2066c18d8f9c92f3013c16581bf0056019c4bc897b183a010c0208bb316be046c0c6812d12fb196c32f800d0c86023c037497b862a20d24bcc46903360c6c24b81d88edf1dbc0df8c3912f2010424d4979880a0fec1aa8c15068a0c844bc836712d925ce1a2832105b91dbe20283fb0962387c187832706aa1dbc0df8b27068a0d9c4bc476f906a1dba4aece7f098d1dbe60e819b06ff3d4c26341fd83fa06342398f610cc608fc03a832b005638ac1bf863b098e1dae0278b2a86ff09843b581bf04e6072c1bf83150edd25660748b5a8edf1dbc614804101d22daa3b7c54704c2049c137876e86ff09840df827303960dfc4a5c5cb18990dfe622812704c20fec1378401186a0c7c60a8041044e2d5c1d1821506fe25623b5c5c50b9203bc6314735868639442a385c50afe25741078b7083fb01d40df832b04c209cc0e5840501ee0fec07c81fd0e6a068471b803f02720d544a58973068a1daa4b9c0f31082255c0498b5309be17244b6831f16b5252e1fd840506aa098407984010be60e9c4a58957108225ec4ba895f8ac602645b5494b868a30a45a98547042625723d8cf7305b91cd60fe81bf00ea098413981cb0e6a3f245e2854511d51cd6195826104e6072c20280f707f603e471b803f1b420d540df826104de065c3d841fd837e0cac13082730396101407b83fb04de03e40cb873503fa38dc01f8da106aa1ec611188e50b8a0d1461841fd9636019c0fe4735833e01d40df832b00562c6c03385470e6a18dc3118073068a2e9c19a87b08e6b01240cb802b0e6a01923d8c34306d610f45e241fd832e06fc01587b10c6e188c039834503f920d61a28e068d9f1b3c71782dc8e0338b433c462b9572010c556407584e609a40f48074893703a45ab41fd974e01040748b4880eb1c040fe849b155a098413981cb065601d43be862b03561ec431c867b00ee2c6a3d8c02b080a0fec200873500ca013c02580ef175a2dd474e8bae8e6b03a407780e316922ebc5ba80411d3a2e9c18a8baa8c57237c0eb8b1a89372ab40ba8fc9033605bc2568bb283fb1c040fe81751f9206340c7816f095a2b120fec49b04c209cc0e5832b0e0201d4272877d08e604b432f86cd09f219ec03b81f703fa075458f83430efa098413981cb0c560afc07980f50dc70da408c462b81e609a46c289930c06169c374449b84c209cc0e5832b0e0201d43be83fb080a1004371802b15d22a74239818d1cda196c29d862b09362bb4290c04d1d59126e2728ae908e600ac0c68e6d1c5a1b0432d811b002a005c130826f0e6a2bfc2568e130a422bd4164849b0c4a1554232847d09a62c2c3b7c2210422257224dc49b093a2c3c57b8e471fb51486574811b002a005c130826f008211fc570821f08ca083c2aa876f128e189424d8521161e16c44af47358926130c190831b06462bd457b8afb00823dc457080dd15c918ae13082730396392c46f407783ae07da03ac77d17762b3403a811b160e00ac20280f307f603d40c6812d0e6a237c41a88710cc601dc5b3804106aa30941a288e480ef2c1c59b806700ee023c3154075960e05d4096865f0c8601d40208acd0f1b03a45b34075960e00ac20283fb01ea0d546128345129621fc20283fb080201cc03a8e348e030cac13082730396101407b80f307f603e471b803f06aa1c046128b07159a2d9c1a281bf10821e3409c809312ad1e36472818103362f846358777895a05ba380c3fb080a03e407b8e3706aa0cac130827303961c047ea81bf0eee0d144a58779129609a40b784b70c0625f429189728eef06fc55c8775179a05bc25c84ad182a3074027831b08d2066c7c4477583aa060446f4701807e03e407b8e37005604e47ea870115721dae0748b528e370ee411d4701837e03cc1a284711dde252c42089570d9e075471782dd05c202645a68aa5033e0c845af432b84c209cc0e5840501ee09a41fd80f906561dd408f81271c6e1e0c3d8802906aa0b3c38d8701037e1ddc5838af515ee2bb43b581e503aa2bfc3d784dd153a0c543d14701859e0fec202835504e603cc1348b0318f6308461e878d03ca2f740ea87a500da1c023c6c49d006e05d40cf8ac918ce0c54027876780ca3be475f471b84c209cc0e587750f620cac134871b18f61e340f487668f1b075c599471b84c209cc0e583fb080a03e407b87751c6e0d5408f80290f62049c19582690eee079438d47758656098413981cb04d21dd43c681e90efa03dc07c87671eee1c6c63d8bb703aa2f74090802908ae05bc0ba8fd88e371d9c07b80f90ef2048401482cd0e353dde3b38b071c97075c56e477d8efa3f5c581478d8eea0cac13082730396101407b826907f603e41aa82cd005204840f287790ece1df43c68b028efb06ec0df8bb68ef31de40eb81d317c11de620283fb08022c7c0ea8e348eeb0cac13082730396101407b826907f6) (q (ReplayFast.packedGroup 6 0xb47cf476795f61d9c3174bbd890a38ba4a4c76b0c5e0b940cd8693097a01d44a4802d177a3bd47a28ee1175d3d1619689231df7385c0d24bbd892e013c4d38065175e08fc36384c31d7e119c2358ba7177a0ccc1a98ef987260bb24a4c62f03362bec574846f00623b7c317819b0ede2c1c24984c31df2252277ac19b080a0fec2008bad076e01245954ee183360edc0248b2c9293019402589488ecf066c3b382cf01ee03e408f8029007e2f1657080dd12933024572476781ee03e457b8edf092e013c71b8af500661d9a3b5c2e5129201d42a785430c5e066c20283fb08021dac76f8bc5175a3e3c6204bc58336269c5e24edf95d22bdc4d3c04f1f0d1dae03a85430c5e066c07b80f91c6e1dac57a8b0715ee00cc782804f1df91dae07c80f71c6e066c4d38c251882125c3b549a781f203dc71b819b09261dac60a869b164d1dae0168ebf0d8e08fc263876b00c9252603a85430c5e0b940cd8693097a03dc07c894915f631642498f8f175e38dc60c8ebf0d8e08fc2638b2c929301d42a1862f09e60cb413980f304d20d8470f8b13097207943bc884711e6269c0d28139026a26544a4828506950b9603a82e51da7153c56c42e59da60b94317869315820cb4566827304d22a840f481d713613b4e31782e5159a2a7455e897b95421a6e03383591dbd0b96317819900ea2b641728ab90d262b0454e862f0a82139c3b78abd092e39fc56a869b12f603dc07a86a706022aa474ec3ab01a91a6e01b846d0d361a7c7018e2d0d8e0b744b88f0106862ab456884871df539fe2a084af1dfd392e0298ee09c8f17fc2994971831e3e62172ca9d0c5e01d413980f704c203e471b81c5155a06ec0c78f8f159a139c172854115b10b9624282cd01ee03e428b89710f160b9401446938c5e03dc07c869301de2a7455c8e37155a063c7cc8e2d0d8203e407b8e37155a063c264451d80821472717c3531d991a4e349862e97d338bc25984af17d138be64684b717c136160278300982303dc079803f01511a4e23680f701e6066434984c51cca1b047018e2d01de2a7455280371a920b7c7558aad06f22b4401f821d015d1a4e0cc86930932125c0cc80f701f2380c716868b01de2a7455e8ab1154a35240908aad007e0b3c014497995aa3bfc56c484189ce3a02317c9790c5d1d265f88735890a304234bc495098918be4208bfd0c5e067455a462f90822ff43a4862f17f201d4139826107f61a5c1878ab506420c6c5f88bf5008601041a981c516a20bb41c9873508a6146c28b854f0bdd302607b80f50776035234bc84117fa1d240158bf9156a1a5c032823f0d8e18dc7168c0917e211b42628493092e30143b78bf49813010c0208ba31cce2d4234bc04f009a012c5fa8bc916fa12e4713462f8e9200ac5fc884117fa01d42338449090a121c2418bf1174630246c28ab5008a0c84717837905be1a5c3178f789c5f2ff455a8321174603cc71786631e8a04ba717c23f00ca013c0258bf51c4e2df26c2c19317451d2607c80f717f21d2401482cf17ea21045fe8075190a2fc41898ab5009e11b457880371b0a0de416f86970c7a381e0ce806496af03dc07980a88e9301d46428bf110822ff4578827304c2047c0e2874906422ad23a4cbfd023e2e8c0908bc902fa03cc0d287490e662d5c37f4d8581ee03cc55a80e901522d42642c485066630461a982f0981b08bc3e8462b8b9218aa5abc06d06b61d32589c0f701f23b4a4c9c31f0c6e18d47018e711d8a1b9460485bb181925f61ad84e092f303bc55a484190822ad40778bf892eb14fc2738e7909c1239613083fb0a9a0d4c2e485190c57172c2f7432b845e23f2173c577074501d6195807505ce2fc40218ba3156a0644195807518022bc41738bf10c56010c0208b51005621045fe8ba3025a198c11f8ab511ca1cd45fa804f0636019239ace270e6923965fe8ba3025a38b436084731ebd21062e58c108e6b03745be462b956a010439a8b5085cf01d45788c0106560b9c0e0862b17451cd60758bf885cf01d419582e70c5700fc55a80e916a10b9e1fd840505aa0d5403a8af118020cac015826104e6072c55a8ba3068a11c40c8812d11ca198c0d58e2f05ba0c3c18a8e2917e901d603a8ac900ea0cac3158c2100562c0c39a8bb7007e0b9a3b7c32d1e311cd60c68d490cc608fc39a8c670ede30f4027831500c91cd60c68d490cc608fc19087348edf06346a48663047e3bd439ac4c7166518ae0208ac905cf03a45b141fd81d6315203ac76f04c209cc0e5832b00ea07f454e81bf15820b9c78c8abd10820d143158ab908e601044bc8e2d0d821cd4562818f092e0c5c261473586860fec2008e510e6a0e8a420c1fd00ea0cac130827303962a743b782e71e322af456081bf00562104315897912db197c3218aa110ff019c0394841880a0fec16a831106aa25b2173c32b03fa2a7420283fb10820b541a2835505cd2106187862b157211cc19a8327158a2af40c784971eaa04b2173c30f065607f4130827303962a740df8aa1106a03cc4208ab900822a94173809512e91dbe0fe826104e6072c54e81bf080a0fec07a876f05aa0d141aa887f087210844bb476f865601d40fe8a9d037e00ac3158ab9023601044bc83331e322af4165897b1542019c3b7497b80a62a824bcc4731a451dbe4be8aa483fb) (ReplayFast.packedGroup 6 0x117c22e80290c72171456c46899cd201ca31ccacd04e609a431c8aa103d2075c568826104de05bc0cf8aad044206ec10889468c732ae45688475159a09cc130826907f609bc2008ab103ca075455080510c7200fc55283a704461da231ccab1155a3f247b086891d5904c655c8acd04e609a409884e303ca138c55881d515b217a408f8ab907f6100456882db0c7200fc09c8aa5074e1da61c08213133118e62a680f701f21ebc01442db84c209bc6d082db0f05138e130826f033e36843c1857905b700fc1114131959a2ab40c5854d08f62ab416d83430a2e138c23c81bb0236178401b82c904c209bc6a4865b15b217a431c8ad104421894108849d02622af416b832f12a918e62f48ad10aae16fc56a42db88f2348c0dd803712d902be03a84e70a8602bc31c82da8ecf1d9c18c831518311d9e60a831f186918ae13083fb0c551b26018802d15d118e623d8515094e098413483fb0a6618142f785bb0bfd0b960c68d4885b701d40578bbd00ee18bc57f8ac5183a00b40cb82db17663524331823f05ca131c59742e5861e0c5478c8c3885b72b140cb82e505b6124425884b31afa2f6403286c90c690b6e16d8049165d0b6e2438ecd0686139c2a18515032e2ef460e826900ca18dc70182dd08ea31bc2f4876716be0b6c62885330c7217fa3b3c03f1f6d1b2629d86b5165d02be03a80770c5e09cc13081c50d9202bc57f81970a860b943b3802d0ed212bc77f8c768ed33144243811f0a86139c134826f080231cc34c8c39059e12c478c84650a66157c2ff85e906b6144a34cc04f0d321b923b3c0f901ee38dc60e84870ede30e4016876718e6065c250804f01ee03d403286351ce21a9c6c28e9d17151d9e3b78c39009e00b42a184e70c711d5e2a18ec88c7309841fd85c10b7a31bc2f784750a26065c1a187b0815f1b2403b826104e6071417281b9015e18e42e187568c7338ac03a854309ce18bc13487650bfe172c2538afb186a00b4027819700ca18e433d8e8703ed1d962538532815f129c03b807509ce150c1308273038a0b9413483cf0eae391c20083cf094e03e407b826104e6071471b8075090e047c2a184e707f609bc2e2839f0abe119429980170b8a129c03a826104e60714243854309ce181405785128eaf129c03b807509ce150c1308273038a121c17280f901ee38dc08f83fb080216fc2dd839f0bde144c3ab8029015f02bc6f5897c815f03dc0798149015e137c3f787f90f6e257c3844757894e047c00b8ed08e03167429946c98c5e01dc03a826104e6071417280f901ee38dc08f83fb08022ae45628e2b0d922b043808029007e04fc55283a106fa1d945608abd01e6100456a83c5075a27a404988648e031b2471584a701f203dc71b87011562067c0b887570ecb16fc56c475781ee09a4137840101ea1d561e280d504751c063648ac1157a1004380875515aa0f141d6817f0ead1d565608ab907f610042dd839f15a205fc1bd87548e031b2456081751d6a2b5473f8ad88d93129c243811f0a86139c134826f08020ce42e184e11c9e2b5411c8e79181a2ac2172c0f901ee38dc1878f1905ca2af455c8ac506222b0432fc5cb15b10b961728315063e30e44a58c3485cb305460e83191832172c618407780ea09cc07b826101f20b9403b865f1c6e07145de465f861e3c6424d832306420c6c717449b957a0c4c55c407785ca0c3c317807504e6098424d81c50cbe0c8c190831b00ee2bec57a8af706a637245e240778d2601dc61283531b921e32048c21511c101de0cd86c901222ebc03b8b2c8d932e9c03b8b268123066c130826f090a32141a9804105da0e4c113809116922c5c03bc1bb1f321c0403b409184e609a40f4819b097a03cc04881bb1636075c364806d0126265a364cefb106d0246016819b0d92188c71689711636019c02481d700de1d943b489470122189a364c67901ba01dc0fb8b191ee21de2349c19b080a0fec2008bad188211bc7cc84931c5a3c5232fc49b0c5e2a745668aad0376063c7cc865f0cf601dc550449b85ca18bc03a827301ee09a407c8e370d262b3455c8313157a2a840f481d7093605d40c18f651561126e07c80f7023e0b3c014803f154a03cc769849a8d2703e407b8e37023e18bc03a819b06420c6c60a82cf00521a4c2a78c308d2700fc5a98c2504e603cc13481e9164e075c24dc8fb109204e4049899c85cb18bc07b80f90d260b940cd89491c6e1d9c01689590d92126c24b804f00ca18d411f8e710d8e1dac75f8c248ed73c147748b268d932564172862f0d2625243b380f901ee38dc3b5819b18523044364863d181130a6317827304d20cb470f84b903ca1de44d84c1198b23c1460c4c09805a131c0328b2d0096302458c449b805a03e407b8e370336310460a8f0508da1b0470182df06f2304424d49598d2603e407b89491c6e30a471782e50c5e1d9c01680750ed6066c77089590ede31242598bd1009a019459586350a761af2624c46d1dfe312424a8e91098e2caa4acc69305ca252461480f901ee047c61a82cf005200fc4ac4ee189ce121c08f82691dc230d416784b108ca383429985af0bfd3b863b78c4c9c5f30643b78c1498530b94317869312921d9c01680f901ee38dc0cd804f00ca08fc3638e2f18323a642358c290b8e30c2717c2e50c5e1a4c4a487670336)))) (q (q (ReplayFast.packedGroup 6 0x18ac0e881d7159a1b440e58ac9037e220c03c897e8da312cc3ab465f89ce09a4137847b1d02168411d462b808a198c558805b15520f3c20082f7078e18ac0b1865f075e2a7455a827304c203d40e58ac9037e258405c88828cbf09cc13481e9008a056402d8a9d156a011c00786d10cbe1b860dd8fad1559197e5de8ab906222aa41d783cf08020bdc1e3896f0cbe3bac19d46d184e609a40f4854309ce01140b3815900b62aa41d78a9d008e0074007801f04c20fec1378401037207142438e810292197c28985730abe3bfc2f7465f86860d4c55c8037062221fc31f86431ce21a4478783008c57011402d8aa9075e0f3c20082f7078e18ac5668359136d18ae022805b15520ebc1e7840105ee0f1c3158ac5062e26b41b389be8c5712cc1e7840105ee011402d83c715520ebc4db8aa9075e0f3c20082f7078e2a7455a865f0c5626b2331cab502fe01140a6826904e6078c55a81d3094a2a7403380471e361b84337853b06b21a7c35f8acd0cbe3af456a8663158a1b4456885b915b1198e2a385390bf22b6232fc3cf05ee2a7455a827304c2100418b82f9158a151c25385391d92072c56481bf129e18be2d283c48c570cd42a38ab909c73b2441a8ac8861310f42f742e78626125c75f42db95fe06ec5d9407780ee2bd209fc40507f6100457b81bb175902be2738ec6811f18142f7407783762e9a03ac21111c1012623d84e70a7e18ac28a404580ee18bc057804515fe31ac5628075009204fc5ec8181009a3ab4334866f1c5a08fc597808f1626010401f8c1d05ca2eca09fc2cf01ee03e409084b90052010401f8c1d176606346a48663047e2cbc047c309098d012603a8077008a2b143178aff015e31ac13980f704c209a407c808f03d22cbc0eb813f009238dc0e28bb303763bec46f40498c5e01dc0228ac500ea09cc0578269011e07a409f8aff165e31ac5af8c1d0092385c5ec40498592019c024802d023a3db4756831f0cd23144313830700fe2e2a09fc17503023d945ec408f96be0cb40758c5080eb01dc02280af04e609a461c81e900ee011456280af18d62bfc317813f024201d460e831505cd01d63178aff00ea09cc07b826101f20b342428e3706a600a40e28041011e0b6c628831905cf1a6c59742db86663be2047cb5f176606ec0c6811b009e0b2c016826101e609bc637822708ee08547b08957107e023c32d806b001904fe0578077008a31ac24e8ac5009e18bc57f802d04e603dc13080f917b206040ea81510cde08fc0328315183a38dc0e28bb3034a06ec3ba4045815e18bc03a827301ee098407c847b0a9a01140e28e37027e2a745668ab905b6138c55e8ad912f60c442e58ac085b72b3407c80f71c6e09cc13484ad095612a45898ab103ca00fc0ea865f154a2b5455e8ab907f6100456083c507420df41d689ba827f09841398045038a01d42a6847b015e18bc13481e905ce04fc19c82db1c9e13843bc84ab11e606043b7413f85ce18bc13980af04d207a403a854d027e12b425587790ede1d540c088fa827f0b9c3178273015e09a40f480f901ee098402281c51c6e040408f80750a9a11ec07983fb0802138c3aa816f0ef21cf4014813f007e0e843b78181009a20dc476806511ee18d404c853b16ce3dfc58b476f95da2f845e8869b163d1cf63bc873d0f4e06045f08bd106b22c7a3aac0af05ce18bc139826903d203e407b8261008a071408f8135033e00a43bc863989be1e8a271c11f01ee03e4167832f09c50b9e07c80f704c209cc02281c51c6e047c03a854d08f60c3c1738767059e12ac271c029026a1382173c0af0c5e09841398045038a01d42a6830f1c9e1de413481e908f609bc16d84e109522c4c2e58239027e0b1c0cb88f111da090c47742db80ea15341308273008a0714057862f1c9e1de413481e9023e03dc13780f9026a04cc01487930b96170c16382390f36090c3cb413195ea2bdc57d8ec51d7a2c2c2dd8b0e820300b40198af4808b02bc139826903d20404057807505ce04c43178e2b05b6065c3bc804485b703dc130826904de100407a84ad1c260b1c2df85cb0ea9011603a82e7026201141ad835f1c56138c16d8767034223ca271c0f701e6100407c811f05b61d9c3d18847135e23cc0148139007e2654707809313560f745ad42db84c209a42e582c68203011407980f506be0462022c07505ce04c4317819700ea153428c83fb0c7203e407b847b0a2e117422f802900560b9c09880af0c5e13cc13980f304d2100402284e3007e0b6c09c81e5074e1dbc3bc89b112a621244ce89b5020226f23b7c30f06720cbc3b786370c6a380c738878d0f061ebe0778c188f1b31146448ee916751e0e1948ec516b50116130826f0c72088403a82e701f203dc2a6847b0a2e117422f8029008a14641fd80f3080218ac1cf80aa8edf019402780ef186918e6134863900ea153428c85e904c203cc07a8365058e04623b4cb0f185a0b945e0463980ea153428c85e901f203dc23d851708ba117c014802b08a60b9c07984e10b9205d42dd85790aee18e427180ab008918e603a82e7026202bc3178769191a2f8459b84a30c711da65f6849f168218e602486b50cde08fc715876700c90b9e2a6847b07f610041a983351b920bb428c88e505cd04c631780af00ea11ec2a68a9d0262145422980f901ee) (q (ReplayFast.packedGroup 6 0x16c0fc41fd8ede2f220fcc185032e2f220eccfc917922e8c0bd8ab4829f16d412040bf8c5a3bc205bc3591c9502d6257853680f32b2405b8c21017e2edc23c8079061e07e461e814f047e1b1c05a833918ce065474c414f83f230f402780b7184202fc5db803d00f20c3c032818d180102fe03c814f007e2b245b180bf187a0cb40fe40bf959201e418780bf18aa0ce46338497042a18d47388d850756053c01f8b631592003c07b80f503b1085603c80bf18aa0ce4633814f1592013c015830f1c0d076606e80d5171d02fe0a78ac9007e02fa0a7c079029e319c19c80b51591053e564811f00f203dc07c814f187a0b3c196802918aa0174221414f8c56125c05b8c2108da01e41878b0303b22cca05fc0eb16c502de03c8ac9066602d60778c5480f32ccc05b8bdd00f2166c6108045001e09cc130826904de02d45c7805d159230f418d831918ce315419b8ebb16c631fc05f8bb7039a089c10a8c0103c6074c3be8946817f0cdc139826104de072c1118e96816b2b242cd8c21008a003c06e80e516c602d462a40b780f2166c610804500be016c61e8ac9171e0c6c18c8c6709c6315203cc59b18420114023800f04e6098407a85b11592053c02f805b166630f45c782cb1802072c581802d098e019c31b86351ce202fc0ae80790e42227405b8626817f238c7a4877c80f30b2c023815d02b201e431384451dce1e7203cc0bf0182267c03c82fc829f2ccc5ee8ac90b6201140a78b8f00ba30f42528c011606257435a414f97ba2b242d88045008e300458181d3005a131c033814f0c6916c6564862b0b62319a315c19b180116c6022800f02ea09cc1308c01039606347ab8bb68b3730045648197008a16c4564803318022ccc02f8c3d0b36011c03286370c6a38b47388ee918f618ac21f849718ce151c7278bb70efa39b2315c0450b62017c61e8b330b362b24019804700ca18d47388ee918f608fc363805b171e0b5420283fb1e12315421c862b06aa0daa315c5471d7e319a2d8cc010b3601140238bdd159200cc0c085b1187a12947f145b198022f7456481810066166c022804700ba2ccc5c781d300ca18d40a780671605166e5648315187a07e6022805d03f1155618a82fe8a1703dc07c812100be00a2271c33701ba2d8a221c0e5171d053e08e86450a7605440a7807b088602fc006449b851a1792181cbfd06362fd20fbc05f1ec902d607b80f31d6d01ae13082730396142c134804500be078c02e804701e603d42a1854f06061de401681f710e620dc39b873b11ea19e40358627016a2e6a220cedf15fd0d5e21c8118860701140238aed02562c1a0fcc0e3171d000e0018aa082cf3bfc058412b83aa199c756407f88f6007400f826f0802129c4ba4003956a01140018abd00be0174134827303c62ac40e9807f15522ac4134826f046e05fc11688ee80ff000c55e807f065e01fc0018abd008a0174255840104522b642df85cb079101fe0228003157a017c0d4407d9c6201261a981ca800701f41818ab50006075c56684b303a218ac56082cb153a019c022800f04e609841378049033e2b1403f848d190a0ccc1798ebb03960e54111814a80ff0bdc55c81f90936138a024c04500b62aa454e8ab5008e1014139826107f609bc0e28aad037601fc55281ab066e2ae42e4804915a20884564835504220d144ab407f806a06ec08d817500fe003432d812a80fb2ad40018a9d04e6098407a807d038a2ab40dd818b012321c403c88e680fb0c0c55a800303ae2b340e88f6f00fa2b1411584b3008a016c554862b15820bdc54e801f01222ae424d81f9106a2b2427384870a6a3a042fa85550b62166c56a407d808a016c007801f04e609847ab865f0395000e03e8045060605643158ac1153a024455c80370005024654e8ab5008a003c139826101e609bc64283331d723aec0e58ac9154a2b440df8f49155a089c0c580908007011455a8a9d0c562b04181805b155201f40ac827304d207a40238167003a003c00f835706b6000a1abc2f703f22ae421c836b061e0ce441a8ac5159211b427384410cb61a344b88357155a0de42438b570a260524552857306522b42220ce710d4e25e20fccab90a86151c5648ac5093620d2001cab9008a2ad454e82f70c562b04181805b155201f40ac827304d207a402380030596019c007840507f60d0c1b083550c8e192443f863f001a110408d82dd03f22ab2324c1b90dc1191e3468691001a190c08d8073155a06e47d640038872019c023800f01e6000c03f8aa516ae3ae41cb837915722b4423a83571e4e1a320fcce4f09362b1203ec62b158210e4022830300b62aa454e8067008e03cc07a8119057e198c03e86470d3a07e4566849d1e2622320fcc045008e2a74033807d0c9219f41818ab5096607e47648ab5153a09cc13081cb159206fc4a646638c562b0421c80f501e6046415f80450606016c55482f7153a2ad41ac8acd0966198c06f8aa48cc710e400780f316ae3ae41cb837915722b4401b847506ae1a44321867b03f23b2456481bf068a21fa0fcc54303f206fc564435795720b7c170830f09360d0c562854706d50c0e17b8a9d00ce2ad4022804701ea2ac4030835703a61294711807d0456191c06b869d060518ae02286631562016c55483af079e100417b83c7153a2ad4139826101ea) (ReplayFast.packedGroup 6 0x1e400681f904e603dc13480f9027e01ac167850b065e078c10a87790f3e00a4023805d04d209cc0f187790f3a1e8413780650c6e18d429d864500f611145768b1f16f2024411b899e80f710141fd8401160e2f8471a8259172501ae03583fb080a100403c800d00ee046c60a8af700fe04fc0fc8045008e019431b8e2d05ca2eb431a86450a760b241398269165602d40338c4103d211140eb8bd100f6067c02d87371e6e2e0a035c00d00d600b4017810115c20cdc7ed413f82360402098c01f0ad501ae03c800d00ee01ac05ac4a709ce14fc13982691cd6011400e847b094e007c27384650a7e09bc20080b50abe15c42b68dd91d06145205ac01d08f6129c00f84e708ca14fc380409180ce076a035c091009e07e403286350a76011403f800d016a016c098849d00d504c602780650c6a39c473a830102622e4c1d7833918b104c61ac8b1906720ebc596409180f200340228091009e07e403286350a7601fc03b854d023602d402780650c6a39c4727849f0c6e38b470182f71ef21e342e485bb02621da46a48699183102d617b81fd0ef21972048c01d003e11ec273853f094e1194299826904de10042ce85ff0b8a157a03fc07900ee02445fa80b5001a07e408d8bf100fe0ce45fc8033027e2fd203fc079001a01dc08d8bf1006602445fa80b5009e07e4022806502ce18d45fc8e7100fe30147748b2282cf00cc09fc04f1326019208dc3350e6902d618783150e91024603b8079012202d45fc831f05b62fc205ac091061e011402e8b7d00ee003425580f701e603745a880a907ce08a2048c04516460b3c03b850b1792013400681f900f202445fc833100fe30147b68af08123011402e80e516f901de007804480e709a4304860080d7038c5c9400d80d600340398c3915ee2cac03c8077061e0c8417e8c1480ef07e41bf407380f20034243806b008a011c00781f901220c6c24b80b500b6046c01680651cea18dc31a823f0c4639c4363807316323c245968077166e32143b5407780b62c6428f807680e7011402d8079090e0074007801f04de1004033835900ee2e4c27384b30a863a0429b853302b205240a381b900e60d0c2898b9b0ae617e42af4077892e011c0a68079090e007400f826107f61a9c7848be9027e059c62c8c1918be139c2a1835300ed059e0a68be9001e01e46428c25185a150c77f8c30827f125c0fc8ebe8237038c57240b5892e0c6c0228047001e07e403c827304d2078c08d8101005a2bc456e8aed0d7a1bac3378b070d3e139c2a18c85060202d457d83ad161d046e0228061092e0c6c02381f901ea019431a853b1ce20c041d5811b027e2c7a08dc31b092e011402381f900ca18d47388301075608fc363853b0c6e380c134827303c6018400780f51dd2046c5e4813f9cc63b0a08dc1f9063601e41348ec10ede139c2a185370a7202d45f485ff1e021a645f28bd50bd232142898bcd01870d0c060c46d05b902460228047001e07e403c8bfd15fe2cbc01683b700ca18d429d80911716016c5ec84a50d69024603c8bfd165e2bfc022800f076e1a6c635804703f200b403286351ce2003403580b30d4e018463984b30122074463b84e70bf2150429a409180f2003c1db869b18d612cc2738047090e02440dc81470a86056429b4091805a07e477b806480ef059c289400d80d6011402381f900f209cc13480f51d061b2404880650c6e18d47168e71027e0b2c03b81d103c6058c02d8159001a2ff45d98aff165e2e2c08d863b0376019c313843f10e20304180400d8596011402381f90d92019431a86451ce2125c180822716362ba45ba806700f6030406187410019089e0fc89a6827f30e45fa813f0d4a2eaa03bc04500ee06940b0804703f21b2403c806b0122019431a8e71044e0c0c4d3849e86071d5c03c4227808a06940b0805b008e07e4364807900d6024403286351ce218dc716801d17fa2ecc57f8b2f1716352431d869b0d4e307423b8c6b18e61abc63740919d0601140078303076e30e457b8321182a2ef434940778d923a0c0358045001e07e403c80f500ee089c1a583b7027e2cac04888de876f0c6c18c831518a2321460e434b83f201ac3648077080a3a0c022804701e60fec20080650c6a39c41a583b7093e2eb21a5c83711be23cc1ad8289069623d21dbc6c9044e3a0c022804701ea11041db81bb01222cba24fcb1b1dd22eea113c30317ea2c8c5fe8c0509260d6473a407780d61b247418045008e07e403c84e70a862ef403b830317fa2fc4032846d0c6e380c16e853706861124766407780d601e42a181f91d0603d422088eb10f206ec4988b1a80d7011402f806b034a09a413981e3008e003c0fc8079042a0b6c03b8bd9173e2f24576822717990b6e193873480ef01140238077180a31ac5dd8b07184a089e19083b680ef1b247418045008e1114337823f00ca089c0ee88df093e01dc19082da893f2ff41908bf0888b127c756871902a101ae022805f035201aa221c32705f9089e5978321164d01ae0358bfd15e20114591805f1792011c0fc807908863db41138c0488870c3c19082fd17e101ae022800f00f2121c0a381b904d209cc02f81e303f2089c3bc806b11f50bf61a98e30844f09a4022827300be078c03c821589ce12c42a1853683f3000c0fc819701c62df20fcc003008a))) (q (ReplayFast.packedGroup 6 0x33aa572c31b064236923cdc2810f352b86243851a95bb38c417686290912089256ac47d09020882519c3dd07ae28ca568c2a70f252b360cc819702fe332a55ec11f15792b26178801508c91f8621387e08117080c0454ac19c622b02562c58704412b061d0821d073d17c614a85f08e731ce40f88732957b04840d04ab9890a0bb255ac5db04023cca3c2cab5033a061c3c24ab59a9a05e40c8878495632ac46b8819d198d2ac60c2818719b12ab60eb81d31afd2a960ee8d9a8f270a043c986e6954334340e08d528af734fc66b80dd1a59008600c80208adf15bc2bd4a9d888a1bce379827c92e310444b8464984a624f205ec0bd0c9129ce28785750bd9219e0498866943316b406a499385260aac4c949e9852600324ddc1dd1ae926d614085e49363335c66c831719a926be2cf85a909f9157625a855c911b2a5c446898c82cf0a740b349ad853a15b42f749ab853a09e209bc1370391269e243851292fb16944be499f8b4e180a320c6410b2d26761588611058d0dd61ba855e9333116422f8532932f10942148a7290cf025c43346c3850a37cc14344f98d8613e24cac11f0242068a006c41100191cd639a8a989327186416347358e6a2702103c207047525f61f38ea692f310544bc497b884e2a4a4bcc50d0aea17aa370c2b70dc125d6255846492e315dc2f5496f89ae06a24b6c6050e011e3615a878c87cb09b41f2496189be06a216dc22704da0b6a4afc60d0e0125760ab8f1f044d25661f885d6829312040a449578412253e2b78e8c929b11f42c44285850a026407e494b80863d324a4c2ad058d251e37b8631098d15ee2bd846492630b4c166839e91ef00fc73045a38a5e168a47ac4b30a6523c6237812e91cf003c05448e59cc2211a46fc223007e08822c2c2990b0a10442f948cf85d202947074683881e0d541fe83a6869b0d343418e5a8dd71bac4fe824d123122760c38cd0911b13dc5334069836a01a2441c48108fa089205ec0bd0172233a439c0cb1f4121c62418514813f027c432c14304490f962fc83e49093048c09081e481470a5c0514847843e1e7c0a34843890e145241fc15b03cd20de100857d0ae2150240dc5df1cf90f960f0823885c70db41f2840f05c60e7a3ffc0cb018a00a23dbc7b100b6078a304c5dd0c111ec60f481e3096605c2047c2990af2023a36dc40f0db509f613e82c08b1f0ad42c747af8ffe200401447a1856e3eaa3cfc21f0916088a2b9c2010ae51e7611084870c891e6e15382c08f2f0f9c37847939bc20b023c6c0cf020d19ce1588613058d070e33981c28f0b32ec0c98cca8d9b0ffc1fc83a08d871b34361478384fe1df604a80fc8ef3375c1634775812a3ef23b7c45708ba14ca3b5c4cb0ba91da61b9859f0ae2191a3abcd03031e33123aac201046d1d260708cb08e831cf40cc8ac68e7b2adc0ce8bfe8e772f2c0c28ab68e6f31e40ce8ada8e6b148c53d4217842e09e2390cd4701c633f238cc2010b4e08e2380c5a70429164612a875a8b1f16b4067823a8147104c051439d8b1e1644312839c8d7b08040a08de50bba1af2375c25504962442374ce850ad1198e15e86628dcf0a042f146e18b6a180a198c5790c2a0cc2368c27f04fa210a364c5090c2a07f235ec2011bca0acc2ef85408d6b04cc0e446af8afa04ec112413f9cbe149409f46a7835e1a9615d869d8a5a07a234cc5df036609e20a0c295028215f411046938c1a3922348c4db0266068a346c28d01fa37cc79046738ce6195233ec05b02dd19ee15b820109b2183472a8e490b4e18b472e85250a52085411c823b02623a0401380d48cf31bcc160466788923b72331c6e900b6041a32fc26d04be09cc313465d84da097c1104649943202ec4514647840a157a05fc0bf065119161108223007e051a31fc7850f0e119231dc81b103a119231bc5a51ca518b62be85ce8c5705640f346279be23cf413c4609840a09e22f8c2791be206cc2324021804203622d8c2bd0c05168e29884648aab0fc42aa459d8536072a2cdc52f1ee915ce15a82788147028c081456b827606aa2aac2e307491506232853502ca08e224fc201093d14d62d085ab08c90e4610083908a4f149c295846481f30c4c07c40918646024223cc4791c6507ee0c181fa80ff0c7403f450b86263ac2271c04f0aa9131e1428f24893f0a547b3449d80a23c6a222c2891fa507f614c81fc88830a3407f443f807a3dea202c0590cb9100620b8fa6876f0c7c762432980760ca21bfc0411f090d5e0c18ec08697015c353433780863d22198c4171f7d0c2e02f830a865f010c74b4303851a194432b80fd1ea23c8217ec09505cb0a3407e42db82ae3a4a137c4db0235096657e8afb080d089e1598db8842b0af42ff41fd8af217b20fcc2951cf608820edc295026639ec7b341678a2217c20a9c2bb0a5a17f20a8c5a30dcd04fe15e8e5f0bfe14a4373411b826606aa080c2bd020d03e624b846d1d3200cc36086bf1c0639c416f80f787a6361205ac04d1e8d02462368dfb1d8901fe0c38f2c80f739dc0a84079845a054a006c5770bdd000e006800280ef0164375406b807a11e4736400d80f201dc035807f001a01ec08d876680f701ec006407f801a01ac03b804500ba01e408d807b00fe0c7c3d7407f81c62e1a03dc26104d2172c16380f301ea0d5a035c07f00ee) (q (ReplayFast.packedGroup 6 0x313a3d1c551189d02060ba80810b7e313a040cbd3009a312c0408ece8c7309ac2ed827107fe18e418a87ef04721e8c26f87fb0fa208bc2c98bef0fe2172c1e247a397d6303c13a826b09b6137c5a081e5191e07543d147ef8c720c541fc83ff0b7e16ec2e184df073e1fbc632837b192918e631c8b63985e16fc6194639979e05d4767866f0d3e1b9460d85cb18650ede7ee811f158e120426789ed157625d42ef85dd08ca0edc26ecad70b7e2b6a1dbcab71566177c13585db04e2162c117823916c61f4431c84dd076d2d8e16a8a010b962b6a4bac5df0bba0b3c4ba4b5f81de31725abc0ef01d22d725a9c0ef17ad2d460778c369683176c3b7463984ea09ac28f81d503ca18e24b9c02d08d225ca59dcbcf17a6110c5ef4b3781c62e42597c04d0dd90ede2998ace80f3013416785df0bba176c08f89ed08ca119c2458b2f166601e42db83b9076d01e603c8b98876f12640268079098a2e045cb8b89076e1b02599c0e317190ede70183b6965f17742ed8b2f18ea307c2db831f0772314a597c5dd0bb60c8c1908c2f18362cb61dc85b696570c6c1908c1696470e545b04ad988d21302543cc5314c30c6c5614a53989e281e619831515b528065008ac3186e0c5460d4a0194022aec18c8c1694030c4418f8abe93ff170463c49ed8bbe177408f82cd091a11924edc2cf0bbe177408f89db08ca12442588ebf1c9a309a4f0cc7d1e0a308a4edc487091624ac24c8ea117cd24ae70c8f2b19010d5e738853b06ae2f8c7748bd2923730ec60f8315158d2236236846b185501ee0c1805900f521fe0de8d0a8a8b129c2a284e0817f084c05f407b893201ea335c12909521382321c29908163e9224ec2951bc61a6429b438f911a246c67942e18b7e170c1c782e1061e2cda170c30f05c236d21cdc49d10fe190c335438f8b7e170c094830f1256010417982f1071e0e6c1a789db15b62b6420349db81de31946318406925724ac67e80ed196124ae07780e91a71246e6d6831f1b8522364468cfd062a36d2446c311063233a2121c7430e8a090c39f477982f235d233cc02d0cf11b3e02686798302019226ac345006e1b3c77743fd9d52078a1e8c6791bbd07e60fc85ad0b4e295a0fcca010b4a281a094c1f909ae134426a81291246095451141298b7e170c2dd84d108fe135c0fc81291b6a0f4412a89e087a3246c1e889390b5a092c48943d187a20f54596893c825304a42df85c309aa0f7c170cb3319f904a626b847f09a216ec2e181290622276c2df85c309a2135c0fc89e1049227b42df85c30b761354240888d0b5a080411087791256062c6ca41298b7e170c2dd84d50902134423d847f09ae07e409483fd111a2784233824b13da08040a0825511d6374427b82e093db095448949e19236018c12689ff0b5a28ec1ec8cfc93b72cb41f0893c911b134426b81f9111a27444b8c2551209250e32882e4911b094c446492b88fe12046b28d5f063e3312446c4d709a207e4128891a82533eec0fe89710b3625e42f5840b111a28f451489d112d2288c48d8a3705ae04a41ed8d5c911b2234491824f13b12236446883d126a23ac495893d07b601b416b8d0e911b093c4fa89ed165e27b416b89e08ef3096c12e83c3061608da1fec1f909ae13445218255128507e623d84d1090213542dd85c30b7e07e41fe877890f3334c1888cd48ef32c8c3bc8b2704a6276a3bccb23022e2a5c1f08063197e062c66b43fd8b7e170c2dd848108fe07e41fe887914c20dec68481911ad90ff659581f908fe11ec268848109aa16ec2e185bf10f21de41fe8987149a0d7c1f08a8687fb1de459183fd14a6045c44643fd87fa103c1aa4a5394a621e2530cb3b19d1294e20f841b07c2296c2d28a5287fb0ff41fb839e930f261c27b8a60965707e423d84810b7e2caa324c64913e92cae5958d06967706446af4b2b832235aa43ccd65031636720fcc4d708f6134424084d50b76170c2df8b2b03f20d7c43c48e78036239a3bcc2910ef12cde0778ce90622039c67983c319712cce18a80e31b860f0c6a3487989a2135c49e8421021e21e2170cd651ba600f47bc8dff05c107e608b8923127a0f844958dd11aca374c27b821111d607e44824b2f87b636d2596c93507b210241cf836d12712cae26b85bb08f616fc59184d112852c9e1478741058d2c8e14985ec8de310241f186f089d33f3c28985df09d12c7e30c8fb095e315e457849e98c3227a22fec2bb0bf92c6e255822895f718544b844ff89fe3dd22c0c50d0b0217ca539cafb06420c6c6c4499782da05ac2248ea292d709fc4b5459b853a29ca1bac41f132d09ce0db859a8417082c1ba426184e6000c279826103952c662678e78955b01747d749318b5a0f121d2c57f12623f1c79c8d0507490f5e1eb83e107ba292a552caa51a2e347c0ea8d1a954b2ab45528d6e891f028c08c41438286123a58bc199032e062c660496b851225aa589c1211d5d2c3e32882fc96170e4c1114b07852a2c0e181826d03952bfe25c846495f7363418a8d9295ef2b94574cce315d233d257accd919a60c4c66a4af1853217ca3a0c26504b60882042c08501511cf63a0873c92d70a344b548478026080c04e884681170dc4045457381ea15ca3a0c1970e812b362e3822295632b345584ae595ca36bc18a8dba95db2b946718ae98626) (ReplayFast.packedGroup 6 0x15fc1114043846604ac48d8ac718760c640218a8686172cac55f8313157508ce095830f001609d41318233140201f419b423384660c6c1898043157508ce0958abf06420ca20c4c54d09c104ae1a5832f09ea062460f84f5023e12341ce8bdb00160cdc5ff818102550626197830f0646111c119819b03120c2c7548bce8617047c246839d179508ce16782f70016177c201827707f2047c1198337091a252c4f68e31190606e41ce855d041a1244258834306f20c2c1dc8c5b191e0e4c64585570ad21b5429d8305060e2e521dcc9ed09221304718834300160cdc0dc86c10d7e1b2c29d8ed5059e047c1fc85df080609dc246855d088601c462b8305060e2e42185cb3b17c6139427c8ad88467002c60d846b185608cc5e780db00be0c2c1158f1907560ee46138c2f092613042ab86c48467126402684c10d7e14ec785822b060e04d45c08233185d111e19782f7061e111c28dcc1b111a11ae2e38c32888f002c4a58c830afe11aa1a5c32f1576002c19b827504c6110c0e5432f865e0c8408f8447073a0c7455985dd0bbe0b3c23284b107f2100c13b855d15ae2b0c005826b04e20c1c555824104662b3c559827504d6079455b81830695111e197831d06420c3c08ec48b090e11b4164826b04e23d6c023805d00be2aac5598ac315962b4c551849916462b3c27281dd023a2b5c11b8134823b04742ab8233088e19c40aa432f89ea0cbc56344f5823e12044ba432f863e0cbc629434b83aa23ba197c307166504d62ee85db096a2cb2040c0db0e360c2a005c081026a0c3c7548135001602040cf8abf18760c8c1908c370653010c60b4135801602040cf8175069618e431e8c3b026a121c245813d027630fc62386a109921b04701832f06520de47478b58826b18e4040819f001618f461d846d17ee13d409a851b0fa11fd62a48c4e8fa330fc2ef84030bba0fe457c835509aa06fc1a28c430ef63a0228dc27504c6072a09ac081033e002c31e8c3b069618e401985df0bb21f443608e03065e03040718379068603a45c2851b16b2046c09a8e8e8fa3002c31e8081033e30ec0ba84c88c7b047c040839d027604f42458487097218e427a834b02ea18f43e88081033e0d2c08f839d091613d425c813d027618f459947d1966e1a8626486c11c0625cc0718ae68c7b0fe41ff8e27073e3a3c5ab463989ea0d2c0058081182e159625c80e301de2e047138c1a89eb0d2c0058081023e12341ce804316a10e762ef85dd059e2bfa1a5c00b0102067c2ef85dd023e2b1c55f82cf0972017c4f6846509163e540ba8ad309921b047018abb15863aac01b8a9e805f14cc2a48ada801702040cf81750bbe17740178ac70c72132435f8e7100162aec166848d1d0213d2005c081005e002c5618639033e0bdc1fc83ff05aa0cec1a5848b15a60e7c1bd8a4d0aca175a1a5c02f0102067c563817500160bdc16a833b08da18e426486c11c060b2c2ef85dd0bb6047c56d834b159615943fb8a5b0fea3a042328acf02be12dc2728a05073a2b5a2b2cac702ea132435f8e710a9213d21a5c54f00af177c2ec851306862a7c01b80c0801718e4040819f005e2b1c24b817500161a7c3638f2b15a6171c56d400b823e17742ef800b010200bc0cf8ac70c72015c555834b0aca1194013805b01b22a8c0ab8ee90ff62b3a2b2c4b309eb18f4567434b892e0eac18082d980a62a8a02bc639005e0b62005c081033e00bc56386a1157611b431c8497156e0b2c0ba8487091604f409d8acb15a624ac3608e0306522a9c00583010756015c55582d986962b5c2e08ada80af380c1948aa70dae08d40418ad7015a155c1bc856505b20b7c27a80050d29002e24b805700161f4455546a18c7202040cf802f158e05d42ef85dd059a12347408acf09921afc738863d9dd22a8a021c26304e20ccc02142ff85fe320a31cc081033e00bc563826304e20c3c189831715762b0c021c04319050bfe1ca8b0a805f0bdc040819f04c609c401782ff061e0c6448d8c8318a6010e1c983950446010a17fc081033e00bc02782f705fe1a8431e8639005a2c0217fc02f0102067c17f85df0bba0b342468e8113fd0bfe040819f005e013c17b8c1f006618e431a8e7105fe27fe6368ee916611b4e4ff8c748c7302040cf863885ff177c2ed84b305cf14cc0b0c54918f100be0ba831b0992020417389ed096e05840af81750636125c35f8e711b0a0eac363823f009e0194016802f0da602cc17f46d396220d2c57342ff95c638e457342e78636125c027817505ce0bfa285c497009e0b9e173850b0d7e39c42118d8485ff0bfc61580ef01d2038c60d8b5517020e5c71242358bba176c25b82350b6d0bfe18d8497009e02040ba8b411e561afc7388d8505fe0eac2ef85db01d2038c5aa8b810da6016c04180d912ba057c594853d06b2309a5a0c1750636013c0198efd1e011fee2ef85db0a790cbe23683211d95010e197804304ea098c3fd446b88d211ac6408443188d19e65ed804d17fe31b4756866f047e19e45804b238bbe09d413585db0962078c29e47fb990a072a095c9ed096231b40dc804d02562ffa040c08103511fbe31085ce8fa30de47474639987605d4032830f12360c640748c831646314a1dbc0ef18a50206267811f090225d41db85df0bba27b42328639182e00cc0408a010b96))))) (q (q (q (ReplayFast.packedGroup 6 0x177c2ee85db023e002425884650a66121c2a48c8680af3aa45914009823e015c03d839d090e002203dc07b0123060c0cd8ab280af04ac02b85df0bb2024463e884306c203da048c04309263c143608e03005602440198aca812300ac236804300160b7c04881470892122c6408eab18ae0cb47138b3702390246021800b04c60fe401f809116ca040c1968095107100ae021800b1f5a03dc01580c28257010c08f8c23184e2fcc243839d179e37740268aba80af010c08f805702562784243839d13b504ae23680431e06301a02bc0430d82380c02b8c0315e600dc0608343005a153c60940578d7e14ec3608e03059e010c00585df080609dc1fc811f00ae31f42438b09073a157401b8be3191e0c145ca830718b61a2c755818880af1b04701846d0086002c24982cb12460cb40488487005a015c1a1803305b902460058c5715961a2c048812a85971afc29d82cb059e09d42ee8263023e12e427e81ca859709d413182cb0a9e072a165cbef03aa02d456d40f78bbe1764570407b830e2f2a016c5df0bb2269a002c00b000a01ec16c8497005a199407b80f91cca2a9a07bc02d000a002c3328b5501d62aea016c2d9092e01ec002802d05ee010c446834b098a1afc73882cb01ee2aea165c3cf07fe0fe41cf82ca86970b6403d800501f20d2c1bd8ad2869700141e783ff07f20e7c03d802d05ee0b2e021800b05950b6603d8005079e00b417b804300160fe41ff8c1f05b20e7c638837b05950b660168c1f00f600141e782f70086002c33286cd16c20df4165c33b123d0026565819b1805001602182cb05b2001460d8009092e3cac35f8e7106c62b0a002c2d90596010c002839315b6125c79586bf1ce20d2a1c9c005005a1cda1a5c3631865001616c800500861704617834b0a162b5a1a5c19d15ad0b66002802d0da6314a165c005005a0b2c6298c710b7a31d2165c2cb08da146a165c00500860b2c35f8e7105b20d2c6158ad306c7125c6c2842309c50d2e00285c70b7a325a165c00505960b666308c5d0b723192165c49700860b2c2628005033a16f456b42cb808613140cc8c0a82c3249448f856311fd00260cc8bfa800b00b4004800502c20024016800b00f631b42fb85db12660d64598407b805a1cf2004c009000a00b439e80430016176c03d892706c602fe499841d128101ee25080431d7e1b0470186c7047e17dc03d854f0a9231f45678973161101ee0218adb00f6116a004cc33005a307c00284a10086153c6118bf31c321afc7388abb07623612002c005005a010c0058008807708e40c28e6e800b00ec002858b005a002c13585d90bb609c416c84370b8e18841f882bf017e31b46388ac706962f6c11c8185065208bc3368915121a19fc2b18256817f0b6401d83f10bb6176421b86210b8e00142ef82cb017e23d461340bf8bbe176c47a804319162b3c2ab80bf16d200fc0718b9502263982165c03b05b2171c446800500860e4c1cd82cb17c50e6e2ed8538872709ac13a81e285b300140168c5318360b6462d434b8bbe176c47a42d988da010c2ef85db059623d45eb42cb80b21bb203dc04f05b100ee002802d0086177c2ed8c79192230cc2368c130a7214cc0e884b300f62fba002c02d0696162c2e7800508920b2c1a584a10086002c2ef85d90cca30cc5b9846d007612fc3608e0305ba0d0c2898c87068a2c521a5c3930596002c5fd819906950e4e016833f886e0cfa1a5c5db0bee251219fc04300161cf449e892307d6106c49c42cb805a010c5808bff0d362cc2002c0050016047c2ee85df08ca00b439e8760800b00b424384670942010c0028c69097e1afc7388ee916690016016848b08ce12841658043001613940028c1f185612fc2ab86c10d2a1cf43ae40098e7a248a002c4e50916121c23384a1005a0b2c021800b000a31c42fb85570bb6209c4a286950dbe09342cb400589ca128416582630bb2176c25f86bf1ce23ba400286250aae2cf2002c4a1097e1afc73886c11c0600140048823104e030478384f70a461e246f787aa805b1204016833906ce133419f834b18c2176c2ef853318b6047c2ee84650bee20aa1a5c5bf18c90cfe08f85dd0bbe1204232802302620fe4005801702920e9419f834b102a0dec5b1434b869616fc2dd8c948697324c2e28c96867f0bdc1ff858b075a0f1440c432f81de2fea194c1851d9d0626645866516d104ae5b28665190101c66178071068a2c4205bcc3318ca3b1464a402d80161204095826b04ea07a4021802d15e62c2456f81d706b226a2016c00b090204ac135827503d20ca402185df0806177413183f907fe047c01681cb1eae005c00784650eee124405b8c071c6a309c41a8c7c805b00b40058481025609ac13a81e90086177c20183f90bb20ffc2a682330312210c7278343092206e405b8c0717c638d40c0839a816f0cbc5e58b2500ce077405b432f8d362c840c081d511e50ca619484dd15a62aec24082f70086177c2ee83f907fe047c2c58adb0b960e7c56183c506f60eb45258811099a1192194c00b0cca172455380ed158508ce2ef85d90a9a144a095c4a7067d010e021812b061e08cc6418329140108ce09582331402010c194c5cb14a508ce1198043001600fc2408147061e09d4131807c8467010c095800b07f20ffc119894b1e1a2802119c26304e2) (q (ReplayFast.packedGroup 6 0x4ae188831719c904761cf8413014d03de1478672816f0b3c1668ae88103012c22e8457089e118404080b707aa18ea05bc2cd059e0e3c16682cf15da33d40408ceb0b7e0ec467d408181020b341678aed19ea0b4c05b881881032064167808106220c7467682d3016f0b841e24081859a338c02583e100b101f66708071863a33b2011c07d0046013621c804b80960b3c038804d087a04741888c4c80e3012c167843d01ee0c44627404d85a20b4c21a8406804701f4040804d0eb601c40318017004e008c00f87af059a02dc02c880b025615442a68ce9068a341a095c75b059e0b3401781991a0633b4652854906b2340205bc30f08ae113c16782cd1936327c64c8313193a15442704071810201c2026c08108ba115c2278461009a0b9432c86f91e42126c2b084f3016e1f1c0ed863f1cb604aa05bc07d01f6117422b844f059e009c00b8461059a0834053863b016e32c469a83151a6102de30f80b584a21f8a026c04d0102204c05a857f01261f1a05ac08d08ba115c2278027003e005c23082cd05a6008c1d3840f0f5e024c3e382250266373c31f408180fa0c3c040836b010202dc3588657093613cc0268651016a0b441668355081e1e0426387c10cae126c2798b06816b3c842b082e5011a178422e844f059a06e428a8445016902de03e83e1086102d640186831029020603e836101020f8421886b10ca2195c05b8441093606fc05a40b7859e0b3401785511b2a0c5466f40b580fa0f8421886b10ca2195c05b84c709361ee43fe877b09e61ad47ac874f0f4a07cc21587dd021e1c92040c07d07c210c435886b30ca2195c3258441098e126c2798081037e1074013801f002e0b34011877f0f7a1ad47ac8b130ea61e9c03181f3064a32840fd8cc881030b3c1668d8f0aa200ba026c07d009a0f6c05a8430809b01341bc80fb0bc2117422b844f004e007c00b84610046011403887af0832020427984f70c7e07240028de881033e0424d407188ba115c22784610101013603e845d08ae113c23082d700e20134358843102572004040c3610c7501f6040807d009f0d94027411d887a318a07bc43d18c9030e2b0868c81830b3c169862e816f194432b8441068a126a040c081009d02d658786b080fb01f40274081859e0b4c20d841d083e202440783eb0c5d012e21e8435009501f622e8457089e11841b3863a80f3194c354838280b3117422b844f08c218ea027c059009d01c6328865705ca0e04790405980b20b3c169811702221f6c39184270fe2092c21681f9078901be2b0808d0d1901962ed8de880b310e4027c7f3083a1fb2026c37b06fa1a32025c2cd186230cc6f4404989ce13ac0f440438892114c28b403b957a1d1201bc0e91a5d00be5398af4805b0d4c24182ed07320e342a785e909d1002e7028fbb08160462004c03d05bd00160058005066e00247cb827504c60122004c00513da00bc25b84af005a0cd4021873d001219e45634009800a00b419a873d13da00bc25b84af064e010c01b84c90d7e14ec0048bd3188614845fb40098d7e39c40218009180e3ba4592400980861afc027853b00120d5c59c8ead16a500de55f8ab7159e2acc02c8ddc805f001401683350016252c0048e40805b002c0028263066e09d403e4009801600144a5826304e20ccc17f400797ee303c1d68bfa800b00140048007158e13d455f4007801200140038c3b000a00b426680050902002c2ef85dd023e119401787a30ec100be002819717ed00b624080430016177c2ee811f005a11945fb81970e9500b61358271095212b4625803b17a5001e27a8009005a31b460f800708e2010c5ff84d5160100b600484f50bbe176c25882e68013002401685df0bb600dc56784b1005d00de0028abe805b00240168005188612f4021800b033a00dc19d87f5124500de62184bd0fea0cfc627402d8012001c234802d065a015c19684bd0086002c1358271033a00dc7138081046e2e545f1890b046201e201bc4b9096a2f8c5978c8e805b0024005802d093212540778bd718c2038c70a8b88805b12f439e8007008600b470186c11d6500b616780430bbe17742ed811f01de316c25884650a66122c2a480b68013001c23484bd0086002c2728493001200b45f98ab70e7a0b2401b80e316fe0cbc2ed832d0776249c3a383c312421a542c68c0e806f124c23480430d820674261402d800a2fda004c0090926001c2348043005a2aec0cd84c30d7e14ec01b8565179d00de0ea80b4805b001c021846909aa002425e800b0e7a3c1436086bf1c0614ec54f803301c60304573802d03a207540fb8aee805b01740198493000e13cc021800b023e02d457784b901b60e7470a83071c1a08ac245807115fa0eac2cc8b0c805703bc6324009800e11a40028043182e135457c4007800a002460b8c3f157e2be401b804d18762fdc02185df0bb6066c0038f051886150c016802b06862f4c060868f0d9d00ae2a188f4800f11b457c803700861b043638e030c4608fc01582df00ca06e41bc8007009601bc5c280fb012a23dc5ac404d97ee121c02182330a9a2afc0268bd306b6393a026c5df0bb6060402686cf0c6a14ec75687651885002602185df0bba047c16784f50012307c634848716020e742328bff006e2f6c24884b118da07545638181009a3dac3674009859e) (ReplayFast.packedGroup 6 0x2b6c18d8047032200c474c80ef01d21b0435f8c6516e638b473880831ef204bc6c28c95041a0eac1cb80d507e604340554055845600145e38adb032200c4135827117de08e411b83c300ed011e0028bc715b60644018826b04e2011c115805500be2fbc11b805d00ef313c76186691c5a3de40778c9518ca16ec17388f118f1017e0238005178e2b6c0c880310bbe17742ed815d00be05a4627813100ee31e418d8497124e10a473a4077800a2f1c56d819104c609c423e847f15aa3254503821111fd015613582710472016c11d404795b6011c02d8306808f005c023801d0bbe100c13b83f917de01dc64b8055189e017409a855d173a319409485d7091208b463c807f186501565f784a500ee325c0028bc715b6064401885dd0bb603bc63285bd192a3de432d853b080a01545ce83bd168616dc0ee84af192101de5f78047000a2f1c56d81910062177c2ed8e890cd219bc716869f1ef23254192805d1686313c17f8077059e32440d385470ec90c9656d830781c62e7217fcadb0dca281c75d8c6485cf00145e382110b7a3252168cea9189d0b3e13582710b1608e4737410b86da0f8c1cf407384da097c10f402f946600ba027c017090e2102026c0130df500be51a83d31471009e0b385c71bd9007e15c8e10802f005c08882ff0649005e00f810b003e005c1678119009e009c026401f803e005c1f3804f05a200ba00fc01f0e6210a4393401f884e10ac4044017864e00bc00f801680cb37bc12d8e10802f0b9c00b8073009e10ec219806504d21802039c2ff002d009e1738073060d005e01380170696013c08a843b086602a41aa8713012a20521aacb7316e237a21a9c2b903d10d2e017841f10550d1668e89bb1b450cfe26d81a8859f045c01782cf022e0c96192802e866b18640fe43339aaa064466c432f837a2fea196c26304ea00140e242e785ce00bc193c439009d0b9e173801f803e0c9620f841d101d0c4e1478f408307060c263430b99d233cc1898d028217042c17f42e78ede0b9c17f430788160192173c43905cd0c1614c8fa285130c2c48d40ff851206fc07f42cb8c160a4c16542ff859e00ba173c04f005e1dbc167c2d1021e0b3a169c0e91a510b3e168801f059e0b4c3f382ff0b4a0f3406782e685ff007c20d881885cf092c3eb42cd853637ba019ce5f0b8216c2011c60502cd007e00f802300660d9c17f40238046007c21780fb86ce0fca011c2e70c1a03ec20e802281f7009c00b82cd05a610442bb80fa85ff106c3f8401f8c1a007a173c10905a10b7e700877c80471c2c011880c85bb0af40f542d985621a7412f867285a31074210872685970ac41634285851e0b1a119c2b10c260a4416341b98a12100207dc6a3014e0e9a05bc29d0a1217b205ac2850d560e12017c0b70fc6164405b87e3016a1f1c40e84db06ce00bc3f9401f83d60af400f402f859e0b3408d802f03521e1c0f887a902ae092c3e9401f859e009c00f82d30c1a39742d280d3079902d605a80b7846602dc40f829301f61f1c0dc82c70556091c3e940b78bc202da164c293058d03ee164828f01f6009c00b80a9037202dc0fd8265058d0b2601189e9103d095e14f8102847f051c112423382261c3a118c415011d07ee2bc8299044506066ab8d4f0302330a0dcc619016d062615582368307380421840c189b6173a026c04d07da030208ec2b70e31042e079840d00c9013e019804e81831fe40118708816f008c40f407d9b260c746c4404b8626362a01bc1bb1a2100ce1878457089e0b3c166807d010200cc05b84e080670b34167807d010202dc16682cf00fa02040c185c50b7e00dc2fa804b033e05d4060803280b3362c18a8d90806700cc0dc404b80b201f416782cd021637046df8d7b0aae0ca411784a30095042e18a8db31b6235e42508557065208bc025c6410cd900ce08e85f500b201f4013801f059a197401983151b6636c46ae84a10aae00c47bc865b0dba16542cb83b3045603646a04033823a083402c82cf059a01f43b38027003e005c6d28dc11b7e358401984750aae3de433086d90ad20de40548297156a03640718188806f0b34167807d0102060c2df85c502ea01640258027003e005c01b8033062a37046df84750aae08c46bd819f1ac23de410881fb0cc2178433f86d90c423bc42b482bf1a660de412b80a901c608ac085818884630b3c6df8557065208bc07486690cda34cc36b867f023a08342b382570bc20afc310411d804e005c16682d3023900de16682cf00fa02042df85c500b21d9c5008027003e005c1698da51b6636c401b8d5d1e9e35e435d80e907560ecc6978d4101b2035415a8e3f023b0474056403780b20b34167807d010216fc6d985c51b62155c0258027003e005c0188f7908ee08440fd86610bc219fc36c86210ad20afc1bc825701c600dc1158d410152042e08580d283f700c47bc84770422198436c8566837301f40748059059e0b3401b83151a65062602c807d059e0b346a183151a81016616682cf00fa0204025830f08ae113c18c831f031213841c782e10b8a36ac6d480590aae05d418f8319059e0b341ea83db0d7635dc0cf8d5b006211dc7bc82110dd1062616682cf00fa020405bc551071d0206572831906460c7c6d3407d8102060c2a8807d016d060e16682cf071d01f616782cd00fa))) (q (ReplayFast.packedGroup 6 0xf600b809a8073005c7454031802e3a02016c017016100ae00b84648053005c01440078b4a17ea000c007005a01ec00084bd0056001413a826b04e217042e382390346078c01e8039000a09c41318221006223f412889088073001413882630442176c5d08be7042210ec01c403d84ea09ac0f18005097a068c1388263044208e403d861f122600f45d08be70422241201ec00504e2098c1108031800a08bc6078bc319262cfc10881d311d900b600384bd000a06ac39e802d0bb60152016c02b000e000475484bd000a098c2ec85db04e21cf40d58289086e171c110802d0c4200c401cc907083e240a018c18f072a0d84314402d800a09c413185c7044217041ff861f120a063c1ca8e3d07e6020c1e640018002001c002819303322e92004cf3f047605aa000c02d1d52005c0188009008e00b40908007097a00142ef84030bba0fe41ff8001175a125c01c803d096e11942338e990d7e39c41808053163900f600285d31f0603b45a54039800a0eac1d683af178608d45bb4001802e001c0168009008e048400285df0bba098c2ed827107fe11bc00084891f06119410f8491096e13141e286c11c5a00f447f89dd13aa04bc0af8039138e164c5b7403d802e001c237802d008e17742ef81210012000424484651f060ffc25b83c50062176c09a803d075a295c21482fa807b083c5ac4001802e001c0168009024212f42ef85dd0002121423284b70ba50006003846f005a00c402384bd007a30fc64084971d32084436086bf1c5a39c42e9812f1e1200045c88301075608d201ec00708de011c01e80771d321b04716812d04222c3201ec00504e2098c11085db008e277401589d90c3a107c4eb40318012011c003800508060fe41ff8bb108de064c03a8c371d321b047168e6716ba3e0c62e8f79006a0962004c047005a001c0188c1b1d5200145d8819308de17742ec8c3708f23a6410681310d82380c716800900d60de42c48483065e315a018c047000e00ac03a815d006203bc55d403188de064c68a817901f2311c0b0803d08de17742ec8e031c5a0024035812f06f208342c48483006230fa0bcc46f0bba17641ff8abf15a611e474c820d0d82380c7168009087e01ac1bc8589090616e456583c515ae13dc1d68a5482c31b0434b85b918950576002840307f20ffc5d48bad000a2e94002819901f22aba03acea90059011e003802d008e3aa45308c36808f0c8c18b8ea9157d00c60de8bf6805b001c25e802b000a09d413b826304e201ec0d3815d008e00c40b08aaf15862b4c18e8abb1f0600b410f8aa715962a7c0e6807482c3001413a840304ee098c1fc827107fe0c8c1908bb118ba306c7c1802d043e2d7462b81cd04b201d610781c111c1011e559832317ad00c6002827104c6158411084bd034e01ec1358031155e2b0c108831700ea2afc1e18237155608b447e4031800a09c41318561044201ec191831b176230dc01881311ef2011c32d83c30a763b5c5c4415d800e12f400281a700f6098c138815d044223fc0b08211042505865af8ad282bb001c03d84bd000a069c015826b04e216e411c890b02c2187c0ae4161800e12f400281a700f6248a0aec24b122d04c61088c5c80ef0844623404784e209ac11c8bd7008e318203acad7000a2abc1358271156608e4023c1790655001e098802b0b96177401581dd0b8a00142ef827504c60fe41ff815d000e11fc23d839f038e011c5fd8c0b03222adc5f9837b063e274a023c3ff07f20e7c00285d90076011c03a8bb1177e2ea418f816080eb01d40de8c571846320418f8d3a80eb238c470821118560c7c62e404780760014557807700ea2b4a01dc0050485001e2ee85df02ba16fc0ee800504ea098c13582710a8a001c0908459109208e4270854b0c3e071c023803b0487062c0cb8aae80771ce401d404782421cec1214007802e17742ef815d0a8a16fc2ec81dd0b8a0ffc4ba8465078a12b41968169008e0644003873b1201011e196827504d612b40f284cb0bba177c0ae804700be065c475415d802e2af40ae4213955e03bc5d841dd800a098c13881bb8b8a08820c8c005174a0844605418f800a063c5df82131695063e1088b6c82d311ec0b4405f800a017c5d28af30382300a0b4c54b0a2905762678eec826b00145e1820f16dd04c60158005176a2ffc0c5826304e206ac098822118e208445ff8005176a0cb447081bb160104c656385c7076d01fe0c7817717b501de0028aaf037a2b2a02fc00500ee017c5dc4077837a06ec582405f837e2baa02ac92708522472023c00515662abc5678acb03aa06f44a9402b95b600ac63c804700aa313c1e1830680ab00145e3846f032200c418d8e9901de1b046328e2d00ed011e0028bc7005631e42378055008e2b6c0c88c97092a017c7548c4f06363a6407180e90d7e2e745b98e7101063c446c2405f8056325c2e78c79000a2f1c56d819117de069c19482cf0cd20c847168c331cce3e0c5b9402b95b600ac02f85c3192d017e00b8055008e00145e38adb032200c42ef827107fe172464a8f790cb614ec1948bef024212b458c817080ab0154168801700aa04840028bc70bbe09d42ee826304e2017c63c84ad08ca11f423f847b15aa32545038c871826071c10881bd12a9017e56d805f060d01de173812e80bf125c0028bc708de) (q (ReplayFast.packedGroup 6 0x13dc1a6421385e20bcc1a8834f0712101a107c013001e03620f5c5490c41079620e841b1259075e15d85fe83ab0adc1f2412b863204aa01dc03b0e7506ee303823483230f8c78e41818576084a085c409021505f620a8580825b099c096417b8c1e1e8209ac2b3026904b613a812c81f3183407c414f8c0a003206ac2b10c2207aa00bc17b0246047c772801680ff01fc69281d31b0d005e0bd8017023e072200bc17b0246047c06a801704b6071200bc4f30006048c09280170bb226aa00bc11f024605f40a7829504a2005a06ac4f302f6048c08f81c5053a0a6c14a87e90e0e03543da417d853607120bdcabd0e66000412a8772829f048c08f81c4806b00d43448e6c81a709fc1e840b9845e1ed412487b2802b190c00a40178f6a00743e2841b0f86092c3d98421002e1c7200ec18101a600541448295003a1e3c05c814f153a20141ae8824829f1e3c0fa817c803b034c00a820d003a095455e814e803b034c0c080150512096c14a817b057e005430e860f003a06420bdcdcf057e005408f81eb037605ec0fa801d157a0d743a641bb86be06ea05cc2a5054e0a84396882d01721f620ddc8071b9e1e420c8c11f02f620a20c4c60f03d5053e39f8733052a053a0c0c11106d21cac213881682fb2af43b1401d8242048c00e899903c905ee568879b0ac21a1c0c88224829f049408f80dd844201bc10f40d38e220da438680d3083e1c52069c60d01ba1bf438080d281bb0afc7a140d384961c12061ccfd1a8e037469c40b9856a048409280cf029d017e20b8256803b1eb43c581f10fc9000600082ab04b6007408980d2803b000400e82ab0ee202e402f874281730aac156879504b60484092811f03de08843c285c50123048408f87791ab1017e12787d4803b0074210805e80ff147c1a281d703aa346202fc01d00020ac4157841f0e5d007600a800105620abc410842d0e510006048801d04c60b1c30f800100fe26543af400188be11442ec85150002048409285bf09be08e402f876d0e6609143b84091803a098c092811f012206ec1634091932a007403f82630bb2049408f87630226088410f806f0dfd01fe090811f00fe2ffc5d2817d179501fe090811f012201fc5da401d81720a3c55e801d018502e61638123024a0b1405c8278804b06040128d7302f6337200ec253003905de65e81851a950076087801d049a1eca06ac9470935030e087811701771c5c04cc4210eb100960c68177199d0076090801d004a04941558259024204940c440978c1e0b7200bc121024a0ad406785ad0481005608a8099012e026408a8111022e030c0128015014e007410780930f7e1c741f7801701aa1f0c05d80ed1a8d030e04c8117022a187410780930f91026608a8117041e045408b8111045a009400a80a7013209443ef871f07de1f8400bc40908be1164228846306da0e841af8365002d026604c87bf0e3a1f2c20484270f86030c3cb422d813208b4307820f04e21b0c121422d804a0054053822d0e3a10ac3dd422d813208b42b18242845b1144231809906f2162469e420f85ce1c0a04bc095012e1c0a04cc115045a0b3c16882fb0132045c12887de813302641ef836508561faa04cc20f0ac2026217dc22d022e0b9e1288706859f0b3c11642d18aee083a167c11104a2045c38f424f89b62652117c245049e1f3a116c2d1022a0484092822d0b5a08e42c7822f0e3908b63d980d3052608b2117c617022a096c16787a1045d0b463e18111084e1c72167c0d30f65083e30b840b08be11442f58f8d06d20d7c28b40d3804a0a2400e820f01a6043c116c24704961ed2107c025002a0a2405380b90242048c092820f045a09e4123824b0f6a0abc15882718e3a08be21687cc845b2d3c1168b46841f091c05c8289041e0b3c117822d08b2118c381824b01da02543da87bf055e09c46f883e70bb616dc5cc42cf8242048c09282470496037c3da8b7b055e09e2107c0df048e0a2405c871d0e06092c07680950f6a1efc1078271824604945c482790586351a107c3ef08421f1205cc015003a009407a80f30512029c13880d3059e083c38e80b9168a03a4554420f804a007407a827101a6048408f82d1041e2dd41168b9e85a32d341168b44859f009400e80f504e2034c00a80f30512029c134811f0e0a1ecc0498b49168a094410880e70f9e2dac5ad85c7058d09c613480f502420074012812504e10a2600a8025024a047c110821f0afe02a213bc421085a10ac53f4271846e096650c823884871f2c12887e8846b13ec300825b04ce38141fb84f0842714b430141dd82ae38fa03dc1e900f6078a0e6c12b19c1064e58b83330326067465e41c789620d9470f41c1836e13fa0dec115034f068c50d419989ee06620d1c41d142506661408f910581013e0d781e31bde013c0e24191811a250a05ac3a30a3a0e7a04cc0990169063e2f783fb0bfe37c404d407588a6080422a844900e905e614e89ad0b363814280802a805b12bc70284e7005905ae6ea822f1b01058624485f2802f005c564415f802e17c20aec0170add054600b87fe827f005c4d74135802e20da098c0170b4504be00b8626825b005c32f40f9802e04fa058c0170d79026e00b815080f7005c4204077802e13f203ac0170a8101ae00b852680ab005c29a4053802e3f12023c0170b05) (ReplayFast.packedGroup 6 0x4047e18e15025a00ac269813d03550cce09c81aa854b05dc3c6810f0666107c125841d14290776295883e837b221c27b88d882ef0dac0bb837303ba092c0de41dd8842000415281dc86d70dac2108001115e0a944584177884200041ae817703b90dee15981e71f86058c0124379804a040a1b9cf3506d7035419ac42103b9074e0e98ccc84c70c141fa87690af227a41498263050a16a413285cf03f612ac1e640298af21da419a82b10052136c2d485ce83070a4c2848f4b059105fe2148a5e800300040bf841f01aa108408788be82ff000406a842102fe043c0c141dd883a107c4644183883e236a0bfc367000205fc06a8421083e043c1f088b682ff10840bf800101aa043c1b9417f88621ac400080d503ba187c2108183051e0a140878265022605fc46e8303106505fe218817f0d61060e08980d50306043c1b5437391b610a4462417f885219440bf4183821e10a444a8183105d05fe1bc88c702fe20ba1b1c1ab06af38c408f43558b0e029443242b18c360a4c2bc81fd0d920a14132879c83bb07741aa800113d20ac415fc41f057d0ac6000837303ba10c43588651021e044c20f836303060ac421583570d92226a1bcc881088a20ba1b9c00103ba043c13fc41f04fd0dae419818311350d8e431842b10650d5e444844510650d560ee8367083e0d4620e8a8285631084464427f91b610ac54142198842223a0eec0d50001001610c80048337181413f408f8c0a023a09fc60d027d066615981dc80eb0acc03a418f8c0a063a05cc24b1419000621080010172066c20f88908003107c00083510172066c158842111ba22fc0cc888906aa094444d435584de095443d42b18842236a000c3510172066c210841f0bc2236c00088cd07ba10c435886b70ca218cc3c1834d10660ac44444351833622c405cc42106a2066c05c888f0c1a3974125888a81730d440cd835506ba183472e8007027e149405c83730d6e18cc12a835706d60d8a1b9c431083a0f74460436b85021ac432b89b50bc6094412584f30ac2224c0ed887486c7092c4534199854606621aec41d11890d561a8819b061610741aa4357869a092c43e43558496227a1a8c19b083a1084454419983e206620cdc19b06a21074128841f13ce048c1258a1486a3107417d82510496284c09189e4869f092c4e6434d854607c413e434b883e279a1a4c24b10a5066e20e819b068b0bec5174333883a066e20f8a3080030f9c0008afa832f00a40c584cb0b9d052e3b4857d002d017e0a5803f00bd05fe32b819a81f303e40cb817e832b06546ac419b9ed22c0a0c6c19b031a359a0b6c16d1ede12b42a9407f80fe0d120c3cd97030e35ba197cf7d07890cb62248f3a865704cc32e8dea82e738240b983ca82ff05fc66843018ab6253211ec16301a208f205cc0b906010ca642c8a3705fa290a0fdc57903f6237c73043279d363982131c26303f90c961b683c500ba3a9a180c3e70b4a18342e684d906010c2e30287a0860f0db41f38fcc86030f9c1b685a512fa18342fd8de707890bfe30a816685f7183416e42e78c0a0b72171c50915f50b462a88ab08073072c0e4803f00710b3e06880c9002906761fa83c88243067409042c38af237b210bc14102bd00160028216857f0f841ee8a50823f047c18542b191ba06e446d42a58a5a18da150c01b001e02b2144c24b04a22722043c08703c509fe2cd805284e3014c2fe42638a1e140400b42598af2127a12bc5d10cd6175a127c2d706910926210841d118506760ce889c8363177472140b1836202c2117c291045d091621e84391b69090e30f8284846b213c26389c881bb0a54099820101b9021e043805b01b103fe32786ef01fe126a117c61f1e8106160c2801684230a740b382ed157212242f641d98afe0b8a0ddc0b90b9e13444ab8016811f176404781fd053215e41fa850309f6063c02982650abe17ec29480288003000428184fb031716a42cf8016830b0dcc32341798a4a06ea0bbc5b50301057614d810282a300ac083413f8a52001a09acf811cb504c6178810a824b0bb455c84890bd501e604a80790f05048e100858e8243340c0c28d82823f047c6db83151b8d047e190831b1b5904365458a9b10da1b0c4fc40f999be06146ba40e18c1e17ea000c001045d00b6000802c817700040bc4075800201d205cc00102b902c600081508137000409f4091800204d203bc001026101ae00080f880ab000405840538002026a023c00100ed00f6000806a8077000402a402b8002014a014c001008d0096000803c802f00040154015805200060128121024a005411c8001017500560908015023e1e1404885c504b61d0401d801704aa1ed201dc2c3012100960908015023e1e142df8090802f0054090811f03b200ec0128df1017208441598177002e0382048c0150242047c048817f0316354200bc01503ea005a070c0150f3207bc00b40bb802a095412687ce813303840758cb28123024400acabd002900762d285b0802b00043a28015003a04343ac841d0ea100760008745002a048c2ec82510e7e0a642b9824b0e85005600e8717002a026200ec01d022a02ea00ec0010e8a007408c40018246047c7728000806b019c2398034821b043400e42098b42082411d422f882215dc30a8afb0a0613ec2f785cd04ba132c746802a845b)))) (q (q (ReplayFast.packedGroup 6 0x89c06580c5036a059c00a418f84da08040c7416b841e2394043c26d010d05561478948803f0ae407a81af052a007c304804e80cf012443840519a42344c6ea8d8102d6019c02884a31d3e05520ddc36d119d06e622684490b6d068e1698cb4830f068c000413f83de061a003c7690c1a169409f80070a4a005c268862c83470d8404541978ed218342d2813f000e14940a5801709a21732045c08b08420d720c1c8af03e2221a0aec03b02b903063068e5d0181057610c808b811605720b3c13903410576087813d8076107451740e982762b12069c523145d02de2bf80b0814f0abc121408b8002022c0538361016d029e04580a705f610744f2401d8bb603d41b686db067a0bec2d2801d07ce14dc25883c4816f106c4f840a7811610741a5408b8002029c05b841b083a26da044c08b013a022477940b7814e0d84091824b1341029e05380b7007606ec09e40b78076000405b8109083a218205bc0b7083608d205bc5db01ea048c2d2801d016e107453882a3012a034c12581f112c902de36d81d907ce0c9478c8eda815b031404540a78002107c1b08350810715fc1b8809d159a3bca01dc361000100e620a83048053169c4ae402780820bc2011c1ff0cce1622009c0290076004c2888415163d004e01d8029058600a401d85110046004c084829d1bde0bfc0138e590a721cd4055803901da03bc65740399a6e03a467c401380520a7401d85111bde10540b38ded06c2008c5788539039e1cd401385b9014e0a8405580390b3a004c0418267015a0d6c35c8dfd1f8202f465b80ef1a89029e014803b082a029a011c029004600ea053c15d023100ee01d810f016d02662bd80991a4e03946554009801208da01dc029016e044c053803b0306065c36482631436093443b8427126d065e14e82c704ce37aa0c1c619016f029c375803b04fa00a2053c993014d023e0478a3c814f00a401d82590d920df451e408f938207cc49e403b805200ec30c81830525017e00780a6807700a401d861505c606e41b380ab0422017c4e78a27146a288443382d71a61017e01d80290c2a02dc2b0836703720b8c128884b13be27ac4eb8783012a0f7c16b82c90ca500ee1a28a3c80530a7c02f8029082a141c578402980be0a7c01d861b005100ee047805f053e259c01d832a811f017c14f8615011e00a601481a2811f0a7c02f803b011e0c2c513408f811e076c212829f0c2a017c0fe850309f615e40fa8769032d07d61258a3883b70a7c30a805f05320034198803b13fa285c428878300da1954340824f06ce280a047c29f00be023c01d8a1f03b6043c1258a4083b7023c13b88d682ef0dec520412783b6387a02fc127021e0b2c02f8897085a27e202fc247024e017c08788a308562842093c05f1d4a017c128838280bf0a7c0bb8127139e017c1c241c383ea07c447c412780be0954128890280bf0a7c103829f09b60d840d5812700be04643c681c3145a108c51c41c38da209444ad899b1096277c0d681f103850dee2148a2c852727d430c82931e82091c50d429f86f60a7c1658a3c870b094c48c4383848e27f21c0cdf706a50df612a893c86f729ec2148a9886e7055c113895d03ce06dc6fc4271885a25ea0e0c2bb0c0a25e4138837300ee070400b43738c0a3952138c4530a6209c2185c24b14150a7e14f830b06e62a6412889f502461094547437392da0a7a185c8d306e60c2c14f4373885a2a621a2c25113e90cae1258962853f092c50d42418cee090202fc29f082e3ea402f42c98d520e1a15ec26d0563081403d403b8c2a00ea155c5e90f390a2615b899e80df04cc6f5832b00de01ca124c1db0451070e03681c30889073657b80810399076e25881799d52079a0a9c60f1f6903fe2d280e08003106c000817901fe0d14504824b02a503fe000817901fe106c0ed40c18c1a03020edc4211172257c53241bb8b4e16c408e84b3040203d415b85db093906060da801482a7043c51240c184020adc2d386930cf6054c292852903760fcc0c0403b853215e40fe82010a0613ec3ce803b0181068e4f485790562136c07d85d681630a5407a82b504023e6c46f82210d320504002803b0161066e2bf895882f305e4084834482f305e415580ff00020cfc4b6841b04961074507417982f2000420d841d059105e600080ff0556076c20d8178831f0af4043810082f305e40d182bd12da063c144417982f2181c05b859b033615b42fd8529002d076e15580ff0002106c0ed8235883a29d20edc60d0d4e092403587010a0a198c1b381db083a10c41f08a4683b71ac4328865704a209540ed89f30d2224ea0edc6e70496158411a81db121d0dae4c38a8c868b000419fc41b04910b264bf8a771b9e21720c7c2950bb618142bc81fd0b3614040c742ab80020aac000841b021e0922155c41b083a28aa152c60d0f4103fe000841f01fd09f62bc832a816302c41c8420782ae0cfa056ce8f040e02b211ec421115d068e21088d08303175411d823909b6132c33e41778556186c16440ff8836107453c40c98d0a03fc13e409f8b5a0acc079829700ea08043b48f5d047a206c00b80c901221e7c04f8015044206d4002402b84be104c1bd8102800300040bb802b0f1a04f612581a2805705dc08782a5083a0d12000c2a502ee00040c085b30b5e14b415c81e706a6) (q (ReplayFast.packedGroup 6 0x556000883a82a30004494414f800224f20a3c00114f9050e0008a7a827b000442f4139800229ba09bc001145904be000892e825700044d9411d8002270207ec001134503e60008a6681d3000443540db8002278a06cc00111a9034e0008a408183000446b40bb80022a6205ac00114d502b60008a9a814b00044e2409f8002264204ec00114b1024e0008a48812300044eb408b88562792044c505026d00f601e812d03d1021e23d8f16810717742ef80168053102c014408184b63d2a03dc00112b6263c143898480eb00040bb40298c2e02ea00ec00114fd001606989a4800300140008361083e0074014403b8ac21dd200ec01d04a204f40878334805327ec00ec03b000a007403d834f003a01d403d802912e101ee00e807b13a101d6045801d80020d8412880890126106c0008087041a01ec00e81c114861a342b08075081e28ec1f3836d016a25f200ec0890836000403d80810106024400e8a3a8123083403a4081883601ec0408a3b05ce290a044c251010e01ec42c40818102021e12881090076020e03d823c81033cd403dc10f01aa0cfa03bc357039101d651b86c313a101ce16880f880e305ec0604069884209c2033c15d133500de01b8aa1037e21fa01bcd63006e3662028c183111d012609c8014806b0bcc1c74005800a000200fc4d9033500161b08421006a001400f88af067e00141068187013e092c4524035800a10bc00f81188067169c0cc401f841a061c002804904fd00161068187003e00041b080050001008657b81cd010204ac0384005841a061c01980db0afe0ae4217807300f60014080818f004200d40288e5f1caa01dc07486af1f7238e2028c5db057215fc039840f01ea014400a8371013a02242aa83a70d5e084a028cfb90c5603a403b85f9129d00d610681870f6e097c0288847039e016c55881e4800b0ae42bf807300f600d406d810f0c4201d40028087020d001615c857f00e601ec06d8005013a1554112822304be078c0f48e4f01b100160028fb900d1001615c80f51036088c1108005036a019c00a407b840202b4439806980d2005203ac07506a609b412f808280eb024406c4035857215fc03980f50bb20a643518585029e05f403a82bd03b209e40da80150c5600d470d4073881e0ba4052835500a601cc1d3836f00f5036e1f381bb0239036679885ce8107191406c81b90c5901d6101808280e70ba4052868280cf18ac01a8532809318440aa403582b6133c0d4403380020d840198035041a061c08082b91caa397c03b870105ba083c0848e610d5e007c0c787b704be239201ac20d030e00d40b38033085e08340c3803500ea048c024835b07e613842be8256809300cc106818701ea00d4091842f0572079403a82010e6e0d6c1f982570ab215f4097821b007300e40c687568073367c0ca8cde806b08340c3801f021208340c38033009210bc03984df099e036c1f980350ba216dc01c819f0cba0e0201ccdf703cd00d621784df07e6135c1068187006600e415c857100ce03f40cf817506860afc01a40db89ae133c26f820d030e00cc01c815502ea0d0c15c8769023a04b409c807b057e10c401a86b10b921944112808d0652107c6ef8348806b36746b28d211ba2344c0df803480e701241068187085e00cc199811d01b615c40d4815b0b6e01cc2ea411d857201a40a840498212012207ec1e703c6129c0964049841a061c00f804880a309b412f80d8809308340c382b900660124028810681b7175c039c35b07e501460288073041e398407e40738572033403481510f62014e136825f11bd01462eb85cf077a06e41078052809308340c382b9020e01cc06d820d030e074401980730b761724028803301f20122028c1050e42014406dc05b075101ce10681870572041c10681870afa0ae408e805b02e212cc06d820f1c72051c03981e881b708340c3811d00b605c425982b901b6097c0f440db806600e408e8e150baa0fac06d83cf041a061c08782b90f6e09b421886b102d2047c0a14169866e0dfc10f4143828621341258854828719444b583030efa293a08ec20d030e0ae40a1811d02d5050e1068ed9030d04762be820d030e00cc15c811d0baa062c0db81e2823b00cc0878039079e048441e893512d60b7c21840fd9eae089206ccad50c8902467108f3106721742029ce61047d01261ee8934806703d41068187085e04240878033024601d4024811d0b4e0a240ab852f03aa024455a827b085e0d6c1f985d309c2220c04683d708621ac432880fd10b2095441e40498402007c3108299082a2bc41b982aa806700cc106818703b60404118801f0572019c0248515108605a42b5865d0f6d00ce106818703b609cc0808109085e050c01985bf0b8a133c26b81ef002e08143b48647041e03640428fb9044500ce080856b00a616c403b85710ed2082c2e980d91f7200ca0a1c20d030e076c080801f02120ae43db825f028609b42e288df11c9050e10681870572076c08087b704be042400f816b04e6040415c87690c6e0334063853100ee06040a582eb028507be2df84cf0416005a0edc20d030e0ae4217810f0c420a6420a8af10a1a0af408481fb020d00ce15c80f50bb6063c13c803307e607844b041d9828e0aac32e82b0839f1ec40c0826d11bd059e0b382da830306043d8416782ae) (ReplayFast.packedGroup 6 0x4c14e835f00a6003408a85d91c0a13cc2808111000600f40148643015500f61bb8341003238ea014c03d01dd0036009843900260a74006801306ca02441af8145053a058421e8e050a02143c014818b0baa12ac1c740538872004a024c0ed007b037c07380e31959008617c8090802b04440198361022200cc00a8367012100560888033002a0ae408380cd061e049c063878d05f60424087827d09b60c3c009802103560d8c0458549049e3f0c0244021861e004c70881eb0a8601da00ac11100660d841b38249012204240878013057200f40ee84db00aa15247088fc303d218ac045814b029a06ac02980bb1c62005401085c1041501561b18090807b0444019836106ce0924084810f00260ae407a827d020a00f402a80390a92384409d405582d60544128805502f900f604885470aa2134417081e9007a09b44a783f305da0e3a01cc091023e38c401c414d8afa15c401e406380c6024205dc4db0ad602ea0a5c2510399047608e816a827709540454133849e0a9a08ec24b02e103de010809081d30b5c048409387c6071a048c093012207641b48a22813b04cc5934093822e043c0498206812303a404e8091023a296c1d583e90c3a0954125892703f2136c2ea40e981ee024204ec09d06d2024204ec09d085a22d204ec111012304ec04e80e904a20244038803282870a9401940938856024a09dc429012504c62e883010ba9047652b811d084e22da08ec111013903260888012812b025412a817e812b05ac128817c8003000404a815a80fb0da4009404b819201f40254105899616ac2958165097503a612580e881ef092c0bd80e9940a0da411f40c985ee012c18883171b1902ee0ee803c811f08bc02d408b830a0792037c2810516061a02dc013046e0abc02d8013021e036202dc0330562004c11b805b048e06a202dc01301ee10b4056403380b600cc12381a680b7022c02d828f133a02ec087842d03dd016e01981a704960752019c131006603a402d810903dd00ce019805b03dd00ce0b481d50402163c108806f023a023c01980c8811f08042c7808f0421032612a814e80df01bc2d3808f884a02ea037c16903aa0a8c0e882b504e6004c1c88e3f019601bc047867d0eee1e4c259856105121fba037c2b51c7e05340b481d5054609cc0378183019207c40d6867503be147c144813a80b705a4082811900b6109c108405b80b604ee05d84290285016e14b80f304020adc55a85b50dc23c7c11d84b3032613bc02d816f029604ec11041318262022c087825103a905a60878131850e07ba096c137084610a410982dd01a5013e08b8131021e04b40b4804f0b5a060421381be8303094c213818082d307ec1298174825b055c156804f0b4216ac0f1896f025905162058012809f051408b804f02623ecc13f41458c3e013c15982c704be0a0a027c2b30262013c163810f022e097411c815702d20514296825303f610b40cf416982ea10b405f82d9029d0516129808a809f0b1408b80130326044c098804f028a07340b4815704a605420b4c2b30326078a0a8c16902ee05546e781508327078478f4145809e04c415981e3044e05940c9814506c2112c30885328327089c08b854906b6053c0c986111c41013e15981af04c206c402741cd8352073c0ad8dcf039904c6189861f022e043c0f781170c2210b405d410b85660902020c13102160104378416185da2ae40b0404b9b2e012c6c842a7837608f6123823c814b029407e82a901a5029615382a30149070626584d10105025604a81c0859306ec0b382310d860792127c2510496093a161c251033d08a6128824e82ff094c0dd40f986da2b02002c005148902e607c80b9022e28a205cc0b902fe29b20e3c0ff0b4a0c940e38190817303e40bd80b881c308a479484b101c109ce0098272801b185c00642bf8afe1bc215ec25100cd0ac60098237055f092c0f242ab84aa04ba02cc05910f2335a02cc059063e0c646c442a193620a846c883231b250a8618c831b1b2d0a7e00981988533262c14c8427110d0a66088818283470da44b440ef887203b60d180ef01da32a20dec1bd11790a56422886f10b506160ed81871b9e059a09dc13b0309090e121824b03b50a4e125819a850f10ac0a141b9885604da045c1b90116044444c40018002219a047c001011d070e00081c280270004009410d8002043213fc0010c9102f600080bc84fb0004375427b8002254213cc001138509ce0008a9684e3000453442638002297212cc0011509095e0008850849f00044e542438002282a11fc001140508f600089fc846f000450e42358002232a118c001146908960008a88843f0004545421b8002262210cc00114c5084e0008a3884230004547420f80022a42106c0011525081e00088b2840b00044184203800222ea0fec001114507ee000889683eb000445641ef8002234a0f2c001147d076e0008a2683b3000451041d5800228f20e7c00112b5073600089de838300044f541bf800227ba0ddc001139d06e600089f4835300044fb419f800227e20cdc00112c50666000898e832b0004442418f800226020c6c00112ed061e0008966830700044c64181800224da0bec001120505de00088e882eb000443b4171800224420b5c001123105a6000893e82cf000442b415d800221b20adc0011095))) (q (q (ReplayFast.packedGroup 6 0x3aa4010855302da12cc29e80090366167408c402186ce152405f806304aa0082017c36106ce01c40e48e31003e005c1b480390a9201940178255017d00e603881c900ce005c1b4804b0072151c256806502da05bc01ac00f006a052201cc36106ce019c754803880e30d841b48367002e019c754854d0a9e00e4025402f82d600bc07f806319cd008609b802f04260084678406780e60da400b804b825e10ac0ba8009021e047201dc0391d52048201ac20104c2153425681c1010219f41048216802f00ec2a1808101121524025829b039606cc01a85291caa005a025c01f0076150c35a836902320024099403b89b6007c1b4811b006a1a4c099403589b6007c1b4811b00ea0b0c128842901b500be06981370a4603f200fc3690466007c087822f04ee07f412381fa8047087c07480b48013050c0878001060e00cc03e800900ea008c00a802f0212034401a803b0436109404f403b83e2373c0954035833207c413c402f802a02940118075001200cc03e802f033209c454e8070805f008c0048001060e042406880f101c1008e1b080328013000405b8307001209441ba819e8013084c2118136800300cc0878009021200ec2f082c9007a00540848009000200ec06885e104a20b9408680670ca2196421486870df203741a6807a801300f40878015014a0264100803b0212034414682b501ea1e3400480cb015238fc2d585a1006a008c2df85c1015600bc02582c081571a1c32880aa804703d415a8201021e026400a878d0012032c0548e3f0b56168401a830d025a012c1b38361004500d60a08034805f05ac0c3802f027e03f2054c1f70eee02a2055c2fd00d502a61b3836107e602a2004c099002a1e341008109056a002447380fb00910266091809881532b7407b4099856a02643aa84db01f60ccc705836706c203bc17a80f68133042415a80cf018a03ec26d833301521abc26d833304020d9c55682f301ed00ee064810f03ca0894043810901a21e0c32986a90132048c058803b041d0266064810f0175021e14f810f021203440648225002a09e401e80ad055207940f886f30f0501c608480d080d7037c10f403d800e0d9c043803d06ce1834003806b00e20fcc05e80d71a8d021e01480cd04b1020e0418db5010e33f201ec03d022601ac045809904a210ac06d403d80d6046401e80070c2602ac000806b017a035c69541078a8e03da04bc0d90856051a035c60d042a043c08480ed00d604a4099856b04f9008e1f980228107020c04b80911b59021e0438dc2815f3ca47918d6903d9024e083810b012602bc67b410b99de01dc6de410799fe372c04b8dc4820b02e454084f7130502fe0978429017d03fe11880e903b503c60788425043503c66e7842504310376068814701e2037415540f184a2036a077c4d30ad503b6019895f0231039e01080cd07690346068815d085204f2068c0d10286095a068c0c10496059a060c10f01d901a621e80690182025c0578dcc818333cc6e3843900ee370a053c25b1db1027610a85490b61026e2098378811f0fa4498408399d2020c679408d9a060344674406999fa340c0498cf2808f0034196401f845e029c08b826f011a187c142829104ce007c1178081022e099411980a704de039c0e286650ba2026c034401f8c3e0a441428117011e044c1328233014e007c0238080811b07f41268174803f0f3c30f8291050a045c047811304ca08cc053822f003e15fc1f3809d044602f404680ef05ca194c32680c101e210b4031817481df095c1268154808f13cc023836707e6026c2e7856101da0a342f386f70c620bf413b80e281db0814215813c808f17242e184cb0446237c02380850c8d039e11180490ae2035c04d876b008d038e07188cd08522302071c235022e22ac11a817b04962282070c09f1b9e02d206fc4290271030610684270181024618f809081ab0c8404840d1863a0242066c3d9012102be18d8090812f0c640484093862e0242043c3150121020e188809080ef0c8c048405f8346061a02cc00701c1014629f8086807b18443d040358106057a00dc01b00bd008e04880591ca20a82003c077022a024c03b83e9038e001c055803d031209a4133825b012e054c07f860f01aa169421a835f06ca0da40ff86670046024478b85cd0396129c02880171f9600d41e080c307be10ac538409380ee062412d80ff0c1e102c7028f8b0aea00341af8ecc807b01dc0c4826904b6054c07f83e90c1e001c2d2809301a200f425380af0a8e14dc70284ed026100f603b83e90126054c07f8007015603341b4835f0cce00f2068c07701fe0fa42d283f5033a0f1402e80cd1e3100d603b83e90b4a0f2c07f81530cce183c049809702f60d9474d80350121024e0498076819b0d9403b40c781a2058c08540bb8352004c12881e4813309440fd408b837207d203bc00701aa01dc0dd8033054a08f203bc00700ee08ac1274077800e050c114404b838609ec0f98176800f012c003803280ab3a9c1b6832e8097169430783e9009617540cb836501fe129c0c4825b04ca2b5427085d1043a15fc04b815302f6045419388e700a705cc0d0404b86be169430783e9057e17541b28e51012201247be838e807b0244176804b0962387c02e809880530f7c048400d80263e4c0a28013053a0c24009843d028a) (ReplayFast.packedGroup 5 0x239c01f8052809700e401e8f7d01060bb402d836d0095009e26b8b1b0106009c178804d0091005602c84d7007a05e400a8039003e00d40f381570106016e01382f11d36012202cc03d02f20004270847f003e013e01a808280273cbc009404b811e004a020c0410025011e02c801280870644009403d86ca004a01cc35f002500d621e8012806710d40094009802610f40044031808e010a017c117002500ae0888012804b078c0f48df50061008e08a80128043030c01087491971008607580e51a55007e21c8012803b0cec07b401780d2004e000803280130024009824501aa3732009c077012236da004c08d19f9000600f801d06d2004c1b0801706ce0024000818d03b6098c095834d085610a43428203016a1ab417d8101013a008410c4009828e016c00480248003007c00e800106d2008c72d8dcf0df2034431980a30212022c1a682bc80470da400b818f0046066c004842b0329008e00b801d0496017a010c0b30b16039a00fc01d00020da400a801f0232028c099401d803a0da40108013002e044c060810f00550076089802106d20074115805b002e03046e78e1c803b00841b48013002e044c0608023001200ac216801c805703646e781948047016c6e7819a803b0da421582a5003900861b48361021e00ba000c36906c200f40258021021e0da4000805b06ce005c010803d006a00aa000c369007a004c000802306c20da401e8039009702d421482628073005c1b4803d004200040158367006b01ac074822d00da044c068402186d200f40098361002e0d9c01a8021001200bc01c84f71cb61bd4340806b01d20d1a01cc09f0852063a010c369002e004c01e803506c20d9c12180210526017a010c02101d201aa010c4f7004100d60a38087004900be131842b040500860378f810bc9007e1b4801f002a005c010802b832a10b404f4023815a10b406c402186d2004c1b38361002a007c0108023012d009621580d88047008c27b80248047008c012c0b5085a080a011c135004603a421680e28043008402780150dc50086010804f044e0da401a402186c206d40db834104ea097c20980f306ce040c01580250142078401080af07163a540834021818e0b3c1df8060803f1a9412f852d03ce0aec7e18369007a005400f815905b2026c08c401f84be19cc01e8015006a046200bc0710042005c2968064802f019c03881c9002e0da4010803d003e00bc076803581460252017c663091e265a010c0710392007c033801706d200e40108ddb006a1dda010c02f06d2007c038803906c20d9c0e48e3100ce005c1b38ea901ee0f9c0104039802a0b3408c402186ce)) (q (ReplayFast.packedGroup 4 0x387c049829506d600a403c40058066000c0028039000200f40038489071a0bc4008800f1cae01147228fcb0ab6176c1358275004a14e2003c001004600d400f8039007a000c718800d000a02e4009800b000e37d4020400b83920a6401b80cd10d2373c54a4003803e00f40278005000200f400180470a71000e0008005007200f478c80191cae00cc011802b006a017479180571d52003401780a7001637bc00a8003077e0c944738048802b041421581bc801b001401c8001007a00d40188ec91c360aec0eb800d1dd614645de8145005a097c00f83fd0039003601e8039000200140188ec91c360aec00680511e2e121400a801f003900567548e72801300bc0008a2f005610ac4574005800a00e4000803d001238c401a801500763aa40f381a500fe23ea004c0050011005601e801f002d002601e801f001100160178001007a005425584a9095a007c01a85fb099e079c00d8aa500520334002893900aa24d2002c1e700c6001465381d319b5001612a8004803726e447d801b00c6328c67c835919d5006e01480cd137a010c4df4015800200f400a84e108fe04a400f80350046020c58d8e291efa01544738020802b135c00a803d0072007c01a802b004600cc013804b009200fc7548e290342239c07c801a807f0f1c7718f63010a) (ReplayFast.packedGroup 1 0xe4000803d0012003400182d51c62072400f8035004600cc0028e5105da0bbc0928449001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24378 : (runProg 6 (evenMask 217) (s24378,get4 s24378 0) p24378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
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
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h46 h47 h56 h64 h72 h76 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4604,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1281 93),Z5666,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2324 109),(R Z6474 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3261 u111 111)⟩,⟨⟨(R (R Z429 u13 13) u41 41),(R Z5214 u103 103),(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨(R u29 Z1504 29),(R (R Z5833 u56 56) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2552 113),Z6680,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3593⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z5346,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨Z1789,(R Z6080 u70 70),Z1789,Z1789⟩,⟨Z2769,(R Z6870 u68 68),Z2769,Z2769⟩,Z4136⟩,⟨⟨Z995,(R Z5483 u103 103),Z995,Z995⟩,⟨Z2156,Z6256,Z2156,Z2156⟩,⟨Z2989,(R Z7617 u64 64),Z2989,Z2989⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4706,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1355 u92 92),Z5712,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u47 (R u45 Z2386 45) 47),Z6550,(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,Z3314⟩,⟨⟨Z503,Z5251,Z503,Z503⟩,⟨(R u29 Z1554 29),(R (R Z5958 u68 68) u71 71),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2589 49),(R (R Z6738 u68 68) u71 71),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5376,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R Z6120 u71 71),Z1834,Z1834⟩,⟨Z2805,(R (R Z7157 u64 64) u71 71),Z2805,Z2805⟩,Z4213⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z5528 u56 56),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z2184,Z6352,Z2184,Z2184⟩,⟨(R u124 Z3029 124),(R Z7680 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4383⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5093,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1412,Z5746,Z1412,Z1412⟩,⟨(R u49 Z2494 49),Z6586,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3373⟩,⟨⟨Z525,(R Z5285 u103 103),Z525,Z525⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6002 u68 68),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6800 u68 68),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3794⟩,⟨⟨Z927,Z5411,Z927,Z927⟩,⟨(R Z1920 u103 103),(R (R Z6166 u64 64) u71 71),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2868,Z7355,Z2868,Z2868⟩,Z4265⟩,⟨⟨Z1114,(R Z5577 u56 56),Z1114,Z1114⟩,⟨Z2230,Z6394,Z2230,Z2230⟩,⟨(R u124 Z3084 124),Z7780,(R u124 Z3084 124),(R u124 Z3084 124)⟩,Z4444⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z5168 u56 56) u103 103),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u93 Z1487 93),(R Z5798 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2518 113),Z6648,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3493⟩,⟨⟨(R u12 Z569 12),Z5314,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1737,(R Z6034 u70 70),Z1737,Z1737⟩,⟨Z2677,(R Z6839 u68 68),Z2677,Z2677⟩,Z3854⟩,⟨⟨Z972,Z5448,Z972,Z972⟩,⟨(R u104 (R u72 Z2072 72) 104),Z6212,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨Z2946,Z7532,Z2946,Z2946⟩,(R Z4300 u56 56)⟩,⟨⟨Z1187,(R Z5621 u56 56),Z1187,Z1187⟩,⟨(R u12 Z2260 12),Z6434,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3158,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4628 u103 103),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1293 93),Z5674,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2356 109),(R Z6482 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3293⟩,⟨⟨(R u65 Z447 65),Z5221,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1508 29),Z5845,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2556 113),Z6690,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5352,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1814 u103 103),(R Z6088 u70 70),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2775,(R (R Z6882 u64 64) u68 68),Z2775,Z2775⟩,Z4152⟩,⟨⟨Z999,Z5494,Z999,Z999⟩,⟨Z2164,Z6268,Z2164,Z2164⟩,⟨Z2997,(R Z7643 u88 88),Z2997,Z2997⟩,(R Z4353 u56 56)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4718 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1359 u92 92),(R Z5721 u56 56),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u47 (R u45 Z2396 45) 47),Z6558,(R u47 (R u45 Z2396 45) 47),(R u47 (R u45 Z2396 45) 47)⟩,Z3320⟩,⟨⟨(R Z507 u76 76),(R Z5260 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1568 29),(R Z5966 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),(R Z6748 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩,⟨⟨Z894,Z5385,Z894,Z894⟩,⟨Z1846,(R Z6132 u71 71),Z1846,Z1846⟩,⟨Z2818,Z7181,Z2818,Z2818⟩,Z4234⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z5543 u103 103),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2188,Z6364,Z2188,Z2188⟩,⟨(R u124 Z3033 124),Z7738,(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4404⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5111 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z1418 28),(R Z5763 u103 103),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u113 Z2506 113),Z6594,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3388⟩,⟨⟨Z554,(R Z5291 u103 103),Z554,Z554⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6010 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6808 u68 68),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3800⟩,⟨⟨Z933,Z5421,Z933,Z933⟩,⟨(R (R (R Z1946 u37 37) u40 40) u46 46),Z6178,(R (R (R Z1946 u37 37) u40 40) u46 46),(R (R (R Z1946 u37 37) u40 40) u46 46)⟩,⟨(R u104 Z2874 104),Z7390,(R u104 Z2874 104),(R u104 Z2874 104)⟩,Z4274⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z5592,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z2238 u111 111),(R Z6402 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3092 124),Z7789,(R u124 Z3092 124),(R u124 Z3092 124)⟩,(R Z4454 u56 56)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z5179 u56 56),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1491 93),Z5809,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2523 49),Z6656,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5322,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1756,(R Z6046 u70 70),Z1756,Z1756⟩,⟨(R u113 Z2713 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩,⟨⟨Z982,(R Z5460 u56 56),Z982,Z982⟩,⟨(R u104 (R u72 Z2076 72) 104),Z6220,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨(R Z2970 u60 60),Z7559,(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4315⟩,⟨⟨(R (R Z1198 u71 71) u88 88),Z5632,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u124 Z2274 124),Z6442,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3195,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4652,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1322 28),(R Z5682 u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2361 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z465,Z5234,Z465,Z465⟩,⟨(R u93 Z1528 93),Z5855,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2575,(R Z6700 u64 64),Z2575,Z2575⟩,Z3635⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5358,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1820,(R Z6096 u70 70),Z1820,Z1820⟩,⟨Z2780,(R Z7017 u70 70),Z2780,Z2780⟩,(R Z4174 u56 56)⟩,⟨⟨(R u28 Z1003 28),Z5502,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2175,Z6276,Z2175,Z2175⟩,⟨Z3017,(R Z7653 u88 88),Z3017,Z3017⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5068,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1370 28),(R Z5731 u103 103),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R Z6566 u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,Z3337⟩,⟨⟨(R Z511 u76 76),Z5267,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5978 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2613 113),(R (R Z6763 u64 64) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3759⟩,⟨⟨Z908,(R (R Z5393 u56 56) u103 103),Z908,Z908⟩,⟨Z1852,(R Z6148 u71 71),Z1852,Z1852⟩,⟨Z2831,(R Z7256 u64 64),Z2831,Z2831⟩,Z4252⟩,⟨⟨(R u93 Z1076 93),(R Z5547 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u47 Z2206 47),Z6376,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3038,Z7751,Z3038,Z3038⟩,Z4416⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5133,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5773,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2510 113),Z6630,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3452⟩,⟨⟨Z558,(R Z5299 u56 56),Z558,Z558⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6018 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2665 124),(R (R Z6817 u64 64) u68 68),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3823⟩,⟨⟨Z959,Z5426,Z959,Z959⟩,⟨(R u104 Z1961 104),(R Z6186 u88 88),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2883 104),(R Z7500 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩,(R Z4282 u103 103)⟩,⟨⟨Z1148,(R Z5604 u56 56),Z1148,Z1148⟩,⟨Z2244,Z6414,Z2244,Z2244⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7826 u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩,Z4476⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5193,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1495 93),(R (R Z5819 u56 56) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),Z6664,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5329,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1761,(R (R Z6054 u70 70) u88 88),Z1761,Z1761⟩,⟨Z2731,(R Z6852 u68 68),Z2731,Z2731⟩,Z3874⟩,⟨⟨Z986,(R Z5469 u56 56),Z986,Z986⟩,⟨(R u109 Z2116 109),(R Z6230 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),(R Z7572 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4322⟩,⟨⟨Z1203,(R Z5639 u56 56),Z1203,Z1203⟩,⟨(R u124 Z2282 124),(R Z6454 u88 88),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3208,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4680 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1350,Z5693,Z1350,Z1350⟩,⟨Z2381,Z6542,Z2381,Z2381⟩,(R u124 Z3303 124)⟩,⟨⟨Z478,(R Z5243 u56 56),Z478,Z478⟩,⟨(R u93 Z1533 93),(R Z5865 u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),(R (R Z6721 u68 68) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3642⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5368,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1827,(R Z6106 u71 71),Z1827,Z1827⟩,⟨Z2784,(R (R Z7106 u64 64) u71 71),Z2784,Z2784⟩,Z4194⟩,⟨⟨(R u28 Z1007 28),Z5514,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2179,Z6288,Z2179,Z2179⟩,⟨(R Z3023 u60 60),(R Z7668 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5078,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1408 u92 92),Z5738,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6578,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3353⟩,⟨⟨(R u12 Z518 12),Z5279,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1593 93),(R Z5990 u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2617 113),(R (R Z6778 u64 64) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3765⟩,⟨⟨Z923,(R Z5404 u56 56),Z923,Z923⟩,⟨(R u104 Z1861 104),(R Z6156 u71 71),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2837 u103 103),(R Z7277 u64 64),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4258⟩,⟨⟨Z1095,(R (R Z5562 u56 56) u103 103),Z1095,Z1095⟩,⟨Z2223,Z6384,Z2223,Z2223⟩,⟨(R u124 Z3079 124),Z7761,(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4436⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5144 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5782,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2514 113),Z6638,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3458⟩,⟨⟨(R Z562 u76 76),(R Z5308 u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1733,(R (R Z6026 u64 64) u68 68),Z1733,Z1733⟩,⟨(R u124 Z2671 124),(R (R Z6823 u68 68) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3847⟩,⟨⟨Z968,Z5436,Z968,Z968⟩,⟨Z1996,Z6200,Z1996,Z1996⟩,⟨(R u113 Z2921 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4294⟩,⟨⟨Z1160,(R Z5613 u56 56),Z1160,Z1160⟩,⟨(R u12 Z2251 12),Z6426,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7844,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4506⟩⟩,⟨⟨⟨Z320,(R Z5204 u56 56),Z320,Z320⟩,⟨(R u93 Z1499 93),(R Z5827 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),(R Z6672 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3546⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5335,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1770,(R Z6068 u70 70),Z1770,Z1770⟩,⟨(R Z2757 u56 56),(R Z6865 u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3879⟩,⟨⟨(R u28 Z991 28),(R Z5477 u56 56),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2136,Z6242,Z2136,Z2136⟩,⟨(R u124 Z2985 124),Z7590,(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4334⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z5646,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 Z2316 109),(R Z6466 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3242,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4608 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1286 93),Z5667,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2325 109),(R Z6476 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z434 65),Z5216,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),(R (R Z5834 u56 56) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),Z6682,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨(R Z722 u70 70),Z5347,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1791,(R Z6082 u70 70),Z1791,Z1791⟩,⟨Z2771,(R (R Z6873 u64 64) u68 68),Z2771,Z2771⟩,Z4138⟩,⟨⟨Z996,(R (R Z5484 u56 56) u103 103),Z996,Z996⟩,⟨(R (R Z2158 u41 41) u46 46),Z6258,(R (R Z2158 u41 41) u46 46),(R (R Z2158 u41 41) u46 46)⟩,⟨Z2990,(R Z7622 u64 64),Z2990,Z2990⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4713 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1356 u92 92),(R Z5713 u56 56),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u47 (R u45 Z2393 45) 47),Z6552,(R u47 (R u45 Z2393 45) 47),(R u47 (R u45 Z2393 45) 47)⟩,Z3317⟩,⟨⟨Z504,Z5253,Z504,Z504⟩,⟨(R u29 Z1555 29),(R (R Z5960 u68 68) u71 71),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2590 49),(R (R Z6741 u68 68) u71 71),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5378 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,(R (R Z6122 u71 71) u88 88),Z1838,Z1838⟩,⟨Z2807,(R Z7165 u71 71),Z2807,Z2807⟩,Z4216⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5537,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2185,(R Z6354 u88 88),Z2185,Z2185⟩,⟨(R u124 Z3030 124),(R (R Z7684 u64 64) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5097,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1414 28),(R Z5748 u56 56),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2497 49),Z6588,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3375⟩,⟨⟨Z531,(R Z5286 u103 103),Z531,Z531⟩,⟨(R u80 Z1642 80),(R Z6004 u68 68),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2651 u56 56),(R Z6803 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3795⟩,⟨⟨Z929,(R Z5413 u56 56),Z929,Z929⟩,⟨Z1924,(R (R Z6168 u64 64) u71 71),Z1924,Z1924⟩,⟨(R u104 Z2869 104),Z7363,(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z4266⟩,⟨⟨Z1116,Z5579,Z1116,Z1116⟩,⟨Z2235,Z6396,Z2235,Z2235⟩,⟨(R u124 Z3086 124),(R Z7781 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩,Z4446⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5171 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1488 93),Z5802,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),(R Z6650 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5317,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1749,(R Z6036 u70 70),Z1749,Z1749⟩,⟨Z2681,(R Z6841 u68 68),Z2681,Z2681⟩,Z3855⟩,⟨⟨Z979,Z5449,Z979,Z979⟩,⟨(R u104 Z2073 104),Z6214,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2965,Z7547,Z2965,Z2965⟩,Z4306⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R Z5627 u103 103),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2269,Z6436,Z2269,Z2269⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4632 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1299 93),Z5675,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2358 109),(R Z6484 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3294⟩,⟨⟨Z455,Z5223,Z455,Z455⟩,⟨(R u29 Z1509 29),Z5846,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),Z6692,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨(R u80 Z806 80),Z5353,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1815,(R Z6090 u70 70),Z1815,Z1815⟩,⟨Z2776,(R Z6952 u70 70),Z2776,Z2776⟩,(R Z4160 u103 103)⟩,⟨⟨(R u28 Z1000 28),(R Z5495 u56 56),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2166,Z6270,Z2166,Z2166⟩,⟨Z2999,(R Z7645 u88 88),Z2999,Z2999⟩,(R Z4354 u56 56)⟩⟩,⟨⟨⟨Z35,(R Z4720 u56 56),Z35,Z35⟩,⟨Z1360,(R Z5726 u103 103),Z1360,Z1360⟩,⟨(R u47 (R u45 Z2397 45) 47),Z6560,(R u47 (R u45 Z2397 45) 47),(R u47 (R u45 Z2397 45) 47)⟩,Z3325⟩,⟨⟨(R Z508 u76 76),Z5261,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1580 93),(R Z5968 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2604 113),(R (R Z6752 u68 68) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3715⟩,⟨⟨Z904,(R Z5386 u56 56),Z904,Z904⟩,⟨Z1847,(R Z6134 u71 71),Z1847,Z1847⟩,⟨Z2820,(R Z7187 u64 64),Z2820,Z2820⟩,(R Z4238 u56 56)⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z5544,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨(R u124 Z3034 124),Z7739,(R u124 Z3034 124),(R u124 Z3034 124)⟩,(R Z4405 u56 56)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5122,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5768,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u113 Z2507 113),Z6596,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3405⟩,⟨⟨Z555,Z5293,Z555,Z555⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6012 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2659 124),(R Z6812 u68 68),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3811⟩,⟨⟨Z934,Z5422,Z934,Z934⟩,⟨(R (R (R Z1948 u37 37) u40 40) u46 46),Z6180,(R (R (R Z1948 u37 37) u40 40) u46 46),(R (R (R Z1948 u37 37) u40 40) u46 46)⟩,⟨Z2877,(R Z7489 u88 88),Z2877,Z2877⟩,Z4276⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5593,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z2240 u111 111),(R Z6404 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3095 124),Z7818,(R u124 Z3095 124),(R u124 Z3095 124)⟩,Z4462⟩⟩,⟨⟨⟨Z256,(R Z5183 u56 56),Z256,Z256⟩,⟨(R u93 Z1492 93),Z5810,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2524 49),Z6658,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨(R u12 Z580 12),(R Z5323 u56 56),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1757,(R Z6048 u70 70),Z1757,Z1757⟩,⟨(R u113 Z2714 113),(R Z6849 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩,⟨⟨Z983,Z5462,Z983,Z983⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6222,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z2971,(R Z7560 u64 64),Z2971,Z2971⟩,Z4316⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z5633,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u124 Z2276 124),Z6444,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3205,(R Z4558 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1323 28),(R (R Z5683 u56 56) u103 103),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2362 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3299⟩,⟨⟨(R u12 Z471 12),Z5235,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1530 93),Z5856,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2576 49),Z6704,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3637⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5359 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1821,(R (R Z6098 u64 64) u70 70),Z1821,Z1821⟩,⟨Z2781,(R (R Z7021 u64 64) u70 70),Z2781,Z2781⟩,(R Z4176 u56 56)⟩,⟨⟨(R u28 Z1004 28),(R Z5505 u56 56),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2176,Z6278,Z2176,Z2176⟩,⟨Z3018,(R Z7654 u88 88),Z3018,Z3018⟩,Z4372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5072,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1380,Z5732,Z1380,Z1380⟩,⟨(R u80 Z2474 80),(R Z6568 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3339⟩,⟨⟨Z512,Z5272,Z512,Z512⟩,⟨(R u93 Z1590 93),(R Z5980 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2614 113),(R (R Z6767 u68 68) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3761⟩,⟨⟨Z920,(R Z5396 u103 103),Z920,Z920⟩,⟨(R u104 Z1855 104),(R Z6150 u71 71),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2834 u103 103),Z7258,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4254⟩,⟨⟨(R u93 Z1077 93),Z5554,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2209,Z6378,Z2209,Z2209⟩,⟨Z3042,Z7752,Z3042,Z3042⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5137,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5775 u56 56),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u113 Z2511 113),Z6632,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩,⟨⟨(R Z559 u76 76),(R Z5303 u56 56),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6020 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,(R (R Z6819 u68 68) u88 88),Z2667,Z2667⟩,Z3830⟩,⟨⟨Z960,(R Z5427 u56 56),Z960,Z960⟩,⟨(R u104 Z1962 104),Z6194,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2888 u88 88),(R Z7505 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩,(R Z4284 u103 103)⟩,⟨⟨Z1154,Z5610,Z1154,Z1154⟩,⟨(R u12 Z2246 12),Z6416,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7831 u64 64),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩,Z4496⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5194,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1496 93),(R Z5823 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),Z6666,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5330,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1762,(R (R Z6056 u70 70) u88 88),Z1762,Z1762⟩,⟨Z2734,(R (R Z6855 u64 64) u68 68),Z2734,Z2734⟩,Z3875⟩,⟨⟨Z988,(R Z5473 u103 103),Z988,Z988⟩,⟨(R u109 Z2121 109),(R Z6232 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,(R Z7575 u88 88),Z2979,Z2979⟩,Z4326⟩,⟨⟨Z1206,Z5641,Z1206,Z1206⟩,⟨(R Z2290 u76 76),(R Z6456 u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3209,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4694 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1351,(R Z5698 u56 56),Z1351,Z1351⟩,⟨(R u47 (R u45 Z2383 45) 47),Z6544,(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,Z3305⟩,⟨⟨Z492,Z5246,Z492,Z492⟩,⟨(R u93 Z1534 93),Z5868,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2586 49),(R (R Z6722 u68 68) u70 70),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5369 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,(R Z6114 u71 71),Z1828,Z1828⟩,⟨Z2785,(R (R Z7111 u71 71) u88 88),Z2785,Z2785⟩,Z4196⟩,⟨⟨Z1008,Z5516,Z1008,Z1008⟩,⟨Z2180,(R Z6290 u64 64),Z2180,Z2180⟩,⟨Z3025,(R Z7669 u88 88),Z3025,Z3025⟩,Z4380⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5083,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1409 u92 92),(R Z5739 u56 56),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u80 Z2480 80),Z6580,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3357⟩,⟨⟨(R u12 Z519 12),Z5280,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1594 93),(R Z5992 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2626,(R Z6793 u68 68),Z2626,Z2626⟩,Z3767⟩,⟨⟨Z924,Z5406,Z924,Z924⟩,⟨(R Z1868 u68 68),(R Z6158 u71 71),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2838 u103 103),Z7285,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4259⟩,⟨⟨Z1107,Z5566,Z1107,Z1107⟩,⟨Z2224,Z6386,Z2224,Z2224⟩,⟨(R u124 Z3080 124),Z7776,(R u124 Z3080 124),(R u124 Z3080 124)⟩,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5161 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1484 93),(R Z5785 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z6640,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3488⟩,⟨⟨(R Z563 u76 76),(R Z5309 u56 56),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1734,(R (R Z6028 u64 64) u68 68),Z1734,Z1734⟩,⟨(R u124 Z2672 124),(R (R Z6825 u68 68) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3848⟩,⟨⟨Z969,Z5438,Z969,Z969⟩,⟨(R u104 (R u72 Z2069 72) 104),Z6206,(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨(R u113 Z2927 113),Z7522,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4296⟩,⟨⟨Z1165,Z5615,Z1165,Z1165⟩,⟨Z2253,Z6428,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7846,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4516⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5207,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1500,(R (R Z5828 u56 56) u103 103),Z1500,Z1500⟩,⟨(R u113 Z2549 113),Z6674,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3547⟩,⟨⟨Z671,(R Z5336 u56 56),Z671,Z671⟩,⟨Z1786,(R Z6074 u70 70),Z1786,Z1786⟩,⟨Z2762,(R Z6867 u68 68),Z2762,Z2762⟩,Z3881⟩,⟨⟨Z992,Z5479,Z992,Z992⟩,⟨Z2150,Z6244,Z2150,Z2150⟩,⟨(R u124 Z2986 124),Z7598,(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4336⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z5649 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 Z2317 109),(R Z6468 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3258 u111 111),Z4588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1287 93),(R Z5668 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2326 109),(R Z6478 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u65 Z441 65),Z5217,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1506 29),Z5838,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2554 113),Z6684,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3614⟩,⟨⟨Z724,(R Z5348 u56 56),Z724,Z724⟩,⟨(R Z1812 u103 103),(R Z6084 u70 70),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2773,(R Z6876 u68 68),Z2773,Z2773⟩,Z4142⟩,⟨⟨(R u28 Z997 28),Z5489,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R (R Z2159 u41 41) u46 46),Z6260,(R (R Z2159 u41 41) u46 46),(R (R Z2159 u41 41) u46 46)⟩,⟨Z2991,Z7625,Z2991,Z2991⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4714 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1357 u92 92),Z5719,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u47 (R u45 Z2394 45) 47),Z6554,(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,Z3318⟩,⟨⟨Z505,(R Z5254 u56 56),Z505,Z505⟩,⟨(R u29 Z1556 29),(R Z5962 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),(R (R Z6742 u68 68) u71 71),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5380,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1844 u40 40),(R (R Z6124 u71 71) u88 88),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2815,(R (R Z7169 u64 64) u71 71),Z2815,Z2815⟩,Z4220⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5538 u56 56),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2186,(R Z6356 u88 88),Z2186,Z2186⟩,⟨(R u124 Z3031 124),Z7734,(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4388⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z5098 u56 56),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u28 Z1415 28),(R Z5749 u56 56),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u49 Z2498 49),Z6590,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3382⟩,⟨⟨Z550,(R (R Z5288 u56 56) u103 103),Z550,Z550⟩,⟨(R u80 Z1648 80),(R Z6006 u68 68),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2652 u60 60),(R (R Z6805 u64 64) u68 68),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3797⟩,⟨⟨Z931,(R Z5414 u56 56),Z931,Z931⟩,⟨Z1943,Z6170,Z1943,Z1943⟩,⟨Z2871,Z7379,Z2871,Z2871⟩,Z4270⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z5580,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z2236 u111 111),(R Z6398 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3089 124),Z7782,(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4450⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5172,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1489 93),(R Z5803 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2521 113),(R Z6652 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩,⟨⟨(R u12 Z574 12),Z5318,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1751,(R Z6038 u70 70),Z1751,Z1751⟩,⟨(R u49 Z2682 49),(R Z6842 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3856⟩,⟨⟨Z980,(R Z5450 u56 56),Z980,Z980⟩,⟨(R u104 (R u72 Z2074 72) 104),Z6216,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨(R Z2967 u60 60),(R Z7551 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4313⟩,⟨⟨(R Z1196 u88 88),(R (R Z5628 u56 56) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2270,Z6438,Z2270,Z2270⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4538 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4644 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R Z5676 u56 56),Z1307,Z1307⟩,⟨(R u109 Z2359 109),(R Z6486 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z459,(R Z5227 u103 103),Z459,Z459⟩,⟨(R u29 Z1510 29),(R Z5848 u56 56),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2558 113),Z6694,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩,⟨⟨(R u80 Z807 80),Z5356,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1817 u103 103),(R Z6092 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2777,(R (R Z6975 u70 70) u88 88),Z2777,Z2777⟩,Z4170⟩,⟨⟨Z1001,(R Z5499 u56 56),Z1001,Z1001⟩,⟨Z2170,Z6272,Z2170,Z2170⟩,⟨Z3011,(R Z7646 u88 88),Z3011,Z3011⟩,(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4730,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1368 28),(R Z5727 u103 103),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u47 (R u45 Z2398 45) 47),Z6562,(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,Z3326⟩,⟨⟨(R Z509 u76 76),Z5263,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1581 93),(R Z5974 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2605 113),(R Z6757 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3716⟩,⟨⟨Z906,(R Z5391 u103 103),Z906,Z906⟩,⟨(R u104 Z1849 104),(R Z6142 u71 71),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2822,(R Z7231 u88 88),Z2822,Z2822⟩,Z4246⟩,⟨⟨(R u29 Z1044 29),Z5545,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2197,Z6368,Z2197,Z2197⟩,⟨(R u124 Z3035 124),(R Z7740 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩,(R Z4406 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5128,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z5770 u56 56),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u113 Z2508 113),(R Z6598 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3434⟩,⟨⟨Z556,Z5297,Z556,Z556⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6014 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2662 124),(R Z6814 u68 68),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3813⟩,⟨⟨Z936,(R Z5423 u103 103),Z936,Z936⟩,⟨(R (R Z1950 u40 40) u46 46),Z6182,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u104 Z2878 104),Z7495,(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z4278⟩,⟨⟨(R Z1146 u70 70),(R Z5594 u56 56),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z2241 u111 111),Z6410,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3099 124),(R Z7822 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩,Z4466⟩⟩,⟨⟨⟨Z267,Z5186,Z267,Z267⟩,⟨(R u93 Z1493 93),(R Z5813 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2525 49),Z6660,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3503⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5327,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1759,(R Z6050 u70 70),Z1759,Z1759⟩,⟨(R u113 Z2719 113),(R Z6850 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩,⟨⟨Z984,Z5464,Z984,Z984⟩,⟨(R u109 Z2110 109),Z6224,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2973 124),(R Z7565 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4318⟩,⟨⟨(R Z1200 u71 71),(R Z5634 u56 56),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2279,(R Z6446 u64 64),Z2279,Z2279⟩,Z3206,(R Z4560 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4660 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1327,(R Z5686 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2363 109),Z6534,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u12 Z472 12),(R Z5239 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1531 93),(R Z5858 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),(R Z6708 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3639⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5361,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1822,(R (R Z6100 u64 64) u70 70),Z1822,Z1822⟩,⟨Z2782,(R Z7029 u70 70),Z2782,Z2782⟩,Z4186⟩,⟨⟨Z1005,Z5511,Z1005,Z1005⟩,⟨Z2177,Z6280,Z2177,Z2177⟩,⟨(R Z3020 u60 60),(R (R Z7659 u64 64) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5073,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1406,Z5733,Z1406,Z1406⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6574,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3351⟩,⟨⟨(R u12 Z513 12),(R Z5273 u56 56),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1591 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2615 113),(R Z6772 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3763⟩,⟨⟨Z921,(R Z5399 u56 56),Z921,Z921⟩,⟨(R u104 Z1856 104),(R Z6152 u71 71),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2835,(R Z7264 u64 64),Z2835,Z2835⟩,Z4255⟩,⟨⟨(R u93 Z1082 93),(R Z5555 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2213 u41 41),Z6380,(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨Z3044,(R Z7753 u64 64),Z3044,Z3044⟩,Z4426⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5138,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5777,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u113 Z2512 113),Z6634,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3455⟩,⟨⟨(R Z560 u76 76),Z5305,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1712,(R Z6022 u68 68),Z1712,Z1712⟩,⟨(R u124 Z2668 124),(R (R Z6820 u68 68) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3842⟩,⟨⟨Z962,Z5433,Z962,Z962⟩,⟨(R Z1975 u70 70),Z6196,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2893,(R Z7506 u88 88),Z2893,Z2893⟩,Z4288⟩,⟨⟨Z1155,Z5611,Z1155,Z1155⟩,⟨Z2247,Z6422,Z2247,Z2247⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7832 u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩,(R Z4498 u56 56)⟩⟩,⟨⟨⟨Z314,Z5196,Z314,Z314⟩,⟨(R u93 Z1497 93),(R (R Z5824 u56 56) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),Z6668,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3536⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5331,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1763,(R Z6062 u70 70),Z1763,Z1763⟩,⟨Z2742,(R Z6863 u68 68),Z2742,Z2742⟩,Z3877⟩,⟨⟨Z989,Z5474,Z989,Z989⟩,⟨(R u109 Z2128 109),Z6238,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2983 124),(R (R Z7577 u64 64) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4330⟩,⟨⟨Z1212,(R Z5643 u56 56),Z1212,Z1212⟩,⟨(R u109 Z2314 109),(R Z6458 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3211,(R Z4573 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4696 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1353,Z5700,Z1353,Z1353⟩,⟨(R u47 (R u45 Z2384 45) 47),Z6546,(R u47 (R u45 Z2384 45) 47),(R u47 (R u45 Z2384 45) 47)⟩,(R u124 Z3307 124)⟩,⟨⟨Z495,Z5248,Z495,Z495⟩,⟨(R u93 Z1535 93),(R (R Z5954 u68 68) u70 70),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2587 49),(R (R Z6725 u68 68) u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5374 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1832,(R Z6116 u71 71),Z1832,Z1832⟩,⟨Z2786,(R (R (R Z7117 u64 64) u71 71) u88 88),Z2786,Z2786⟩,Z4202⟩,⟨⟨(R u28 Z1009 28),(R Z5517 u56 56),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2182,(R Z6292 u64 64),Z2182,Z2182⟩,⟨(R u124 Z3026 124),(R (R Z7672 u64 64) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4381⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5084 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1410 u92 92),(R Z5743 u56 56),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6582,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3359⟩,⟨⟨(R u12 Z522 12),(R Z5281 u56 56),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1595 93),(R Z5994 u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2628,(R (R Z6794 u68 68) u88 88),Z2628,Z2628⟩,Z3774⟩,⟨⟨Z925,(R Z5408 u56 56),Z925,Z925⟩,⟨(R u109 Z1905 109),(R Z6160 u71 71),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2839 u103 103),(R Z7291 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4260⟩,⟨⟨Z1108,(R Z5568 u56 56),Z1108,Z1108⟩,⟨Z2225,Z6390,Z2225,Z2225⟩,⟨(R u124 Z3081 124),Z7777,(R u124 Z3081 124),(R u124 Z3081 124)⟩,(R Z4440 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5166 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1485 93),(R Z5791 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),Z6644,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3489⟩,⟨⟨(R u12 Z567 12),Z5312,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1735,(R (R Z6030 u70 70) u71 71),Z1735,Z1735⟩,⟨Z2673,(R (R Z6826 u68 68) u88 88),Z2673,Z2673⟩,Z3850⟩,⟨⟨Z970,(R Z5439 u56 56),Z970,Z970⟩,⟨(R u104 Z2070 104),Z6208,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u113 Z2933 113),Z7524,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4297 u56 56)⟩,⟨⟨Z1167,Z5616,Z1167,Z1167⟩,⟨(R u12 Z2255 12),Z6430,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u109 (R u93 Z3150 93) 109),Z4520⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5210,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1502 29),(R Z5830 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2550 113),Z6676,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3550⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5340,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1787,(R Z6076 u70 70),Z1787,Z1787⟩,⟨Z2764,(R (R Z6868 u64 64) u68 68),Z2764,Z2764⟩,Z4122⟩,⟨⟨Z993,Z5480,Z993,Z993⟩,⟨Z2151,(R Z6246 u88 88),Z2151,Z2151⟩,⟨(R u124 Z2987 124),Z7599,(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R Z4338 u103 103)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z5658,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 Z2322 109),(R Z6470 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3259,(R Z4592 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1292 93),Z5671,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6480 u88 88),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3292⟩,⟨⟨(R u65 Z446 65),(R Z5218 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1507 29),(R Z5843 u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),(R Z6688 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3615⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z5351,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R Z1813 u103 103),(R Z6086 u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2774,(R (R Z6877 u64 64) u68 68),Z2774,Z2774⟩,Z4146⟩,⟨⟨(R u28 Z998 28),(R Z5490 u56 56),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z2162 u46 46),Z6266,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2992,(R Z7629 u64 64),Z2992,Z2992⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4717 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1358,Z5720,Z1358,Z1358⟩,⟨(R u47 (R u45 Z2395 45) 47),Z6556,(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,Z3319⟩,⟨⟨(R Z506 u76 76),Z5256,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1557 29),(R Z5964 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2602 113),(R (R Z6744 u68 68) u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3677⟩,⟨⟨Z883,Z5381,Z883,Z883⟩,⟨(R u104 Z1845 104),(R Z6130 u71 71),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2817,(R Z7176 u88 88),Z2817,Z2817⟩,(R Z4224 u103 103)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5542,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2187,Z6362,Z2187,Z2187⟩,⟨(R u124 Z3032 124),Z7735,(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R Z4392 u103 103)⟩⟩,⟨⟨⟨Z88,Z5105,Z88,Z88⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5762 u103 103),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u49 Z2505 49),Z6592,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3385⟩,⟨⟨Z551,(R Z5290 u103 103),Z551,Z551⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6008 u68 68),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6806 u68 68) u88 88),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3799⟩,⟨⟨Z932,Z5418,Z932,Z932⟩,⟨(R (R (R Z1945 u37 37) u40 40) u46 46),Z6172,(R (R (R Z1945 u37 37) u40 40) u46 46),(R (R (R Z1945 u37 37) u40 40) u46 46)⟩,⟨(R u104 Z2872 104),(R Z7382 u64 64),(R u104 Z2872 104),(R u104 Z2872 104)⟩,Z4273⟩,⟨⟨(R Z1143 u88 88),Z5588,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2237 u111 111),(R Z6400 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3090 124),(R Z7786 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5173,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1490 93),(R Z5807 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,Z6654,Z2522,Z2522⟩,Z3498⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5319 u103 103),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1753,(R Z6040 u70 70),Z1753,Z1753⟩,⟨(R u113 Z2708 113),(R Z6844 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3857⟩,⟨⟨Z981,Z5459,Z981,Z981⟩,⟨(R u104 (R u72 Z2075 72) 104),Z6218,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨(R Z2968 u60 60),(R Z7556 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩,Z4314⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R Z5631 u103 103),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u124 Z2271 124),Z6440,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R (R Z3183 u46 46) u61 61),(R Z4540 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4648 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z1321 28),(R Z5681 u103 103),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2360 109),(R Z6488 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u12 Z460 12),(R Z5231 u56 56),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1527 93),(R Z5853 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2574,Z6696,Z2574,Z2574⟩,Z3633⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5357,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1818,(R Z6094 u70 70),Z1818,Z1818⟩,⟨Z2778,(R Z6994 u70 70),Z2778,Z2778⟩,Z4172⟩,⟨⟨Z1002,Z5501,Z1002,Z1002⟩,⟨Z2171,Z6274,Z2171,Z2171⟩,⟨Z3012,(R (R Z7651 u64 64) u88 88),Z3012,Z3012⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5065 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1369 28),(R (R Z5728 u56 56) u103 103),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2435,Z6564,Z2435,Z2435⟩,Z3328⟩,⟨⟨Z510,(R Z5264 u56 56),Z510,Z510⟩,⟨(R u93 Z1582 93),(R Z5976 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2612 113),(R Z6760 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩,⟨⟨Z907,(R Z5392 u103 103),Z907,Z907⟩,⟨(R u104 Z1850 104),(R Z6146 u71 71),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2828,Z7250,Z2828,Z2828⟩,Z4250⟩,⟨⟨(R u93 Z1070 93),Z5546,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2198,Z6374,Z2198,Z2198⟩,⟨Z3037,Z7748,Z3037,Z3037⟩,(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5132,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 Z1424 28),Z5772,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u113 Z2509 113),(R Z6600 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3451⟩,⟨⟨Z557,Z5298,Z557,Z557⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6016 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2663 124),(R Z6815 u68 68),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3816⟩,⟨⟨Z957,Z5425,Z957,Z957⟩,⟨(R u104 Z1951 104),Z6184,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 Z2880 104),Z7498,(R u104 Z2880 104),(R u104 Z2880 104)⟩,Z4280⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5603,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2242,Z6412,Z2242,Z2242⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7825,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩,Z4470⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5188 u56 56),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1494 93),(R Z5818 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),Z6662,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5328,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1760,(R Z6052 u70 70),Z1760,Z1760⟩,⟨(R u113 Z2720 113),(R Z6851 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3873⟩,⟨⟨Z985,Z5467,Z985,Z985⟩,⟨(R u109 Z2115 109),Z6228,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2975 124),(R Z7571 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4319⟩,⟨⟨Z1202,Z5638,Z1202,Z1202⟩,⟨(R u124 Z2280 124),(R Z6448 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3207,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4678 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1341,Z5688,Z1341,Z1341⟩,⟨(R u109 Z2365 109),Z6536,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u12 Z475 12),Z5242,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1532 93),(R Z5864 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2578 49),(R Z6712 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3641⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5363,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1826,(R Z6102 u71 71),Z1826,Z1826⟩,⟨Z2783,(R Z7100 u71 71),Z2783,Z2783⟩,Z4190⟩,⟨⟨(R u28 Z1006 28),Z5512,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2178,Z6284,Z2178,Z2178⟩,⟨(R Z3021 u60 60),(R Z7667 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4376⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5074,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1407 u92 92),(R Z5734 u56 56),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u104 Z2478 104),Z6576,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3352⟩,⟨⟨(R u12 Z515 12),Z5276,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1592 93),(R (R Z5984 u68 68) u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2616 113),(R Z6775 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3764⟩,⟨⟨Z922,Z5403,Z922,Z922⟩,⟨Z1858,(R Z6154 u71 71),Z1858,Z1858⟩,⟨(R Z2836 u103 103),Z7274,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4257⟩,⟨⟨(R u93 Z1083 93),(R Z5560 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2217,Z6382,Z2217,Z2217⟩,⟨Z3051,(R Z7758 u64 64),Z3051,Z3051⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5143,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u28 Z1435 28) u60 60),Z5778,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u113 Z2513 113),Z6636,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3456⟩,⟨⟨(R Z561 u76 76),Z5306,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1723,(R Z6024 u68 68),Z1723,Z1723⟩,⟨(R u124 Z2669 124),(R (R Z6822 u68 68) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3843⟩,⟨⟨Z967,Z5434,Z967,Z967⟩,⟨(R u47 Z1995 47),Z6198,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u49 Z2895 49),(R Z7509 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4292⟩,⟨⟨Z1158,Z5612,Z1158,Z1158⟩,⟨(R u12 Z2249 12),Z6424,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7835,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩,(R Z4500 u56 56)⟩⟩,⟨⟨⟨Z317,Z5203,Z317,Z317⟩,⟨(R u93 Z1498 93),(R Z5826 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),(R Z6670 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3545⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5333,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,(R Z6066 u70 70),Z1765,Z1765⟩,⟨Z2754,(R Z6864 u68 68),Z2754,Z2754⟩,Z3878⟩,⟨⟨Z990,Z5476,Z990,Z990⟩,⟨Z2133,Z6240,Z2133,Z2133⟩,⟨(R u124 Z2984 124),Z7588,(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4332⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z5645,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2315 109),(R Z6460 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u47 Z3228 47),(R Z4576 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1354 u92 92),Z5701,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u47 (R u45 Z2385 45) 47),Z6548,(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,(R u124 Z3308 124)⟩,⟨⟨Z502,(R Z5250 u103 103),Z502,Z502⟩,⟨(R u93 Z1536 93),(R (R Z5956 u68 68) u70 70),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5375,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R Z6118 u71 71),Z1833,Z1833⟩,⟨Z2787,(R Z7154 u71 71),Z2787,Z2787⟩,Z4210⟩,⟨⟨Z1019,Z5522,Z1019,Z1019⟩,⟨Z2183,Z6350,Z2183,Z2183⟩,⟨(R u124 Z3028 124),(R (R Z7677 u64 64) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5089,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1411 u92 92),Z5745,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2490 49),Z6584,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3372⟩,⟨⟨Z524,Z5284,Z524,Z524⟩,⟨Z1606,(R Z5996 u68 68),Z1606,Z1606⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6799 u68 68),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3793⟩,⟨⟨Z926,Z5410,Z926,Z926⟩,⟨(R u109 Z1906 109),(R Z6164 u71 71),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2867,(R Z7336 u88 88),Z2867,Z2867⟩,Z4262⟩,⟨⟨Z1111,(R Z5573 u56 56),Z1111,Z1111⟩,⟨Z2229,Z6392,Z2229,Z2229⟩,⟨(R u124 Z3083 124),Z7779,(R u124 Z3083 124),(R u124 Z3083 124)⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5167 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1486 93),(R (R Z5792 u56 56) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),Z6646,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3491⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5313,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1736,(R (R Z6032 u70 70) u71 71),Z1736,Z1736⟩,⟨(R u124 Z2674 124),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3852⟩,⟨⟨Z971,Z5442,Z971,Z971⟩,⟨(R u104 (R u72 Z2071 72) 104),Z6210,(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨Z2942,(R Z7530 u64 64),Z2942,Z2942⟩,(R Z4298 u56 56)⟩,⟨⟨Z1170,Z5620,Z1170,Z1170⟩,⟨(R u12 Z2257 12),Z6432,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u109 (R u93 Z3151 93) 109),Z4526⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5213,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1503 29),(R Z5831 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2551 113),Z6678,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3585⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5342,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1788,(R Z6078 u70 70),Z1788,Z1788⟩,⟨Z2768,(R Z6869 u68 68),Z2768,Z2768⟩,Z4126⟩,⟨⟨(R u28 Z994 28),(R Z5482 u103 103),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z2152,(R Z6248 u88 88),Z2152,Z2152⟩,⟨(R u124 Z2988 124),Z7614,(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R Z4340 u103 103)⟩,⟨⟨(R u29 Z1266 29),(R Z5659 u56 56),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2323 109),(R Z6472 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3260 u111 111),Z4602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24378 ok24378)
