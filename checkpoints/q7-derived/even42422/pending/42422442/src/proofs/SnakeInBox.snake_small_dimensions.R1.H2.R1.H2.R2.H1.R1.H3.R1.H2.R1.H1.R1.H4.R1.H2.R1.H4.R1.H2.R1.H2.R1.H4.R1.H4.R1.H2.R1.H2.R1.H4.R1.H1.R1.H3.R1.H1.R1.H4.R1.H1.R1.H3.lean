import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s38045 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 7674728314962298044424) (lf 57349)) (node (lf 15503646887) (lf 1080959579020197934) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 918820091528314908) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 1144031961552699456) (lf 1990887) (lf 1990887))) (node (node (lf 1140924423) (lf 3375425) (lf 7674584206371291693076) (lf 1140924423)) (node (lf 8707709976289488486540) (lf 963880284506996808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1135030262003662878) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 138000521560072) (lf 16175145161) (lf 16175145161))) (node (node (lf 82814444134824463330082835) (lf 3408241) (lf 1044936280431722552) (lf 82814444134824463330082835)) (node (lf 134702591025317) (lf 774704900767711248) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 7896017207143898185774) (lf 15101206729) (lf 15101206729)) (node (lf 17114718443) (lf 1130531059885998102) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164980977407000588) (lf 107212853215260) (lf 1062977069904658536) (lf 10478164980977407000588)) (node (lf 1466539) (lf 117653516058640) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 138550545383476) (lf 1827027) (lf 1827027)) (node (lf 17114783959) (lf 1044942876092203076) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335435) (lf 3457297) (lf 1108004264716713992) (lf 1335435)) (node (lf 15637815461) (lf 138550546030644) (lf 15637815461) (lf 15637815461)) (node (lf 127008023060679) (lf 6715389548831227346974) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 8265105225299742343240) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3424585) (lf 7674584207470803320854) (lf 1155085)) (node (lf 131403519221927) (lf 1080976073842098252) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 7527082324569524437036) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1130533257969762312) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 3219847) (lf 1071971072335528016) (lf 99516339626131)) (node (lf 65424633258023) (lf 900806791724777488) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308434414017740820) (lf 963865983540789294) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175194349) (lf 1130531060825522212) (lf 16175194349) (lf 16175194349))) (node (node (lf 14966579351) (lf 878296495940796446) (lf 14966579351) (lf 14966579351)) (node (lf 16980091061) (lf 1144026463994478608) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1008906378532094006) (lf 6241755165) (lf 6241755165)) (node (lf 2023609) (lf 138003206504528) (lf 2023609) (lf 2023609)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 1071953477733564428) (lf 9463472261)) (node (lf 3020251147) (lf 138551552819254) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 7527082316872943042590) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1135030265090670668) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835717) (lf 3490133) (lf 828759099465728036) (lf 112711552835717)) (node (lf 11879702701) (lf 139648916504660) (lf 11879702701) (lf 11879702701)) (node (lf 14027415751) (lf 94563637657644) (lf 14027415751) (lf 14027415751)) (node (lf 139104396091621) (lf 1130537656284774412) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100615985488019) (lf 107214061027344) (lf 972891881070002232) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 1080958476085461008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 1135024765519183918) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913395) (lf 101166881923128) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 138549068849182) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 7526983236581629083676) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 138550679601206) (lf 17114603743) (lf 17114603743)) (node (lf 2056435) (lf 1108013062084804712) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543626759) (lf 3375405) (lf 7674584203072756809742) (lf 1543626759)) (node (lf 11068532857727317475340) (lf 131952334995520) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560262142083443769540) (lf 138549068824606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 1135030265761759318) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 3514795) (lf 9002947946860493013028) (lf 96217938911367)) (node (lf 1482805) (lf 138553498820704) (lf 1482805) (lf 1482805)) (node (lf 1071978770662473870) (lf 138550008512556) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1957999) (lf 1130512368053829652) (lf 1957999) (lf 1957999))) (node (node (lf 3825377289) (lf 123151745310736) (lf 1044953873959944260) (lf 3825377289)) (node (lf 1007677) (lf 963869282075574288) (lf 1007677) (lf 1007677)) (node (lf 123159866687688) (lf 98961684168756) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980549861) (lf 1130517868027969592) (lf 16980549861) (lf 16980549861))) (node (node (lf 15369281669) (lf 138551552737324) (lf 15369281669) (lf 15369281669)) (node (lf 614467) (lf 8855247889082935050268) (lf 614467) (lf 614467)) (node (lf 1843421) (lf 138551887462464) (lf 1843421) (lf 1843421)) (node (lf 2089201) (lf 7674584199774221926408) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 548883) (lf 3178761) (lf 7674737322161552801800) (lf 548883)) (node (lf 11879637157) (lf 138551552753710) (lf 11879637157) (lf 11879637157)) (node (lf 1026930679425286276) (lf 9371864809538799108124) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 138554572144704) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 3506497) (lf 7231952420594004721684) (lf 13490004103)) (node (lf 25841409253391) (lf 1080973874818842696) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 6641611587432091074604) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1130511267736879112) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 3539313) (lf 1107986675215024184) (lf 12013723795)) (node (lf 134702322458773) (lf 85766202163216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 819750793988456494) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 1130538756467507222) (lf 17114718383) (lf 17114718383))) (node (node (lf 12684861589) (lf 918820090991370268) (lf 12684861589) (lf 12684861589)) (node (lf 2056363) (lf 139646432968720) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1135024765921837108) (lf 1728715) (lf 1728715)) (node (lf 16577650871) (lf 1130537660042870852) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 7158066364012550996100) (lf 3522835) (lf 792714907673067532) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 1144021519816441908) (lf 12416589961) (lf 12416589961)) (node (lf 15503777927) (lf 1135001674700914718) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 1135039060915388488) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932939) (lf 3260747) (lf 936845489583292438) (lf 42333143932939)) (node (lf 96218744414351) (lf 1144026463994478659) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 8855247897879028072492) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722662989) (lf 1130538755527983112) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 98966516703378) (lf 3408255) (lf 134154915545204) (lf 98966516703378)) (node (lf 93696104730989123407855654) (lf 1008893184392282128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907527) (lf 1144009971319963694) (lf 65427317907527) (lf 65427317907527)) (node (lf 16175194289) (lf 138000521805862) (lf 16175194289) (lf 16175194289))) (node (node (lf 105014031999119) (lf 107212987432990) (lf 105014031999119) (lf 105014031999119)) (node (lf 1135011022027194524) (lf 16912121872) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 16980353229) (lf 7527172402059630149686) (lf 16980353229) (lf 16980353229)) (node (lf 2007257) (lf 1130534362313244752) (lf 2007257) (lf 2007257)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 8707691942095406694412) (lf 10000375941)) (node (lf 11611234443) (lf 112161125400640) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 9371756724247253647390) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927719) (lf 1144052857508446284) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 3490135) (lf 1071953479344177188) (lf 918828891447050372)) (node (lf 131953275027628) (lf 1008923970718318659) (lf 131953275027628) (lf 131953275027628)) (node (lf 16040845521) (lf 138550008348716) (lf 16040845521) (lf 16040845521)) (node (lf 139104396091565) (lf 1130517865209397262) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171532423) (lf 107214597963792) (lf 1071975470918910008) (lf 118208171532423)) (node (lf 35737953558581) (lf 819750793317302288) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 9371954891426951331886) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 138002669371472) (lf 16577880275) (lf 16577880275))) (node (node (lf 29140078338053) (lf 94568939257900) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325167) (lf 8264916049926136627228) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 1135024766056054838) (lf 2089183) (lf 2089183)) (node (lf 9335178535360133824700) (lf 1130538762775740532) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3522861) (lf 1071953477867782158) (lf 4765048839)) (node (lf 130304007577771) (lf 16912769088) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 8265042151815214858270) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551800420) (lf 1144052858179534934) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 783713206178758790) (lf 3309923) (lf 936845490657034278) (lf 783713206178758790)) (node (lf 64325255864341) (lf 1144037459110920259) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 1135024765384966188) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856897071) (lf 1130534358286712852) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 153935386165256) (lf 131954482479120) (lf 972891882009526342) (lf 153935386165256)) (node (lf 1007679) (lf 1144013269854748688) (lf 1007679) (lf 1007679)) (node (lf 761883) (lf 138550545219636) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 1130534360702631992) (lf 2023543) (lf 2023543))) (node (node (lf 125906229436549) (lf 1144021519279570988) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 7527091322972686172188) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1008918473160097856) (lf 843877) (lf 843877)) (node (lf 2072801) (lf 828759097586679816) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 8560226073697495678984) (lf 1204357)) (node (lf 12416589991) (lf 98966985769012) (lf 12416589991) (lf 12416589991)) (node (lf 47833655336967) (lf 8265105201110486532124) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876069) (lf 8265060189303468556360) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3293509) (lf 972885281584218132) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 112155823800387) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551661581) (lf 783720898799976492) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261412394) (lf 936833943771676680) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1220629) (lf 3309941) (lf 1044942877501489220) (lf 1220629)) (node (lf 9002839869819446395028) (lf 963856087935844368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 7896026214343152943150) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 138000521789476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 103914386137229) (lf 1008892084880957468) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575925) (lf 1080973869248479248) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 9371954894725486215220) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 118760544624710) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 792723703766220812) (lf 2483101701)) (node (lf 828759099600830600) (lf 100061195821110) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453701) (lf 783713200876404766) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 1080976068271833164) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3490125) (lf 972885281718435862) (lf 42334217805837)) (node (lf 131404458746023) (lf 123151745450051) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 7527091331768779194412) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429734148749317144620) (lf 828739301008433164) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1237015) (lf 3539327) (lf 1071986465498316908) (lf 1237015)) (node (lf 101717107859607) (lf 810742494416699408) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672278) (lf 1135017068937674798) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175177937) (lf 1130517866820010022) (lf 16175177937) (lf 16175177937))) (node (node (lf 15033680028) (lf 918841536971112478) (lf 15033680028) (lf 15033680028)) (node (lf 4362592287) (lf 138552827101200) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 9371846809433940754486) (lf 6510338135) (lf 6510338135)) (node (lf 1908921) (lf 127557845606504) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 972891878117212172) (lf 13221666949)) (node (lf 15771984011) (lf 5637693504) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 8855256897381701435422) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1144031961552699476) (lf 16040927463) (lf 16040927463))) (node (node (lf 25839664226315) (lf 3490139) (lf 972885282657959972) (lf 25839664226315)) (node (lf 7717937171) (lf 138552827101251) (lf 7717937171) (lf 7717937171)) (node (lf 16040681615) (lf 1135017068803457068) (lf 16040681615) (lf 16040681615)) (node (lf 130307497500845) (lf 1130493676355878932) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963857191810515078) (lf 109964249595920) (lf 8781713129760258621496) (lf 963857191810515078)) (node (lf 12416639157) (lf 1008901980485435408) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 819754092523339828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 138004548419692) (lf 2007157) (lf 2007157))) (node (node (lf 10773348923200854310916) (lf 963877534184423468) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 6641611578635998052380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 9371954895824997842998) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 792711608869699592) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 972891878251429902) (lf 13355786375)) (node (lf 130304007577765) (lf 139648916504640) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 8265060166213724373022) (lf 5167996939) (lf 5167996939)) (node (lf 1621357445551784008) (lf 1144052859924365424) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 44531361882121) (lf 3309929) (lf 7674728331454972461094) (lf 44531361882121)) (node (lf 93091568025198314593222676) (lf 138554572824688) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192777) (lf 9371954890327439704108) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834670) (lf 1130494776001740822) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 221203) (lf 139648916504592) (lf 1062968272603676742) (lf 221203)) (node (lf 1548467) (lf 100061195714576) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 1135017069340327988) (lf 778267) (lf 778267)) (node (lf 69826975162455) (lf 891820488761327684) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 56628540203047) (lf 900827139535339566) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 918820090991345692) (lf 55531042086981) (lf 55531042086981)) (node (lf 843843) (lf 117653516222528) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 118759068073992) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 1044953869933412360) (lf 1204359)) (node (lf 15637880999) (lf 1008905283517022260) (lf 15637880999) (lf 15637880999)) (node (lf 12027736550504384708614) (lf 9372026939125384740892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1008916274136907848) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3293511) (lf 8707800032884510294036) (lf 13624254603)) (node (lf 97318524510375) (lf 1008918477656555596) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 9371729710346070769708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 118756383612936) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704491029) (lf 3309943) (lf 1062958375522631750) (lf 5704491029)) (node (lf 31339772698647) (lf 774706000279355408) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 9371765740242601426990) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171728) (lf 936838892849070116) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10551960982613777399830) (lf 138549405122588) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 963882476215304208) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 900819985864589366) (lf 6510321741) (lf 6510321741)) (node (lf 16577896665) (lf 1130533262130511942) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 828759097855115276) (lf 4630618117)) (node (lf 1044936280432230536) (lf 1008913531129298998) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535120453641) (lf 1135002774212558878) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 8855401037858544992332) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093899) (lf 3293521) (lf 8707800033984021921814) (lf 112710479093899)) (node (lf 8781442908838841073806) (lf 131954482479188) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 1135007173198659628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 891789696731144204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838659591) (lf 107212852920336) (lf 972885284000137272) (lf 5838659591)) (node (lf 135801968320663) (lf 918828887084204048) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 1135019267960963118) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175145137) (lf 1130534359494672422) (lf 16175145137) (lf 16175145137))) (node (node (lf 1835164) (lf 1008913529518686238) (lf 1835164) (lf 1835164)) (node (lf 8523341879) (lf 1144037459110920208) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 8855355989767643299894) (lf 6376054815) (lf 6376054815)) (node (lf 1040507) (lf 138005085618292) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 1062968268711362572) (lf 1006706695)) (node (lf 59926403964941) (lf 123156241842240) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 918821190502973470) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 138554572144724) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448981879698046982) (lf 3408225) (lf 972891879727824932) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 1080987066810892384) (lf 12282388627) (lf 12282388627)) (node (lf 999913480043151502) (lf 1135019267826745388) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8855504637150434525356) (lf 138000521658388) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026205551422750854) (lf 5637693456) (lf 972891881875308612) (lf 7896026205551422750854)) (node (lf 516157) (lf 819754091852234768) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 1135007173735530548) (lf 123709622509769) (lf 123709622509769)) (node (lf 1675403390463279156) (lf 135251742343195) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 11611185285) (lf 1080958476085461027) (lf 11611185285) (lf 11611185285)) (node (lf 175926223011896) (lf 9371729701549977747484) (lf 175926223011896) (lf 175926223011896)) (node (lf 193520556818512) (lf 918844280247222336) (lf 193520556818512) (lf 193520556818512)) (node (lf 17114718399) (lf 6124994647185017716744) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 1108004265119367182) (lf 11208417415)) (node (lf 130303739076749) (lf 918844288233209928) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1080950779504394270) (lf 13758980235) (lf 13758980235)) (node (lf 16175145189) (lf 1130481580922486792) (lf 16175145189) (lf 16175145189))) (node (node (lf 1225023080250851336) (lf 3244397) (lf 972891879862042662) (lf 1225023080250851336)) (node (lf 134702322573477) (lf 139654889193507) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755400) (lf 6715425586424339398702) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194343) (lf 1130511268676403222) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269907) (lf 774704902311346204) (lf 1062968273274765392) (lf 1269907)) (node (lf 1564851) (lf 1144014369366392848) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 8855355988668131672116) (lf 1827037) (lf 1827037)) (node (lf 13798732086116386390070) (lf 1130517868833275972) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12282355879) (lf 963877534318641198) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115943859833552900) (lf 1144000075715313692) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 139646433132608) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 7674674271766769500168) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 972885280778911752) (lf 548869)) (node (lf 100617059360903) (lf 1080971124630487086) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649893058) (lf 7896125283639350624284) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892547) (lf 1080987063388209216) (lf 1892547) (lf 1892547))) (node (node (lf 1140924421) (lf 3408193) (lf 8560027921910960783380) (lf 1140924421)) (node (lf 8707709974640019669132) (lf 1008916278633300040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 1135039058096816158) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974505) (lf 1130504670667014152) (lf 1974505) (lf 1974505))) (node (node (lf 10134659219) (lf 3441009) (lf 1062950678941237304) (lf 10134659219)) (node (lf 134702591025301) (lf 783712100156669968) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948553) (lf 8855247898978539700270) (lf 16174948553) (lf 16174948553)) (node (lf 16040943791) (lf 1130533258909286422) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164998020038606868) (lf 900805692213452828) (lf 1099005866923688040) (lf 10478164998020038606868)) (node (lf 1466523) (lf 123151745286160) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1144013269855010868) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 1130531062973005892) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597579) (lf 3490065) (lf 8707908112678497615880) (lf 1597579)) (node (lf 12416491657) (lf 138550545244212) (lf 12416491657) (lf 12416491657)) (node (lf 118210990497927) (lf 774706001621647390) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 8855446071655795523656) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559947) (lf 3457353) (lf 972867689532129302) (lf 15944059559947)) (node (lf 105015240155279) (lf 138552156643404) (lf 105015240155279) (lf 105015240155279)) (node (lf 112713566560397) (lf 810742496564248620) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 1130534357481406472) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 99516339626117) (lf 3416479) (lf 127557845778536) (lf 99516339626117)) (node (lf 65425170161703) (lf 918821190502694928) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726246480931749908) (lf 1008901980485582894) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107217) (lf 1130534359360454692) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12819095695) (lf 878297595452440606) (lf 12819095695) (lf 12819095695)) (node (lf 12684992669) (lf 117653516222480) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 1080963973643763766) (lf 15101305037) (lf 15101305037)) (node (lf 16577798361) (lf 1044949469739221019) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 1098975075497836556) (lf 10000343173)) (node (lf 3154468875) (lf 1144021519950659638) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874249) (lf 8264952079822667284510) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 9371954907919625748556) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552966797) (lf 3359063) (lf 936845490522816548) (lf 112711552966797)) (node (lf 132503030849709) (lf 139646433132611) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966988999) (lf 963864884029161516) (lf 14966988999) (lf 14966988999)) (node (lf 132507057823949) (lf 1130494775464869902) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118208171532435) (lf 98966985670672) (lf 8560226100085774745656) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 138550008184848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 9371909855430677545006) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896947) (lf 138001058758712) (lf 7986896947) (lf 7986896947))) (node (node (lf 1400995) (lf 138551552622622) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 6641602571436743295004) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 1144014369366638646) (lf 1827031) (lf 1827031)) (node (lf 2056427) (lf 1130538761970434152) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 828759097989333006) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 131948912074816) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7969930299079227113608) (lf 1144001175226941470) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 9371954913417183887446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480967) (lf 3539297) (lf 9076734923155465437220) (lf 10671480967)) (node (lf 31339638579237) (lf 138553498271811) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 1144008871808499756) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 138003206012948) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1261038683465875464) (lf 123158389325840) (lf 1062968272469459012) (lf 1261038683465875464)) (node (lf 516147) (lf 1008905279020367888) (lf 516147) (lf 516147)) (node (lf 778333) (lf 963869282075672628) (lf 778333) (lf 778333)) (node (lf 16980549813) (lf 138003206307896) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517413499013) (lf 1144008871808172067) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1135006072613273628) (lf 680003) (lf 680003)) (node (lf 15101272273) (lf 1144024264971190336) (lf 15101272273) (lf 15101272273)) (node (lf 2089185) (lf 972867688592605192) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 972886380290555912) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 1144009973803499566) (lf 12416508069) (lf 12416508069)) (node (lf 1026932878448541828) (lf 963856087936303132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 1144046255204073536) (lf 1925283) (lf 1925283))) (node (node (lf 13490004101) (lf 3522881) (lf 7674674278363839266836) (lf 13490004101)) (node (lf 61026049810471) (lf 138551887462467) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 6715398563727063498796) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 891787497707888648) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161207443) (lf 3178869) (lf 891820490170613828) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 900805692213133328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 7379517380278345973806) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 1130494776941264932) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14832345237) (lf 918841536836894748) (lf 14832345237) (lf 14832345237)) (node (lf 2056347) (lf 918844280247222288) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 9371909858729212428340) (lf 2056403) (lf 2056403)) (node (lf 140204310421719) (lf 1130538759554515012) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1089541) (lf 3277077) (lf 7674512144379207122956) (lf 1089541)) (node (lf 15637881009) (lf 100066497396790) (lf 15637881009) (lf 15637881009)) (node (lf 127008023044231) (lf 9371720695450234617886) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 9372026963314640552008) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3293515) (lf 118759068188694) (lf 24740957921293)) (node (lf 131403384971431) (lf 1144026468625399884) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301325) (lf 1135006073687015468) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722662957) (lf 1130485979237498892) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 98966046916740) (lf 3441023) (lf 135254427172982) (lf 98966046916740)) (node (lf 93696104730989123407855638) (lf 138549068546064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 900815588623450158) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507191877809) (lf 1130504672680280102) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191210140077751713934) (lf 900806791725080606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 139646433132560) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 8265042165009354391606) (lf 14832738461) (lf 14832738461)) (node (lf 2007225) (lf 1130537660848177232) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 972885281047347212) (lf 11074117765)) (node (lf 15772000427) (lf 112155286855744) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 819741997895434270) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 1008923970718318676) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828892453707914) (lf 3539287) (lf 1098975077108449316) (lf 918828892453707914)) (node (lf 1466419) (lf 1008923977362178134) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 1144008871808335916) (lf 16040730767) (lf 16040730767)) (node (lf 132507057627309) (lf 138003205963790) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782210711) (lf 10939269136) (lf 1108004267937939512) (lf 118209782210711)) (node (lf 3825655861) (lf 95661806960656) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 1135039059170557998) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 14496956571) (lf 16577880243) (lf 16577880243))) (node (node (lf 55528894341157) (lf 900827139401121836) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 8855211860285916020764) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 9371909859828724056118) (lf 1826975) (lf 1826975)) (node (lf 2089087) (lf 792710509358055432) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 7674674275065304383502) (lf 9597689991)) (node (lf 130303739125925) (lf 16911982656) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 1135017067863932958) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960349040712) (lf 1135039062526001248) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9346855575561) (lf 3342691) (lf 118759068319782) (lf 9346855575561)) (node (lf 64324987297813) (lf 1144037463741677664) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192781) (lf 9371909854331165917228) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 1130537656821645332) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 153935386148872) (lf 16912769040) (lf 8560226107782356140102) (lf 153935386148872)) (node (lf 417835) (lf 100059853537296) (lf 417835) (lf 417835)) (node (lf 778323) (lf 1144013269854847028) (lf 778323) (lf 778323)) (node (lf 69826975260759) (lf 1130537659237564472) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412526040113556504708) (lf 819750800632234030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 819740899725983772) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 1080976068271767616) (lf 942181) (lf 942181)) (node (lf 16980517089) (lf 882802293115224072) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 8707800026287440527368) (lf 1335429)) (node (lf 11879637129) (lf 900827139937992756) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504451858498) (lf 1135024764311224348) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315726437) (lf 8855355999663247949896) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 3342661) (lf 972886381095862292) (lf 5033271307)) (node (lf 11142328842320922066958) (lf 112163272949836) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114947140) (lf 7895990184446622285868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 1130517864806744072) (lf 16040960235) (lf 16040960235))) (node (node (lf 3556941843) (lf 3162487) (lf 936857585956028486) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 1008892084880637968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 8264961095818015064110) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 1130504672546062372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8117414155484147122316) (lf 1008913529384468508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 138551887462416) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 1135039059573211188) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 138003206422598) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630585349) (lf 3473689) (lf 7674584201973245181964) (lf 4630585349)) (node (lf 1044936280432230564) (lf 107214598209590) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259987013) (lf 7379481342685233922078) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 138552155996236) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 3539277) (lf 972886381230080022) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 123158389325908) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 7896026213243641315372) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 828739305504964620) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5838659603) (lf 13086916643) (lf 1099008063262589036) (lf 5838659603)) (node (lf 100617327796375) (lf 819749693805658128) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248573974) (lf 918829987132964910) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16175177905) (lf 138003206160422) (lf 16175177905) (lf 16175177905))) (node (node (lf 15033680028) (lf 86867056287774) (lf 15033680028) (lf 15033680028)) (node (lf 8523358271) (lf 1144031961552699408) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 918834385179476022) (lf 8523620447) (lf 8523620447)) (node (lf 1777849) (lf 138004280311912) (lf 1777849) (lf 1777849)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 8707800028486463782924) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 117653516083264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 1135007172259135518) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 1080987063388209236) (lf 16577798375) (lf 16577798375))) (node (node (lf 25839664226311) (lf 3539291) (lf 7674737337554715590692) (lf 25839664226311)) (node (lf 12282405043) (lf 138552827994198) (lf 12282405043) (lf 12282405043)) (node (lf 14966907023) (lf 9371846803936382615596) (lf 14966907023) (lf 14966907023)) (node (lf 139104127393965) (lf 1130494775867523092) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386419851410) (lf 112161125400592) (lf 7674737355146901635140) (lf 963870386419851410)) (node (lf 12416639157) (lf 1080959575597105168) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 7379517383576880857140) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 64329148440629) (lf 130853695766555) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10773348927598900822020) (lf 1008900885470511148) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 783712101364776988) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1135039059707428918) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 972855593964519432) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 9076734911060837531662) (lf 10134610055)) (node (lf 103915728511117) (lf 139646432993344) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328511995280900106) (lf 8855355976573503766558) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175145191) (lf 137997836312584) (lf 16175145191) (lf 16175145191))) (node (node (lf 1224988445433233416) (lf 3342697) (lf 972885282792177702) (lf 1224988445433233416)) (node (lf 101716973740197) (lf 1144046257687216240) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 1135039059036340268) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584176538450182190) (lf 138000521674774) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 221195) (lf 139646432993296) (lf 1098997069622706246) (lf 221195)) (node (lf 1548459) (lf 1008906378532012048) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 9371846808334429126708) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 1130512371275055172) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10847144912193109418018) (lf 918829992434565166) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 46734412128261) (lf 963856087936139292) (lf 46734412128261) (lf 46734412128261)) (node (lf 942147) (lf 123151745450048) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 1044931879700856840) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 1062968268442927112) (lf 1335431)) (node (lf 15637733513) (lf 1008905279020490804) (lf 15637733513) (lf 15637733513)) (node (lf 14430052551) (lf 1144052854287220764) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 1080973869248577608) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3342663) (lf 1044953870738718740) (lf 11476787339)) (node (lf 97318524510351) (lf 1008918473160097859) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 6715425585324827770924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 138003205914632) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704687637) (lf 3342711) (lf 118761215885392) (lf 5704687637)) (node (lf 65424767508519) (lf 810734797835190288) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879364) (lf 900815587818078254) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1657386792662138960) (lf 1130517866685792292) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10551960982613777399822) (lf 138548934631452) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 1008918473160097808) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 918834384642506806) (lf 6510321693) (lf 6510321693)) (node (lf 16577896633) (lf 1130534361642156102) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 936845488912203788) (lf 2483200005)) (node (lf 1044936280432214152) (lf 1080963977066709046) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729259986953) (lf 9371729702649489375262) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1135024767532449868) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3375445) (lf 1044953870872936470) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 16912769108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 9371765739143089799212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 1130512367516958732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838921751) (lf 107212987154448) (lf 8560172056890246201400) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 94563637493776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 1080959575597416494) (lf 122610110881943) (lf 122610110881943)) (node (lf 16174948529) (lf 1130537658029604902) (lf 16174948529) (lf 16174948529))) (node (node (lf 303139) (lf 1080950779504255006) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 138554572144656) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1135019268497834038) (lf 8523603999) (lf 8523603999)) (node (lf 1007723) (lf 138005219836022) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 1108004264985149452) (lf 1543577607)) (node (lf 59926403915789) (lf 123151745310784) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 963857187447767070) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 1144046255204073556) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 3440993) (lf 8560226089090658467876) (lf 96217938911371)) (node (lf 16308953267) (lf 1080987063388209219) (lf 16308953267) (lf 16308953267)) (node (lf 1071971074081079438) (lf 9371864818334892130348) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9298240007368015970476) (lf 1130504671472320532) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1543675913) (lf 13086916624) (lf 8560226106682844512324) (lf 1543675913)) (node (lf 499763) (lf 98960341893136) (lf 499763) (lf 499763)) (node (lf 15101272279) (lf 9371765743541136310324) (lf 15101272279) (lf 15101272279)) (node (lf 13724904574675183108148) (lf 138005219508342) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15369347237) (lf 1080971124496269356) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 6715425576528734748700) (lf 1597507) (lf 1597507)) (node (lf 193520556802128) (lf 109956800512064) (lf 193520556802128) (lf 193520556802128)) (node (lf 9408965512754617893054) (lf 7305586267904576503816) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 7674521155976508391444) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 109956800512067) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1925323) (lf 138549068988446) (lf 1925323) (lf 1925323)) (node (lf 15638241481) (lf 1130485978969063432) (lf 15638241481) (lf 15638241481))) (node (node (lf 1225023080250834952) (lf 3162479) (lf 891813893100847160) (lf 1225023080250834952)) (node (lf 134702322573461) (lf 139654889496702) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432137) (lf 810743594733699118) (lf 14027432137) (lf 14027432137)) (node (lf 132507192058031) (lf 1130512368188047382) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269899) (lf 878296495806578716) (lf 1071975472529522768) (lf 1269899)) (node (lf 1564843) (lf 109955995140112) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1135019268363616308) (lf 1810643) (lf 1810643)) (node (lf 13798700558169410289718) (lf 118760409694235) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11745419399) (lf 1008901984982138926) (lf 11745419399) (lf 11745419399)) (node (lf 125907840344261) (lf 8265042150715703230492) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1008923970718318656) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 972878683709046792) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 8560172030501967134728) (lf 90119)) (node (lf 127005875364007) (lf 138550143377454) (lf 127005875364007) (lf 127005875364007)) (node (lf 918844288368394372) (lf 8855355975473992138780) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892515) (lf 138553498271808) (lf 1892515) (lf 1892515))) (node (node (lf 4899086345) (lf 3440961) (lf 118759068172308) (lf 4899086345)) (node (lf 8707709976289488437388) (lf 1008916274136809539) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 9372026940224896368670) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145161) (lf 882780298318929928) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013707411) (lf 3457393) (lf 1071957878195994680) (lf 12013707411)) (node (lf 103915996881045) (lf 810733698323546128) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 1135006073821233198) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 1130534358420930582) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164998020038606860) (lf 900827138327379996) (lf 1108013066178445416) (lf 10478164998020038606860)) (node (lf 2056371) (lf 131948912050192) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 8265105214304626065460) (lf 2056415) (lf 2056415)) (node (lf 16577781975) (lf 1130533261996294212) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3522833) (lf 792711609138135052) (lf 1335443)) (node (lf 15637880997) (lf 1144013269854748707) (lf 15637880997) (lf 15637880997)) (node (lf 15503909063) (lf 7379472335485979164702) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 1135030264822235208) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740152582155) (lf 3539273) (lf 7305658333195195957270) (lf 24740152582155)) (node (lf 131404458762415) (lf 138552156905548) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871693) (lf 7896017206044386557996) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722712109) (lf 1130537656016338952) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 810733704834072708) (lf 3359103) (lf 129756869034092) (lf 810733704834072708)) (node (lf 65424633159703) (lf 86867055984656) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509764628) (lf 1080959575597252654) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16175194345) (lf 1130537657895387172) (lf 16175194345) (lf 16175194345))) (node (node (lf 14966579343) (lf 819744752982736926) (lf 14966579343) (lf 14966579343)) (node (lf 16980091053) (lf 123151745450000) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 138550679437366) (lf 16980386013) (lf 16980386013)) (node (lf 16577667257) (lf 1130531063778312272) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 7674674273965792755724) (lf 11074084997)) (node (lf 7181033515) (lf 109955995164736) (lf 7181033515) (lf 7181033515)) (node (lf 12101424440460528091144) (lf 8855247890182446678046) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986864231) (lf 1135039061183823948) (lf 7986864231) (lf 7986864231))) (node (node (lf 774704907278172292) (lf 3408215) (lf 118759068303396) (lf 774704907278172292)) (node (lf 16174686383) (lf 139651063988308) (lf 16174686383) (lf 16174686383)) (node (lf 16040730823) (lf 1008900880973955116) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823917) (lf 138000521609230) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145171) (lf 107214463729680) (lf 8707800052675719594040) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 1144008871808172048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 8855446057362144362542) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 138001864065092) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 1144021518340046878) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 6715389547731715719196) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 8265105215404137693238) (lf 17114587351) (lf 17114587351)) (node (lf 16980549869) (lf 1130537662727225452) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 936845489046421518) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 131954482479168) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560226109437932765320) (lf 7527172388865490616350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 1135039061854912598) (lf 1908841) (lf 1908841))) (node (node (lf 11745222791) (lf 3162467) (lf 1108004266595762212) (lf 11745222791)) (node (lf 31339638464533) (lf 138553499082848) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 8265105209906579554348) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929839) (lf 1130531059751780372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 153933104447496) (lf 131952334995472) (lf 1098997069488488516) (lf 153933104447496)) (node (lf 516139) (lf 1080962874132037648) (lf 516139) (lf 516139)) (node (lf 761939) (lf 1008905279020466228) (lf 761939) (lf 761939)) (node (lf 16443547829) (lf 1130531062167699512) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229502117) (lf 1144008874291871788) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 9371756723147742019612) (lf 1614019) (lf 1614019)) (node (lf 1843417) (lf 112155823800384) (lf 1843417) (lf 1843417)) (node (lf 17114734817) (lf 7305658325498614562824) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 8560181037701221892104) (lf 1106053)) (node (lf 11208532105) (lf 1144021519413788718) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 138548934770716) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 139654889193536) (lf 1990819) (lf 1990819))) (node (node (lf 109960357789828) (lf 3547567) (lf 972878684514353172) (lf 109960357789828)) (node (lf 61026049777679) (lf 138551888470088) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625501773) (lf 783720897457799212) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449960523) (lf 891797947497889800) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161436819) (lf 3195253) (lf 936856486444400708) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 918820090991050768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 7527091332868290822190) (lf 5839151123) (lf 5839151123)) (node (lf 1974385) (lf 96768029392923) (lf 1974385) (lf 1974385))) (node (node (lf 12684861581) (lf 85767544659996) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150015983770) (lf 109956800512016) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 8855446060660679245876) (lf 1728667) (lf 1728667)) (node (lf 140204310421687) (lf 1130517868967493702) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 872488965) (lf 3326231) (lf 6789077436038792790028) (lf 872488965)) (node (lf 15637815433) (lf 900827140072210486) (lf 15637815433) (lf 15637815433)) (node (lf 8486466154191170060422) (lf 6641611579735509680158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 1144052857240010824) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143965709) (lf 3391821) (lf 7674674279463350894614) (lf 42333143965709)) (node (lf 131403384971407) (lf 117653516222531) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 9371756731943835041836) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 96766418706444) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733704834072708) (lf 3473791) (lf 1062977067220303976) (lf 810733704834072708)) (node (lf 93696104703966975552176150) (lf 1144001175226662928) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248672326) (lf 8265042160611307880494) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16175177961) (lf 1130511269750145062) (lf 16175177961) (lf 16175177961))) (node (node (lf 15100797085) (lf 900827138461597726) (lf 15100797085) (lf 15100797085)) (node (lf 4362592311) (lf 1008923970718318608) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 8855337975369133785142) (lf 16980353181) (lf 16980353181)) (node (lf 16443449529) (lf 1107999867945271376) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 972886380558991372) (lf 13221601413)) (node (lf 11745452171) (lf 112163272884288) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 7379517371482252951582) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 1080981565829988436) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828892453707908) (lf 3359067) (lf 7674674287159932289060) (lf 918828892453707908)) (node (lf 3691421747) (lf 1080981571400237142) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 900814489111822380) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590605) (lf 1130531059349127182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782145159) (lf 4496818192) (lf 8707908139066776682552) (lf 118209782145159)) (node (lf 4362543159) (lf 95663149137936) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 9372026949020989390894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 16846094512) (lf 16309182643) (lf 16309182643))) (node (node (lf 10773132750418740527108) (lf 918828892922937388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1144019320927797406) (lf 1135001674566696988) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114587295) (lf 8855446061760190873654) (lf 17114587295) (lf 17114587295)) (node (lf 69826975227967) (lf 7674476113383164837896) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 972878684111699982) (lf 10134560903)) (node (lf 130303739125901) (lf 16913031232) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 918821191039942686) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 9372026976508780085344) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361898509) (lf 3178857) (lf 7674674288259443916838) (lf 44531361898509)) (node (lf 93091568025198314593337380) (lf 138554572562544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395921) (lf 8855446056262632734764) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324271) (lf 1130538756333289492) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 237595) (lf 16911982608) (lf 8707800060372300988486) (lf 237595)) (node (lf 94905178124558540946620442) (lf 900819985864507408) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 7527172400960118521908) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 1130538758749208632) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1368103) (lf 95668450885678) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8855256896282189807644) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 138552155930688) (lf 876647) (lf 876647)) (node (lf 1974497) (lf 891809492369981448) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 9002947931467330224136) (lf 1597573)) (node (lf 15637815463) (lf 98966985932852) (lf 15637815463) (lf 15637815463)) (node (lf 12027736542807803314182) (lf 9371909845535072895004) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 1135019269705793608) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3162439) (lf 972891878654083092) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 963882476215304259) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344237589254090412032012) (lf 8264925065921484406828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 118756382826504) (lf 15906726091) (lf 15906726091))) (node (node (lf 5704425491) (lf 3211639) (lf 118760544796742) (lf 5704425491)) (node (lf 9002857885867424645268) (lf 138548934311952) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771729391762) (lf 8855256906177794457646) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129722695761) (lf 891802896575283236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 1080949679992627228) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 1144024264971190288) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 9372026952319524274228) (lf 1810525) (lf 1810525)) (node (lf 9372058511608756486326) (lf 1044943975603830854) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 8560027917512914272268) (lf 1409392645)) (node (lf 1044931881714614408) (lf 1008906383028650038) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 40136939708425) (lf 7527055295275178770462) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1144026463994544204) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136196747268) (lf 3178833) (lf 972891878788300822) (lf 81000834017453136196747268)) (node (lf 7010555477762724118670) (lf 131952334995540) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 8264961094718503436332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 1130504670935449612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691241495) (lf 117660831105059) (lf 7305793459875714990136) (lf 3691241495)) (node (lf 135801968418967) (lf 94562295316496) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 7896125293534955274286) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057660081) (lf 1130531060959739942) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15033680028) (lf 1008895937332641822) (lf 15033680028) (lf 15033680028)) (node (lf 4228309039) (lf 1080987063388209168) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 7896125297933001785398) (lf 6510338079) (lf 6510338079)) (node (lf 1108019664322756792) (lf 138004548747372) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 9076734909961325903884) (lf 7231862348606289805445)) (node (lf 1417261) (lf 117660831105088) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9371765731446508404766) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 138553498271828) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 3318163) (lf 972886382169604132) (lf 25840603766799)) (node (lf 12148170899) (lf 1144031966183538774) (lf 12148170899) (lf 12148170899)) (node (lf 16040648847) (lf 7896125292435443646508) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368016167116) (lf 96766955577364) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870385950048390) (lf 112163272884240) (lf 972886384317087812) (lf 963870385950048390)) (node (lf 1515703) (lf 138550142418960) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061472918) (lf 8264961099116549947444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 64328208916533) (lf 138004682637422) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 88255274414894044026257412) (lf 1008900880973979692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 783712102706954268) (lf 175926223028284) (lf 175926223028284)) (node (lf 193520556818524) (lf 9372026953419035902006) (lf 193520556818524) (lf 193520556818524)) (node (lf 115457101795695841518534718) (lf 7674512142180183867400) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 1062968268845580302) (lf 11208351879)) (node (lf 130304007577741) (lf 139651063988288) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679563) (lf 1135019266887221278) (lf 1679563) (lf 1679563)) (node (lf 15638257865) (lf 138004682096667) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389073414974177288) (lf 3359083) (lf 7674737338654227218470) (lf 10035389073414974177288)) (node (lf 101716973740181) (lf 1144046255204073539) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843385361) (lf 9372026947921477763116) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194347) (lf 1130504671606538262) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286299) (lf 139651063988240) (lf 1108004268877463622) (lf 1286299)) (node (lf 1548443) (lf 1080963973643681808) (lf 1548443) (lf 1548443)) (node (lf 614427) (lf 918833285667848244) (lf 614427) (lf 614427)) (node (lf 65427854778423) (lf 936856480001851419) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10847144907794593103878) (lf 918841538044854318) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 1080949679992602652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 131948912214080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 7231952413996934955016) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 1071975467697684488) (lf 1597575)) (node (lf 12416589989) (lf 1008913530995081268) (lf 12416589989) (lf 12416589989)) (node (lf 15503794375) (lf 6420241643651337650206) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 138551887560776) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3375433) (lf 1062968269248233492) (lf 13624270987)) (node (lf 131403519221931) (lf 1008918479804039244) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323595) (lf 810742495222071340) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 1044920334828765192) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 3449251) (lf 1044949474571255888) (lf 46732801187861)) (node (lf 65424767508503) (lf 819741997224149008) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200348022960848916) (lf 918829986595995694) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1657386792527921232) (lf 138003206144036) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10671546511) (lf 138551552606236) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 1080976068271767568) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 100061195796534) (lf 6241820749) (lf 6241820749)) (node (lf 2023657) (lf 1130538759688732742) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 118759068106764) (lf 4630683653)) (node (lf 1400875) (lf 138550680248374) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 6715425577628246376478) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 9371909871923351961676) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 3391829) (lf 8707908120375079010326) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 16912121923) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 900814488306450476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 118756651261964) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447049751) (lf 107213926793232) (lf 972886383511781432) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 963864884028997648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 138550142730286) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 1130538757541249062) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 319523) (lf 1080971123556745246) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 1144046255204073488) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 9371864823832450269238) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 1130533264412213352) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 7674521152677973508110) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 123158389325888) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 1008893184392560670) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 139654889193556) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480971) (lf 3473761) (lf 8707800041680603316260) (lf 10671480971)) (node (lf 16308920467) (lf 1080987068958376032) (lf 16308920467) (lf 16308920467)) (node (lf 1071978771065159822) (lf 963864884029325356) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298226494919463764140) (lf 882786895388696596) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825393685) (lf 117660831105040) (lf 8707800059272789360708) (lf 3825393685)) (node (lf 499755) (lf 918833285130780688) (lf 499755) (lf 499755)) (node (lf 14564384969) (lf 900818886352961588) (lf 14564384969) (lf 14564384969)) (node (lf 16980549875) (lf 1130511270958104632) (lf 16980549875) (lf 16980549875))) (node (node (lf 12148056197) (lf 138550009159724) (lf 12148056197) (lf 12148056197)) (node (lf 565315) (lf 7379508363183486566428) (lf 565315) (lf 565315)) (node (lf 15101321425) (lf 1008916274136809536) (lf 15101321425) (lf 15101321425)) (node (lf 2089213) (lf 7674521149379438624776) (lf 2089213) (lf 2089213)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 972859992816402452) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 109964249694280) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 1135024764445442078) (lf 1663115) (lf 1663115)) (node (lf 1908965) (lf 1130493675550572552) (lf 1908965) (lf 1908965))) (node (node (lf 1204243) (lf 3285391) (lf 936849889374634040) (lf 1204243)) (node (lf 103916265447573) (lf 139654889193539) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206733) (lf 7527082325669036064814) (lf 15101206733) (lf 15101206733)) (node (lf 17114734831) (lf 1130517865746268182) (lf 17114734831) (lf 17114734831))) (node (node (lf 1286173) (lf 878297595318222876) (lf 1098997070293794896) (lf 1286173)) (node (lf 1564827) (lf 112155286831120) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 9371864822732938641460) (lf 1810635) (lf 1810635)) (node (lf 16577880279) (lf 118760410406980) (lf 16577880279) (lf 16577880279))) (node (node (lf 15503581351) (lf 1008901980485607470) (lf 15503581351) (lf 15503581351)) (node (lf 112713432342661) (lf 1135017067729715228) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 1080981565829988416) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8560117987306438590472) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 8707745983091911983112) (lf 548871)) (node (lf 8486322024707295297670) (lf 138550142591022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1135019266753003548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1144037459110920256) (lf 1990891) (lf 1990891))) (node (node (lf 9740205138888510980100) (lf 3473729) (lf 1062946279015677972) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1080973869248479299) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 1144052854421438494) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908937) (lf 882790748243132424) (lf 1908937) (lf 1908937))) (node (node (lf 14161191059) (lf 3482023) (lf 1098979475960266808) (lf 14161191059)) (node (lf 134702859460773) (lf 819740897712504848) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080987069898653896) (lf 9371756733043346669614) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040911023) (lf 1130537656955863062) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312397) (lf 918823944650850332) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 16911958032) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 8855401024664405458996) (lf 1826971) (lf 1826971)) (node (lf 16577781943) (lf 1130534361507938372) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3391763) (lf 6789041407241773760524) (lf 1597587)) (node (lf 15637717129) (lf 1144013272338382900) (lf 15637717129) (lf 15637717129)) (node (lf 14430036103) (lf 8855211861385427648542) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 9371954905720602493000) (lf 16443580645) (lf 16443580645))) (node (node (lf 42332338626571) (lf 3162443) (lf 828759098526203926) (lf 42332338626571)) (node (lf 131403519221903) (lf 1144026466477916236) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 8264952087519248678956) (lf 130306155323589) (lf 130306155323589)) (node (lf 59930564993069) (lf 1107970729612066824) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 85771907383428) (lf 3383707) (lf 130856380661870) (lf 85771907383428)) (node (lf 93694038668630720082395158) (lf 963857187447488528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 138550142566446) (lf 1761367) (lf 1761367)) (node (lf 16175194321) (lf 1130538757407031332) (lf 16175194321) (lf 16175194321))) (node (node (lf 14966841503) (lf 89620801388574) (lf 14966841503) (lf 14966841503)) (node (lf 16980091037) (lf 131948912214032) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 1144014369366474806) (lf 15101304989) (lf 15101304989)) (node (lf 2007273) (lf 1130533262801600592) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 972878683977482252) (lf 13221568645)) (node (lf 11745468587) (lf 109964249595968) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 1135006072747491358) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 9372026965513663807564) (lf 7449927751) (lf 7449927751))) (node (node (lf 918820095354028164) (lf 3424599) (lf 1062946280089419812) (lf 918820095354028164)) (node (lf 16174686381) (lf 1008923975214694486) (lf 16174686381) (lf 16174686381)) (node (lf 14027382927) (lf 1080958476085624876) (lf 14027382927) (lf 14027382927)) (node (lf 139104396091597) (lf 1130504671069667342) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985488007) (lf 100066497314832) (lf 8781587028970692018232) (lf 100615985488007)) (node (lf 1515577) (lf 810743593928343568) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 1135030263077404718) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 138001998282822) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 819749701120606252) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 774704902110019612) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 8855401025763917086774) (lf 14967038111) (lf 14967038111)) (node (lf 139104664527037) (lf 1130537662861443182) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3506477) (lf 118759068123150) (lf 4764917767)) (node (lf 97318390292645) (lf 16911958051) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 900806792530427934) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 9372026971011221946454) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745353871) (lf 3195235) (lf 828759099599945766) (lf 11745353871)) (node (lf 64325255864357) (lf 1144037461594194016) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 8855401020266358947884) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574823) (lf 1130533258775068692) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 153935386165268) (lf 131948912074768) (lf 1108004268743245892) (lf 153935386165268)) (node (lf 516123) (lf 138550545121296) (lf 516123) (lf 516123)) (node (lf 761931) (lf 1080962874132135988) (lf 761931) (lf 761931)) (node (lf 1135041812513980596) (lf 1130533261190987832) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 125905692565637) (lf 1144008871808360492) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 7379517370382741323804) (lf 1630403) (lf 1630403)) (node (lf 1843409) (lf 963882476215304256) (lf 1843409) (lf 1843409)) (node (lf 2072817) (lf 972868788104249352) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 972891877848776712) (lf 1138821)) (node (lf 15637733541) (lf 878301994975412276) (lf 15637733541) (lf 15637733541)) (node (lf 56630687899719) (lf 1144000075715477532) (lf 56630687899719) (lf 56630687899719)) (node (lf 8929278100447367282850) (lf 918844280784126024) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3195205) (lf 7674728321559367811092) (lf 1138699)) (node (lf 11142112669538808283150) (lf 1144024269602144328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162573) (lf 7379481350381815316524) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 1130512367248523272) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 118760410579012) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 85767544340496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 819750795330633774) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 96768030105636) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14832345229) (lf 107212853379100) (lf 14832345229) (lf 14832345229)) (node (lf 1548349) (lf 1008916274136809488) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 1135030263480057908) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 118760543928347) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 972859992279531532) (lf 1409359877)) (node (lf 15637880969) (lf 918834390481076278) (lf 15637880969) (lf 15637880969)) (node (lf 1646665) (lf 6715398556030482104350) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 963882476215369804) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 3457357) (lf 972878684648570902) (lf 42334217707533)) (node (lf 105015105872015) (lf 117660831105108) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 819749694476828716) (lf 130306960629957) (lf 130306960629957)) (node (lf 59930162339885) (lf 138000521592844) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 98966516703364) (lf 3506559) (lf 1071984266475061352) (lf 98966516703364)) (node (lf 93696104730989123407757334) (lf 783720896249823248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12617996332616565440534) (lf 8855337970971087274030) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507057856721) (lf 1130512369261789222) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1294492) (lf 918821190502998046) (lf 1294492) (lf 1294492)) (node (lf 4362592303) (lf 1080981565829988368) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 1135017069474545718) (lf 1826911) (lf 1826911)) (node (lf 1908953) (lf 1130538760359821392) (lf 1908953) (lf 1908953)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 8560181039900245147660) (lf 11074183301)) (node (lf 15772016811) (lf 10939433024) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 7527091324072197799966) (lf 119311039013063) (lf 119311039013063)) (node (lf 6912794663) (lf 138552827101268) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3391835) (lf 7674728330355460833316) (lf 1171471)) (node (lf 3557187603) (lf 138552827732054) (lf 3557187603) (lf 3557187603)) (node (lf 13624729743) (lf 8265042159511796252716) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590573) (lf 1130485979774369812) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 819742003734659206) (lf 13086752784) (lf 8781695115361749106744) (lf 819742003734659206)) (node (lf 4362543157) (lf 963865983540641808) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 1144052855495180334) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 138004279984232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348927599370608674) (lf 94563637682220) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047702584) (lf 9371720694350722990108) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1135030263614275638) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 972854494452875272) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 972886380693209102) (lf 11208302727)) (node (lf 97318390243469) (lf 139646432968739) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181279307) (lf 7896125284738862252062) (lf 7181279307) (lf 7181279307)) (node (lf 1621357445551800392) (lf 1144052858850623584) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 44531361898505) (lf 3211625) (lf 972878685722312742) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 138554572144707) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418129) (lf 1135030262943186988) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438291503) (lf 1130493676490096662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253979) (lf 16913031184) (lf 1044953874094161990) (lf 253979)) (node (lf 1564861) (lf 918834384642424848) (lf 1564861) (lf 1564861)) (node (lf 1007711) (lf 8265042163909842763828) (lf 1007711) (lf 1007711)) (node (lf 65428660084791) (lf 891820483057057819) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 30239724199943) (lf 107214061174830) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 1135007172124917788) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1144026463994478656) (lf 942183) (lf 942183)) (node (lf 139654890127584) (lf 936845488643768328) (lf 139654890127584) (lf 139654890127584))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 9076734907762302648328) (lf 1138823)) (node (lf 12416508041) (lf 98961684193332) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821732469624815622) (lf 1135039057962598428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 9371864833728054919240) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3211591) (lf 8560226080294565445652) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 963882483530252364) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827885064449117683724) (lf 1135002775152082988) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 118757658787848) (lf 15906726059) (lf 15906726059))) (node (node (lf 3557007381) (lf 3252619) (lf 1044943977013116998) (lf 3557007381)) (node (lf 1499191) (lf 1144000075715018768) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 1135007173332877358) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577312605488510992464) (lf 1130512369127571492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551816850382935736334) (lf 1080971123422527516) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 112155823800336) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1144052855897833524) (lf 6510321749) (lf 6510321749)) (node (lf 2023669) (lf 1130531063107223622) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 6789149493632830849036) (lf 2483134469)) (node (lf 1044936279761125512) (lf 1008906378532118582) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874311) (lf 8264925058224903012382) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 8265105227498765598796) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 3211601) (lf 8560226081394077073430) (lf 95118293049483)) (node (lf 8781505959783715651750) (lf 131948912214083) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 8855256905078282829868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 882782497342185484) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5838725143) (lf 85766403489808) (lf 7674728341350577111096) (lf 5838725143)) (node (lf 105015642742935) (lf 900814488306286608) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 8265060175009817395246) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175145169) (lf 1130533259983028262) (lf 16175145169) (lf 16175145169))) (node (node (lf 1835166) (lf 1008893184392585246) (lf 1835166) (lf 1835166)) (node (lf 4228309023) (lf 138553498271760) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 8265060179407863906358) (lf 8523604055) (lf 8523604055)) (node (lf 2056315) (lf 138004682965102) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 3162407) (lf 1044953870201847820) (lf 1105927)) (node (lf 59926403964965) (lf 123151745286179) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013061) (lf 900806791725056030) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 1144037459110920276) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961376916589078724614) (lf 3375457) (lf 8560181053094384680996) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 1080987063388209187) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065159878) (lf 8855355984270085161004) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007368016167084) (lf 96766956363796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870386419851398) (lf 10939432976) (lf 8560181070686570725444) (lf 963870386419851398)) (node (lf 1515701) (lf 1144009971319816208) (lf 1515701) (lf 1515701)) (node (lf 9076798001593970114710) (lf 8855256909476329340980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1675403390463279188) (lf 138005085290612) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12148121765) (lf 1008913530458210348) (lf 12148121765) (lf 12148121765)) (node (lf 175926223028280) (lf 1135002774078341148) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 1144052856032051254) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114783983) (lf 972858892499451912) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 1098997065864609806) (lf 13355835527)) (node (lf 130304812884133) (lf 918844280247222339) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 9371864810638310735902) (lf 15772262603) (lf 15772262603)) (node (lf 1908967) (lf 1130480481410842632) (lf 1908967) (lf 1908967))) (node (node (lf 1225023080250851340) (lf 3178861) (lf 972886382303821862) (lf 1225023080250851340)) (node (lf 99517816152213) (lf 1144046259834699888) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192721) (lf 1144052855360962604) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090799) (lf 882787994900324374) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302683) (lf 774708756574732316) (lf 1044953874765250640) (lf 1302683)) (node (lf 2056381) (lf 138550679355408) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 7896125296833490157620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086116386390102) (lf 936856485035114564) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10847144912192639614982) (lf 95668451049518) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 138548934606876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 16912121920) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 7305739390291907379208) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 3440913) (lf 1098997065461956616) (lf 1204363)) (node (lf 11879620745) (lf 1080971125033140276) (lf 11879620745) (lf 11879620745)) (node (lf 13490512007) (lf 6641602572536254922782) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 1144024264971288648) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3408201) (lf 8707908119275567382548) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1080976071694614604) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 7379508371979579588652) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 1130531058946473992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 1062963873080770640) (lf 83418980840616371454885892)) (node (lf 30239992635415) (lf 86865713807376) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879316) (lf 95663149285422) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107241) (lf 1044925280483049499) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819095703) (lf 1144021518205829148) (lf 12819095703) (lf 12819095703)) (node (lf 12685058205) (lf 138552155930640) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 963870381587300406) (lf 6241820701) (lf 6241820701)) (node (lf 2023641) (lf 118761215713360) (lf 2023641) (lf 2023641)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 1062946278478807052) (lf 4630814725)) (node (lf 3154485291) (lf 138550679461942) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 7379508364282998194206) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 8855446073854818779212) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093893) (lf 3424597) (lf 7674593222366639472676) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 16913031252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 918828887084367916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 1130531059214909452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517546408279781031942) (lf 95668450738192) (lf 8560181064089500958776) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 1008900880973791248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 8265105211006091182126) (lf 119311441649815) (lf 119311441649815)) (node (lf 1990771) (lf 101166881374235) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 138549405138974) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 139654889193488) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 1080963973643927606) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 1130534363923857512) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 972859992413749262) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 131948912050211) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119311039013001) (lf 1080950779504230430) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 8855446079352376918102) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3490145) (lf 8781587017975575740452) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 138553498271779) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978771065127054) (lf 1080958476085788716) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9298240007367613317292) (lf 1130511268542185492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825393673) (lf 123156241842192) (lf 9002947964452679057476) (lf 3825393673)) (node (lf 499739) (lf 98961684070416) (lf 499739) (lf 499739)) (node (lf 15101272265) (lf 918833285130879028) (lf 15101272265) (lf 15101272265)) (node (lf 16443662517) (lf 1130512370469748792) (lf 16443662517) (lf 16443662517))) (node (node (lf 15369412773) (lf 138550008373292) (lf 15369412773) (lf 15369412773)) (node (lf 581699) (lf 7527082315773431414812) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 1080973869248479296) (lf 15101305041) (lf 15101305041)) (node (lf 17114833137) (lf 972859992011096072) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1122313) (lf 3350935) (lf 792723704303091732) (lf 1122313)) (node (lf 8707655931444491223180) (lf 963880277192015939) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 8855446048566051340318) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 1130494775062216712) (lf 15638241481) (lf 15638241481))) (node (node (lf 1543675923) (lf 3375473) (lf 118759605272632) (lf 1543675923)) (node (lf 101716973625493) (lf 139654889758846) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948557) (lf 810743596075876398) (lf 16174948557) (lf 16174948557)) (node (lf 16175194287) (lf 138003206029334) (lf 16175194287) (lf 16175194287))) (node (node (lf 10478020865789331144716) (lf 810733699330375708) (lf 1108004269548552272) (lf 10478020865789331144716)) (node (lf 2056383) (lf 5637668880) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1080962874132299828) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 138003206406212) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282290311) (lf 1008913530592428078) (lf 12282290311) (lf 12282290311)) (node (lf 125907571875973) (lf 9371846795140289593372) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 138552827101248) (lf 1925351) (lf 1925351)) (node (lf 3449251) (lf 7305793433487435923464) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p38045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164a976c5c30b254b5696a885ea5d7191c3ec52e9830e012406352bda57a217a91ec1612102067494750dba5d2436a473c87f1235224649088e70be91f1e36a86d90f8e48f23fdc7fb1121244e48f8912a5d31ebc86c52e7837a0174937c64d24dd4b9634986d8a5c7149c18b8154a5c3093c1c6480b9016223a96fc1bd0c9a0c940fb52dd837a193c0fb52db924623642e952d9833a418296bc899259607d296ac87f113649aa969c1870092033287ad0f5217e428486990cd06320c5442f887f12361e7c871852b0e821dea95bd2b710bd4b460c381b8a59f034400552cd82be4282965c8d510b94b26303870aa58f09d425980c8a58b184c336453b8a7614dc2c952c384e619b2960c66d257f1f64139d24511d90646139819125254af643f889b0fb115561f3844d24a5154e2a985810aa94aee3199254a3530f948d452758092061c93a52b9864a0c5295bc87f11e619a295ac42f089219b430b90cea56700c40169032a563192c2958416a55f235440643438cba01c4216434186820de41a152ad80824a1291cc1bb24710c560de8314a5570554008808ca55306f418d81f724ba19ba953c011001a053a952c00d02a10c56321806503ed0c4618a837106214a8e2e1841b0a994a866b4815787220e4c655415382ae00640a9529f876216d42b346df88ea136236dc6df0bf21b6a432c90710c94a7626f84d7013a03a2434c88d10d14a6e320866ca53308fc14a52978c6e07aa94ac6930e154a4e04a80c4840f0f0c1e38206a5230f0419d528f820605428a3c5f70bf21c2a8a2d143228e1c3c8a2528da2f645dc3879178a3470a543dc91a2a51718bc8e550f58c82190c87a41d1837600dc12d81d0a513040c0955287812a03a2942c09501914a0e88f91210e1e4472940c1c124ff197c103527d87ca168c205487d92620db4446887ca4f714442e3854ca4f30cac4958873923a21ca93bc3e50c6e102a93ac095018d2436490890ca4e7070c1248028a4e31f5c385525b80be496a937c31b03ed49b600d860ea4d7193c3ecc3df08290a9615287d90e1549a61ef8069082d243e42888fd91fa243a933c2d3071949960288126a4c7070432d860ea4c32394404525f8b7e1362405c9211015497647288ec9173235445c525b87be10540438895123e202292cc443086e3a3a92bcf6b05ca3baa45fc91d117d49561f2845b24a7011c20452518c1e1f043a4859283ab06ec01b861903a9493e1b68881124e21da429c1bb10a60752926c3af07a1492e46c85d4a4930e541e943f587ba0fd2923c3df0825491648f8894a48706ec0e8524180da023291dc7c1247548fe1ee8617087a0fd291ec269071948ee3a28592a4730b9430c803b03a5033608181268197032c00780cc8acf159c2ea523782de0edc09a8198a46b175c2b3c3d50937237c4708888892f125c2b3849aa467165c2e8412f8a621ffc421412982520044097523180a210123fbc00b0fee1fd224fc099093e0322917c5d70fa648b68ca88d690632474418522b87921f6a914c6290805489e30c81d0a3f30f9c8fc522581360aa407452238ef617ac3365221833a054408584cf09a6164c90fc1b70b4e06ba90ec2db0719486e169833ca433067490ad21501d1485e028812aa42b007c0a85213923e23b28fac17523e948460818154a41f179c0db47db8f7e1f6a905c3e5241548361f281bf00a600a2905c40b09f61022904c1a109c1481e31784af0815244647688fb923e23ea3fdc7fb1221130e26084c3240b15142c95203909a23ba900c63700a6101a8ffc8d5112147f60c58592a3f706740a7801f01d12136490884ca3f314fc227842ca3ef04141c648558206013c184812a8ffb1ff442a409f82f6027a8fac59306ee064a8f9c5a308ea13f425b51ef83b200a28f1c4c723dd21068f18840900f210440388d70bad47c631886d8a3df131415d51ed8f7e081c32d865f0fb547ae0e08206a3d3040c0a751e7848e0b0415d51df88ea477a8f2c0e70575478e49388d6a3c3039c12382baa3bf13ec26e51dd8382198410351db8fc61f747024813922e204a30dc6170c361c72415c8fd105523e648b88f8a3b3168c25b51d79242223a8eac8d71187249c46148c990722362431c92310c5231e47088c88fff1ffc46348539122235442951d38b5212f28e8c68708d5473e00380010c2e0fd4336888f124223ba8e6c3b3077a346a8e5c6930dad24964928718a393091c15b4925924a249c47f4905877e3132400c8011209471e1a291c587020afa8e1c1c3038a0e328e0c247050146fe3de83a50da61f228d5c3ad235546f6400882101ed46ee4418839924620e2411c88901ee200e4018822a373075c1ce827aa36f0e4c668486f924621ba8dac3e907d6164a8d9c50b0a6146c616991af848e0e741c651ad8222059a8d5c2cd065546a63198408a34f212c472c91f10ad222e49883d1100b201444547f38fe623942fa51a3a3461f4a8d2c295234724b4436c90710d921ae493886aa343040c014519f83ba08da8cec16f07620f540cd919b910246664938840a32f24bc423c8e1108d46564938924a3270e7413e51918bea23b448f88e4a31f0f548c6c925124e22021ecc839124620721ebc3d906b20f5a8c5c16d0b360e540c145db88ee12d22ecc5db0ac617628c4c34d075a0f5a8c3c47b09ad) (ReplayFast.packedGroup 6 0x49aa866c3e52461430e1f29206a17f0f9491450a180f647e2840c0752449043e0bc810e8e9f1f043a742538386094a0c9c175032507ae0df81ea880b0f94202440b87ca102a34fc7c30d3d10b61f3842c85bf071416f451587d614520d5c17703551f263de87c8880f0f94203440387ca100a830c5c9245540ce32e932a922f01f48ee485b87ca480240bc5a9237d12a6254840688270e041bd833c805f00bc86990cf00d2430a204c64107be4b0c209428587ca494a017c02f0812205c01782850cc20f9c036885b085910260178409102f114c86c4409902e10248664817a17e0f9c017828500da245c1a1842d21c6196486f881720c202340089324922f0a1442dc53f21b1205e017828500da018c146926f10b6245c40b808d002201040a89033032a46c20fbc643037a3c6c0fb4285805e428496c806f25c643340ae9081262a428486c802f085e114c86d806721a509fe13f837305094bde2be84dca5d71bfc39e52e3805e085c96cc409214242fc03292e3085e433401790bf00ca4b6486752e3a1b6436292ac187024a007c06250dba1424b8c01790cf25ae438c92a90db25d64bce31f8f1b25714bae0178217217d4b8e86790a1219a00bc22992d980e24c3a96bc45307ce14f41a152cf8d261b52960c195036d433e86790d8a427011c23048578c82215c909929aa363024406c50f58c5e4bca867c7b3219d43861e091b0a19f430c0f690d3005e436c86692c1085e10cc867804721c242040ae92412141438601792bb21c2436c95e90f4a583436c92a90d30c824b02966c10902a9430e85f90c3005d217e43f885e912b0f1c0db4857837a0f7c42b889503ee4b8c20b52bd8086490295ac4790975430e10990c2a4ab00bc86d86110c2e4952959c475097548f6035808ca447497433552218d26461a86ec64125793f869378f1ba4ba19b278cc2730cd524862c48556917b172c447c47509ad00be01784098f664362017cfe121b600bc22090cf07ca436421d90d3085e223c02884090bee4c7c850853f2661223e9918fe0901b2364404c92311791fd61f293288f4b46ec1e7402f805e436220ac47b0da90fde91d859302161452017d0c31fc2436c20a802f0a4e14f429f90e32142016c0af90cd0f4a4cd41fb47a5864a0fda02bc63f244500be8618fe100ae00bc02e83f7842242fa017c057082a430c7f090db1e363c6491e90a100f620343d290e30c7e2024840802f010e488483087ad21c2185433688ed123e215c1fb86610cb242fc86f81bd051a07d21fbc809210201ec1f3842d042242fc0de90db08924ad486788ef11da0f7430b8921123e223c3fa885707ee07d408a92ce901301ec86d9211062e0cc485f81bd101207da406c415247a428403d83e721b6203c40690dd10fe235485f88f310ba06f432181f7062e0554008866d256a184430b8409219d4ac61ee83f6a47b015c86d90dd217e190c3d290e32572202642f887f11e6202433647a58f4a015a86ed2b100af3f8486690dd00ae016c02c90a1247a418286ed0cd2642105403d90dd267a3f8286ec41507ce430c7f090db101e437443f805700ba016c02c88f3217e42848308661053e10b493f90e30c7e4ad286ec41507ce430c86d880f101a21fc46a88f310ba4b3403d90dd21c618fc93792b5217e198421650dda1b6197499592b50c7a190c86f92d7217d22660de81f68bd706f43219304882b3f8486d90d307be190402f85eb082a149c98b8416901318549754415a1a63f8402f880921424c7485f9339082a3f8402f815325ee226446a88f121ba4acc96c52f7a5ee3f8286ed0db2536185c867804d21b9105686d864107be0c5c20a92dca6734cec869531da1a617ac958c2112185202640490e321a617ac7f0805f07be436c958931791322354478932f25d71eb487052d7854249fa48cc1bd25d60a3496b4809a1a61e942f5441590be21fc20a45eba19a3f8402f90db0c820f7c33282372672149c20b8899112a235448f88f11232202498e90a10a8201e48718161253642042f5877b25a60c5c9599316a673436c3328237219a3f8402f932100f24ce443f880f267b0584840928f033a418496992b3a0664acc97ec0eb010d105644d8414a4ff01e40e0833924fd43761f290db0c824a6c962861125fa437299dcfe100be203c43f93399136436c99bc6410fb14cd632181bd03ee217c43f922391e6246c911533381be00a2998c07b08594b369668fe0a5b74b6c45e532f8c2a4a6a977c641257d48ae384922a8a931524977532d89a6164a995c3e700f6152c216532980a21022989c05d0c9a4c4a917c5b3245d137e23a859289b7136c2c184dea64f187c28c875a902b247c40a5323a6464332992c19d02a14c8e0b0908090ef249c43b836ca643428498fd0cd263b057c7f05255a4aa433a98dc29d07194c660618126905b21fc4165317a5b247a2987d30f01194c56021808ca62749bc3a088e78ef6239c42f53118f120d02987c04302ba420296ac06925aa49ba986c7890aa54c2e1f28408a61316242c1854ca60f01040465305863207da981c19d2603136497fc5890a994bf6259840aa5e70f9402692f285fb0bf417a838ca5f711d426e526f837a49ba97cc187035d4bde02f926aa5eb0f7c19292b125ba4b2e9658898a5e712cc20352f18962128c2c952ef8a86)) (q (ReplayFast.packedGroup 6 0x506e2cd93faa83311d4a0484b4a82f166c9fd88c90ba950562cd93fb282723242eb541190821762a07c5d901ee503641288e2a817064c9bd84b8a81318cc9bd930b280f02fc0c945838b12160c2a854058336099642085d484c309941ae8260a7f30b149fc5403a32a46641df93e103361b84a00c0cf09c14ffe2e1892109c14ff627f92faa7f70e6c0558184a2b711d425e5011a2b6404421a916aa5cb1c8c97253f983f20ae29fbd1910cd54fd6285851ea7e70e4c9e953f18c6a07aa15ec5c3084e138215cc2bd06f60ae29f7c66504754fb63c09060a7d71b1c25a53e983f20d029f3c3d1231a1f429f2c511021d4f8e37593e1877e16ec3e953df859a0c9a9eec47d013d4b2630092c8a7b7041c98253d98dd61f3a9ebc6350c621f229eac40d09c14f4e11f8262a7a301fc11b53cf83f600a29e6c1110a394f2e21484daa7931b843e953c784064a429e2c7f911551ae636286b90c1d4f0e1d987d0918f231c29853a3924a1c642b693a312014f060eb82d506154efe0eb830aa77b1bac3e953bb85a60c3a9dcc62f26154ede3b4813106814ed60ff833aa767162425d53b190e6210a9d7d1950fa54eb60eb830ca757109430753a980ea00a29d3c6eb12494e9646085d0924b24943e953a3915a12629d0c3bf0fa24e7e8cb819aa73b045c0c1539b86264e661c0827ca4331dcc3e850a5892a22bc41e48c7918e24ba7f2c62f04f6092c36a4fdb82621da419f4fd983f20ad2033c8211089016e02d8fdb00d2019c7ec4fdb80b63f940328fda80b7016c02e805f2149115622a9218a34301cc8d05397820a0b7a9c8d39103d54d5e03a9356825b0e8c09653958c86017425f8899059a0ed41b6c29510da0db294bc519252d12a631b845709514e4e43b886104c54e460618128a71f22041ea47478e8e0b7a9c6c04d08094e2e224930aa71318cc205538784a60e329c2c69b04a54bf6016805925f94e0e31b9382a70318dc9c0538388ae4e06029930a8a7314e429a8592a6ff0a3425f47d98c7a1f629bec5e30ac14dee02891a889530134254532d899e4cb29bcc1872525496e173925aa6ef188c1fa536d8c9200b4075936ca4b718840e951fb8c4647ea323c647005a03c492d537588ee1a7a9b9c2d3067d4dc60c380c4a6df067497c536d851a021c930d26103e9099e133838ca6d700f417281d2a6d300fc21981d324064a6a9b3c2d307820cfa9b2c5790aa1224e44987fd03a54d8e0359306a6c30114046535f808a09fa9aec31903ed4d6e2e1854ca6a70cc49a98916897f190c0fa44b9897215f425f53598d961cf29abc2b321cb196c8f550a3a1ca428a9aac029028203a29a9c1f901ce054a9a8c3c3067d4d3e3ca85130e96043a136c26d269b1a5c998534b8baa21ec46c53498966102a9a3c40d09b54d160c38310a687093c30753418b02162426e533f840e4ce299ec33102a5161e2c3859109b14cee2ff86d4a673172c0d553358d364cc604b8252a657173c0db523f891248fa994c47509694c8e1e2838ca64320e48c5531f87aa4c768c687d2a62f05f40dc45eb80ca17aa979c61725e53c660c381288fb31f643898f18a62723b4987d245219d4c163a48514a58719043ec861725854bd630b866ca5c7184c38a866aa5bb0c5c0fb52d98b4612d2965c8ef0cd94aae30b81f6a553185433651ab807246aa94bc61f256149de09d841691e72064479526b8b960f0c0d55255808e18a420352538dfe136a918c2d3061948ae023922980e20232872c52b21c946fe18c91bea44f0b54087467188ea12da337c6710bd219ba912c62f256548660388922a40f17340d54f1788f2027a78acf151e2e164a8e3c3c1238d48061c08344a3f7122c1fa51f9a3da185c01e88ef23ae4ac28f6c6170cd5477632c842ca37f433c8d8d2cb21a546ae245923e9137226c86750e38c5e101a86fc5810b12136286dc6292615226e44d885f03e9247e2bc891e9fc316fc36f49278cc210b2491c6550859247e2be84d88f8f18b43e3491d8b3617521fbd1b507ed246603992aa920f190c95448f580924952475c6431fc123a6323891891c3014c93b48df80e647ea46ac0732431234e0e091ec89530f9425448d186364c4a467c06925e90a9639482a4919b06ec913418382da060a0cbc16f032d066e0b7819a839f06ec0e741cd837607320e9c1bb03a506160b6818482ff05b40bf418182da06021fcc3dd07f122361a491aa833305bc0cc441787be105a0fac1bd03e907ce0de81f28f9f1ee43e747d58f721f523e8c7b90fa110661ef84188fa71ee43e94101911a0402424c88d109120fe446883e904b223441248a791c2229a460c8e111bd22c647088c090ff2384458483591c220d240cc87f1031203e43f880e9053235441447f991aa1fe2457c907115d228e48388a29043241c41048a1923a228243dc92310f5209e49188268fe3248c3f848ad924622b2348c9270d2122a649388a890e3249c4384879923e21e2005c91f00151a4647a86908beb23ac2fa48ab91d217d22bbc8d30aed22a64668576914f23442bb487b919e15da239c8a908e521e64538472905322ac239436d90f60db2413c87906d9040641481008fe3209c080400b8fe2002a3fcc7f90015436630386d6a1a701a496e434387ce0d0a103c1c1040d18760df929683a318740e850cf80d2) (q (ReplayFast.packedGroup 6 0x46f68de8844aab704c4903953581c654d2aacc683058e075c11954a5a7fa11d407194a4aaaf0b2c43b432986d60a2c19455558776066a999c0e52665554e0bc82d5235d554633d87650f6954960709524aa9f075c11b54078246501aaa6c23300de08eaaa5c1c70615552606a83bb29dd551e432883caa8b033c903554385061ccc13d55418242048c014553fa336065aa9ed1bb07a954ee8cd83d4aa73466c0cd51f98a3247e2a9bc5150b2554d606e802891a749fc4698075240d54ce2ae94bcaa634d5c46980790355512e187830d28960e32a97c13b02cd4c6636a8049263154b634387b4aa570e041b98387268554a60fd8089046d549e1c083730619549606d8028a86b0fa4a1a552381c207ec15f552185ae1d3a3fdc7fb007920d60b388351111547e1a68cb4aa3b0d346e64ad995b22b74307551b8792039c8f3551988f61a7aa8bc2d5005154561ce91af23860b5c30747918b56064a3c6c7910f19544e0fd80e10571200e4018888aa23162426b550f88ee11e41295343a3864d0c1c6550b875e542aa86d1bb07ad542e1d68d12aa130b5c1c6550781aa066aa82c2d70625540ea688312a7e30fa49f842f3a36a49ca133c39d05e6099aa80c01f02a91d263a4860ea9ff04c499c54fd80d6481aa7dc09b04a553e62e683cb0fb51e363c6860ea9ef092c9ba54f589f612e2a79c78320c153c68d38898a9df16e40cd54ed8f424182a75c6e10e3153a627d92b2a9cf0e8c0618280a90f0354a4354e5900a0f52a71c3c3071953861a383d6a9bf0e740eb82c7273553760ef823aa9b70b4ca6cc1f90679535e3708290a9ab183c3c382050679534e169937ea9a30e0414154cf8616071c13047878efe1e1c30754cd838e0b2c18654cb852a21ac44054c98dea1be4307535185a64d42a63c1c7047553160eb823aa987170c26e54c1873a0b0c0f294bf848e09f2a5ec41b0aa51bde37b86fb0c1d51ce1a683cea81716aca0553a7877a4e9a9c8c049272148be3dc922ea8af10dca394e918c86515a746ce8d1d211f6621b87d8a6d3188c9b4536d80c64db2961c433258550263199408a77b0ef49de522588ea4892a58c5b123654eb630a9444a73b0e649ce537f873a4eb2992c07326494b1e02e937ea3f700dc8fd47bb809a4b1a080c17102011a463dd86908fe305c43f8482987c220a243cc3e110f111ce1f08472a85f0e6ca1754ad8b7652c290cc3b92431522e2df94aca8cb168ca455377807e4dda94bc65728c900f601e9296a97701b4947538b80a24e2a0c8c0490321529e2e594a6a8f318c4a3c54778c6651daa2dc3e728b5495622e9254924f01f4493461d80a61872a5cc7bd02ea0e9c3e486cd0d76164c287860ea96f0efc8cc91950b7652c40cc876902621542a5ac59909d6175aa17c5a1285d43d642d90f504f552ce2f38506a9630efc3e854af83f24a4290cc5b7243152b623a84fd09b952ae1c983ce8d4f1ab43535409880616aca0454a98b3e4feaa3fc5a128fd529e1e380e70355529626b8593294719742a1842ca94316cc2ea5225a44a12daa4fc2d5275152762bf8192923b16c448e549b829649aa097c12f033152668ca87d30f9e15c41908876a92f066c03380f8a92b16e409b8198920b0ee448254938baa524691687d09fb30f047ec548f87664e9aa46c49b0bad4ea615b82bb012a4ea29ccc39d27324eb265ecdd9015e32f2a45c47509fa12eaa44c4ef01ed521e09a8196a90b01d4940547da8fa1372a41c0512771520627f92b2a8ff02b40c2547da50e01dc26b547b8ebe183a903c3cb240d51e6025827903d50d8e25084af0b250cbe3169448865b0cbc1b1832c897f017425f547780a2102a958c03f0c464ac2a3ac06d242151ce03487d8a8e30874187546f8b9e1fba911d22303e93c6e78d81f4a8db13ec36f44a7894e1b520acc07302b151ae19f8916913701a444d48e980d223a2a34c03f0c46490a1bec07706f949b600e926c9137193c44d536b8c464daa582c11b02322c129a4c62f009a4d2295fd2bf2551519e30b83f4a8cb1a4c3eb87210e15518e2fb92e4a8c3129c42d532786a6054a7cac79306891fee3fd93269f033e5421a8f80a8bf010c093545da34e490aa2dc17902f6070403e8028a8b316ec0cd54578c2619aaa2ad19b07a5514e12f8e9d90ca221a323c4390c8d3a1e7438e9ca8a31e042a653f187ce135a1bec38706fa05ec0bb80e909aa0ada9d0c6e109ad3e463ae874e836705d40bb81b29efb16ec9d04f779f2210d47be4f71809e4fc2746c4c51d0e110421d8f709d0f3a342198e869d233a4422084431eed3a46748843d1d0d513e30386dc9ee313147b8544d80be105aa25c17902ea013c09354498d26498aa23c3e507ce119aa22c63f0cd951060ba8177035d3d2ea208f4aa88718bc22b84a7080d51060ba81770bca06caa1fc5ff0db950f63878668a877124422083f4a8730bac65154378b6a5012a1ac3e709c150ce0bd817701d150c61d883d2889711342258234a85f02c40c2542d8d6e1b0c307542b87d60f9c2a754298b8e1e240a58550a4a7140c20d80e724a5509e1d68327284b0f4ca11c87311091a663e186990b2550860e181c10569507e0a1814900514fde2d987b902da166c43d53f186124fc235ac24d05751abe36086b50c1d1a9e35786a727ed50762d885b31c01) (ReplayFast.packedGroup 6 0x16a436387c8ac93007c0935547aa8e098ab23c6312395591633e8236a9330ef44359498ac870ecc1ea41f183e207bc9e2564180e6053a194c3b5232a21c41948876aafb0b2cabe825cac7f0134949563d8b8e06aab1dc783067d56f616995bca34b1bac1de91a5277958e62449376ac6f0ef43758294ac6b13d407d5633907658c64188164ac5f1d943af94c8ac5b172c9fe5629a85a109426b5597876a0ef46e8555b83da0a3a04ec58f013a11ec9c3548f8a06565a56ec4ff09ba1be4307942d0c6612d20e7c357073a073c12381d7058209ec0dc96292689073e1ab81cf073a06e4b1481d726fe0c44a9381c506f20b5c16982d50222048c2d687c90d7a1b2436786a1102e05d43de87dd2ab6542c0db948f13fe2bac56e8a9d236a1bac27785af1249523e350860f0cee5534a4783d7110a20c4812813102cd58ae6898d49243258b469f548fa91e5472aa6c0b704ea5534014548f869a344c6db8dd109de523c2db90252a6a58ac6e2555b94ba37cc6918de91c063684703859d09de0ed437593a32ab6249405085b71bf658b681295352c574f74a0f56298ec6073ab13c5cd23695896288854ea80322b4410849901ee11b4a00412f8b7204bab11c247058209f29d1c4ef077a1bac9d156218cca08dab0fc3d901f5586e2cf961a85e706840a3814105e558762cf83952c3704640c1561980e2136ab0bc5cb2369556e6918e0718ba556c701561581d63fa2b09d26d23d5584609894a6ac1f0e740f1832eac1b00540138126ac17196c38555718ed204c4ab85609815a0602b03c0b7013d581637093e0ac070b1c3f756018ea20c32affc41d09b557f6287877d0ebe5482afdc6b92a32183aafcc4752bc157de38482beabeb1e84a7c556f877e16ecab793e0a01310cc80455c3877e570aaf9c4d50aa557c6169833aabdf15ec0c954fd80da53f2af6c3ef22b141968ca9218a04b54d499c4fd19fa240940789064abd715e42be84e0abd31cdc39284da9f973f447e580ed1fdd579e23a84e0abcb1e9c18855e380da053aaf0c41b2bbf170c26b55b580da56d2adbc1d72b0f0e7402180412b6d52762e1958684cf0e74133826f05fe5272419c0f9104220caaeec38d0b1e027aaedc12706155766088830aabaf211c49794ac827b16e41df9219027a55baaeac3bb2ab5574e17b838caba313d407c55cf83c60c42ae6c39d03c6048c18555cb85a61e0c19e55c9810a3772ad5d5ab2b8f01b40aa55c590e60cb20e7c1cf1c09570e12382b52392033c3709197a32e5162ae0c01102a956e610282b6a90f40f47f880eb20cd51ee217866ca75308ec119806f2501439603790e4839f0d5c9d48d47075e073c7358ae515c206e40ba839d28f60d346e782d326fe558c3af9487078a0f0c7378c812ab71baca839197a32e4f82a43d5650c1e1e1c100833ca76b051c9da547b839e39ac1eb888110d64ea46a383af03ae2b9457081b902ea0e74a4382d326fe558c185875f02460484a3d807f010a3894343823703da07fc10092730052183c05b847f0f86027c1c680cf078a0a5c3758e6ea8f751ec0db5487839e0f5c44091992752351c1d781d7290e51ec03f80851c4a1a1c11b88d30fdd51ee1eb88851062075c0e78ae515c206e43f7955b06221e5ca7c87050e0251eaaadcae515c2044409181212ab6058a9d4c1d7039e2b9457081b902ea0e7412382c104f602f49d48ae515c20d34ad08dcea753091c7a181b70fde0f1c3849553275153063b486e10f9d4796350871ca20716dc9de48f98586091c2f646b18d8a53020e7c1cf0586091c2f7c1b70bdb0f1c8f2432f817a09ea0e7c70d03720e7412a82e115c22b940eb82c706ae1a0caac823b00de073c1a695b91b9d073e86091010c32073c4278851109a23e447e88ef0cd217b42f7863b0c7e18f4358875923d644248829103220e1dfc19755bf8f1256f60a5833eab7704d419555b985a608049bf830b0ebe048c09086b924e609f2adbd1b907020c2aaccc0c32b3156d60359338ab4f170c1e287932b4d56ce2dd9236ab63030c2d592b2ab5f437c2a755a185a6558c87087c12b4151ce1d69472ab5b010c185490f921e1d6a469c5cd0796234aa43cd471902521c6e755ab85aa040c18555a98f261f6aad3c6fd0fb556962b887d0aaaf440c86082572aad568e44083d6a3cb1bfc8f2432986521f3aad0c2d321c20f043e194d4ab3f170c493559d80fe08eaaa5d54b04b951eeaae947b0621566e3b486e10fa953461ce94d1061556660eb82c704fd565e3408468ab2b0d741ea5593814202bc0c985ab1c8156463508262ab1f1d940ef8310ab1b1b2c13f558b8ebe1ed2ab5c475097a53a49c053f3a7e60e4c431956aa7971c1c0149333279556262778e36849f093ca8c5587aa22153aaabcf411e7e555c18555858836118aac1d53d28fd56060ee830aaaff0774188557d838e0c32a98c76920c1234e469953129f155ee1bd8282aaf317249fe5577872a51faabac41b09b555ce1f78496a93f0de41c0949eaae352b4ab7d19703313f6ea568fdb033155a62e586ff2ad155b62bd8589097955ae44183d4aad3039c9fe5567838a545aa8dc7092a3555963e1824b0719558e1ce81e50eca0c32a83c5bb2a0d5266a4c8290aac354d49fe4803900603e23c8c0c30f21557e16b875f061d55760f287650621)))) (q (q (ReplayFast.packedGroup 6 0xe248da54078052549412695dc912b0f040e09421033a57c22f7c147278d0bee04e85ef0fde1c240e7809d037217bc6778e051b9e0eb41c9834d29562204a8482fb05ae2b945708895280d0bee1cf82fb05f2555caa5860905f607141cf86db0c5a16ac4eb91cb293e064aabec79729f1552e31686d68bdf54241c085ef01392a7616a8385038a12044eb8a9d2a49547e09181e90621542644a81b9073e05d404e81cf15c22b946778dcf1c0a0eb41c981b7069a3d0ca55838d1106221411e88631062552c81c95930222048c09095252ca6418aa7ecda12cc2381aa66c88b0fa5225644a809ca94b09349ee42b78386070415b54538c623d429d8d3b1064d4e7e9f083bf0b764e7a9e7d333056a4f749e7544b8c621b5aa03d40707020b5415d9333024655faa03c39f02ea23fc970830f061a04840ef93330c1e4fbe0fe82b8a70b0b4c3b2875f29a94b863e192e0a69b21a448451098e061c1c30751078bfe1b5a853c147028200a2834c30f20830c3402780cc9fa31f04a844fcb8092012c1884f4181364e12756c3cb0b9a1f6c903854b09b533c67e58fd101d603bc81d4c95a9fa02324ebc5ab073e501a18ed4f90b9a1efca52409d86ae02743ee831c920314442c948ff873e048cac04547aa3e331218ec09d03720e7c2d687630f921f9c0e781b70f7a05d418e82d307860c34b26944b2386077c35d82530046026c3c393ef067e0cf40d082011d590c868c694d6863b0c844eb823f037202741cf85ad0ec61f2435081cf0fce0b24acb831d1c0e37441c994d7069a22044418f411e7e218ca668876863b08fc0dc81b7013a0e7c2d687630f921a840e787e705921ef40ba87b9063a151c1c994d71102220c8ca88632c9e0b2c41385711e7e4ef4a8e454782ea0e7c3de91c30b5a1d8c3e48e0314ba36842e588ff032637ccb308123024244248128de908ea164ca5c853b0a8e19dc3da48ff8dd629740ba839f23861a84050934d030e0e3418882d5038e012c812826110c2218c8ca890122061c646fd84ef283e02e46f4431d847e02740dc839f0b5a1d8c3e486a10fce0de418681c7063a0e4ca2994d6863b06e41cf8379061a06fc18781870242048c088809d0f7a05d42d681b7034e46d40d1837b039e1f2435082c91c0636846f986eb2cc24f7488480291bd2109c36f84e309f61c64ae488ff1202240c8ca886310621f3c853831d02c9275e0dc81b7064202741cf85ad0ec61f2435081cf0fce0b243de817513ae274c6788cc519da0ef43758c9505a60f0cadf830f071a0c3467281230242061c9da81df0b6e00a49f78925013641040769068992b33c467686eb0d4232d4a8f9189220e441444088870d261c2c3288659232a200488090fb22061c6430a84f508110c8604e81b9073e16b43b187c90d42073c0db87bd02ea32546a48d2307660e4ca6b888310c60c844ffc2d32af90c860db81cf1a46352464a8393013a1f9c6a285cb037205d42d687bd0766535c44388211106218c1648801064234dc23a8593110a20c4440919513fe27ec1cf87630f921a84689834d243234fc28890a72c9e0e04b288193024658aab28c9ff13f602fca9a9650a14f0e7c1bc81a3061e429c83181112072594e075816aa9af0e4c1ea54cf8b86579a9f7c69725924a5c9318412a21302bc356859d27453ab623a85ad09c21374a5c8eaca14f0e7c0508187299d3ab627d8926864302bc35684ef04c203ec38e81c700fe4fba04ec1b9039e02747568d47059233bc702823f075e0e4c1ea8881110621ac0db85cd07960c843c195cb0fb607b4a6b432190c60e4c1cf88d31b9e0d3479f90e71e82209c1658321063e552c88490a720721e743c0959328ea08e2ab0c68701194f4642193459062059a756c7e1013b1fbc0db8d47013a39ba079c75102224fd204ec1cf077a3814677839307aa220c43188811186465444485cb0f7208fc0dc839f02ea03cc6e782d3078656fcaa58e551cc216dc28587d30fa21b843b4833f0262067429793fd081a390404e84e1015e167439d846d1d5a229a079c1cf077a3814677839307aa22048ca85cb0f7208fc5728ae103720e7ca4c834d24321b8473095fd01e639042d584ff08ea558426b95e1084a50b4a0c40f3abfa073c7028cef07260f5444388211106218c440886b047e2b9457081b9015e4d1412e87510eca1e9c0e38e552ca64eac067828f01e607b49e853ab89ba136c23d93aaab7f0f0cadf56619be637ecb2fc5b70ee64864285813b118d58a627f86de953b05d48da85ab15395586afe85c708ea13fcab087212c5155862d5839f2902061cab04fdb8b760efc8cc91951fb559761858635061d596e3b48556acb30f0c19e409d8b96136c26b81a30139595e23e84e0aafb0f0cb27534590c60e7cabe825d1d62071c9a255618b960c44187958f03ba0b5c16a94c92ac1595603d8154aca7167427185031c4a02141f780fb103a22b440484950ae6146aaa5c39f0142061caa54add88ea13fc26e86f515b94ed61e193b4a9c70b4ca71565193fe27ec1cf8187017e02e4187837905a6344c90c8d3f0b8e507c0d5557d90c655f4413564f861a0e340e3823d04bd5336a66825ea8c708cc11d806f23d5019e03380f290ff041c09348678d26518c385457584c64e4c433857510fe1262b26c30d2896077c34b86d8ac97) (ReplayFast.packedGroup 6 0x3f42b6bc60704a55b562cc85971c655b4e0c980290af6043aa02c5b507625012b68c58909c15b3e87f8ff102c24212b66d0ab1fe2056c84256cb91821762b64c5b10acd5b1e1c98b42aa03021427984449007200c1eb506d8b6214b2823d06d1ff603ac82343bb802e5402144c3bb02de0a22b62d42f237746eca6b486190c24f4ab3cc3c72cf15b0e1dd9494866b05dc19a81aa90c351c443056bd8b424e72144d19910e221dc0cb8289064d472e31291caacfb59f4b5e860ead830d540fc84131fb10cd619a838c82b35afc0ac5667ad7e5902ac7d6671b1d1d2e1ab958e865f07641974335866a1d2a17dc3ad05f55afe00f801901d11d268da87490b255af6936802301d15aee26a84cb08c15ae616f838c8e9704243a582dead6f15ec951488b911648623c8c3a30f21587e056961f28fd541e1de9506ad3f010cb4f424187220bba052c241014a098a54ec3c715395ad6027827aad670e441c98ca6ad370b64b4d56b18296529aad2c27505910ca68ca87b92b4a0ca2b57c39107a95ab63be850f0a995aae3be87850d715aa6288810f070a164a928c65d24a15a9e27480faad4b046c9fa56a3876e0efc6e856a1847e0e5c41355bb859a0d2cadd569f803204aab4ec5f70c62518ab4dc355295d598e2e1966329855a66007801f02555a5e0b093f4ad2b15742835693817a064aab8c3c103f20efc2dd94af2ae20cf2b48d23b0ecd5a3e7208cef0d5a39aab46c34f2a1a4e72a11c1cf28460cb2b45c3a507195a2626592b2ad0f0d5419e56858216164ab41c1db04fd0bee1a482faad03076c119567f84f61a4c31886d4acfb008400d80e88fb71e0c3ed567ba40e5706ae0834086570d2c195478d8b92183c3c687050fb559e60e78a9d110159de3a6851105bd55f61df957cab870b6c19e52f7858207e41e095c28af315e497b51c9858207e41e091c8a99b0ecca66445188a20232b3ac5130e9d59ce3cf9672ace30b34b3856738f521d3aab0d561046159c61a49426acdf007c00880c6acdb141c26c566b8582091c0738fd8acd3106c2345583872a560ab33c3491b9d59961a787a52739570606795c0ac4306fc0e08232ac2f132c99c561583b2030413f55f18bee1c2a2a3c13b0a8d572616c833eab8307b414942ed85da2202ad4c3ad07663742ac9d199232a51649f080cf2b25208e41183d6838f01fc0e3962084b3096443b55938dc20afaa8ec3c52b5151d632a860e852f1d4414b4ed78b521b1ca404ed59daa3b5c4135471a32a4ef28e3c1f9238d50963438238a80f3f641c094aea68b4d1441d534d854e0b227a0c3ad29550ab61568f40a4f307b4148506b86d60b8c12e4a9d90e221dc11e94a701ce04c415a888d83da0c9a2a3c3b90ee649e490c42998532104a176d19928b10a5e0e382ec85270a5c1b2829285f7509444642f78732167c08e818285eb20e444181cf875a0f4a0d2c7692785027617d83a10f7a02740dc81750b5a06dc1e391c3034a0b4c1a893b5295e0e3447f81a1028209349a641a583720bec1d085ad153a064c0e782f705ea0b5c1c0809d0f7a05d40db83c72386048409181a50a8e57043e4906b0d260a84a538707279e49b40369644a0d706e417d83a10b5a2a740c981cf070202743de8175036e0f1c8e1812102460694a9193cea08b41147fc80eb20d54f3e2e593dd269b46d401441cf8a8e02740db83c7037205d417d83a10f7a0e3414e91c30b5a2a740c9812102460694ae087c9039e59941ab95f1078e470ca5385cb236a579c03d9406a0c751c41894a9d837205d417d87bd036e16b4b0b82fb074206e42d695c1030e0d5cac7809d036e0f1c18783810f7a05d48e182d51f9606942a395930621151e17d83a1037216b4ae081cf2cca05d43de809d036e0f1c8e196670326048c09081a5074216b40c9812102461f240ba87bd078e470c3ee85470702172c8da93ce8a8f0d5c0c9812102461a840ba83c723860e34af8824d153a0d5c18681df078e470ca5385cb2b9246d4afe940728ea07ec678823909c619942a390392c2a418a2a3c5472a3a0e4c38e934d2c9d599e17d81b90b5a57040ba809d036e061c1d087c90f7a0f1c8e183572b1e0c3c7e5838105ae0b540d282bb056a585ca2455c18ec60beaa7ed62b2b82032254eca5d153a53f2b32c7e705f5598e270841b0a0d59861c98262aca71a542704895858a0f1c2f6889503fa54aab28d07120a203ac807564d861e013c18641a5834a46d4a9255c9a386039c2e591b52b924d0ab15c017001a0322af8d2e1061a57760ef86d8ab9344249f755af8b760efc0cc5459877e516241fc83f119555f61e9919b2b650beeabe8353013a0f0417d81f9058a572c3f7557d85f606e40db809d058a38140e78cef0726373c1a683ad079e221c400888310c60d5cad78e6b19de390436d86ad09de02bc82482610e32061c0e387ef0dc255f418855af8fde565e2e680e7294e11d4384906109ba579c27d9032ab270b5c1049109057d56062108468aaff093405c8f16aaaf106ca84c5c32b5d22560738894953b507c54e42fb86ae0bea54ec3c70b8e06ac07080db13ae2a74014812127c9508637080cf0571225637f82b885f702740dc8175073e0bec16983c125c22b8457281b7270a225416985ef07820e7c0ba830f024604840c58187280e52bc0ce81a11fb2)) (q (ReplayFast.packedGroup 6 0x4cfe1d087c8893f127cb7351d58052067c08746f5a74a24ba2f6d4910bad127e1ab868304760774a6e82390b9601542e7839f093e1e7c3d485ed0ac257f4a4d86f50e4e50d4b94971f2e42067c9ff46f58e7a4bac37c86f52c2517b624f87a90f3e0e7c1ab868304760774a6e82392dee1f9c2e580550a06157439e92eb0bda11d436f84492e1517b637c850302ee01543f096d50816119420683e7083e5324103933f2a423f440988509266a17b244ad3af11ad17b667885ed283a2e042ea91d50a5d17b6b6390ef16ae2ecc1d796c8893f0d5c341823b2dee5374a2381dd0472172c02a849f0e4e1bfcb8f84d907d211f4b1797272e19127e1ab86832dee08eca6e94470b960154a1a873d2e221d7c184849f0bda0e2444a449f873e08ec0ee82390b965c841e1849eae23172ca1a823b03ba08e43da97292e215cae2d993c2ae53544c1e386b52e195c4693f9710a88f172c0bb850308d611a4a23873d11c2133437a962f0b5649443da572780f25c42b92c47d09b15c8e1bc836f06195c8699c80790b9650d40bb971f09c2163c23d847d04a6545ab8fc9172936249a97fd2ff09c15c762d983b3072648d2b8dc5b3076648d2b8ac5d92db3126c1eb5567803e00440645419837e5b629abc7b31e9939462d687c880ab173c0db85cf03720d5c02a84d509a21c9c39085cf073e4d5c4eb970b0b560f9472887a9291e50629abc055033a0d5c39484d50e4e1c942e7823904764d5c47082d32b7e11942b09710a9c70ecc9175399810a05a260ac44122b1099e0bb94e280ab173c0db80550b9e099c27f86cb2b6206e2133c19d0346038c06e85cb02ee01542e78c150e764fc413381b90e660e74b8a95672e364e64185571b837e09bcb0442678e660e743d581b92e2a099cab38313273349d409092732a85305602a93990e6e30529ccc5cb00aa173c9f88c150f621e9c396939903c63942b87c04d26155bee2d985d68d6f1adc8b0843522dd5be680790b502b64252b6cc1c304f94b4635b900320c710cc80546b7887611048aa46858b32165c6f241918b2e2afa02ac1910b9e015427f8475037206dc1cf89d70b56172c06e80e30d0a4fc4ab386b70e7a12eca0c92d120c51ade07189d701ba559c0ce81a301ce16ac1cf84ff0d6e4ee4a7d86712dba061c2c5810f2a6a06fc363830aada72e842728b94a36f3f2c94240558322173c0db819d0d060d5c02a873b098e08ec0ee91b72e2158261cf95412ace5b4a8dbc1b7033a172c2b0879f0f52155c1f58e5080ab06441ab948d0b9e06dc0ce85cb0fce4fc402a87a9236e473680790b502be450202ac1b91ca207740918fcb00a946deb8096fa9bb313cc2768dd91c2e47348db85b30acd2e5e2cc8597172d562e0af90aaa91b216c20190cd0c660c4290ac15f216948361eb85b329191a1639690db096906463428191058e30560eb83570475064634285030b9e0644232846907ca0d5c3d48c151ca1452e2cb8df6a1870e4c6144e51836e038cac54c1583ba014418844d3a336535a0c8c4d3058a1ccc34285030fc210341f38077083a106c1ab87e71ca211243d48191122e467c2e7958a83231ea43cf835705a6430c0e082092a4e0c3418886392a320dbc1c7839f03220444307833f2df212e4b3981310a123054a0e85d511ae236446188390a5e060c5f94c15982a43be2d983b30acd305660a83af1a9d30561ea8567110616c441c8e3d1766582460a50c3867a0d041e192149ca311ac20d841d07da0d5c03b83e70b9e23540dc81b701ba068cb6c914b122e1e548cf82370f6a559c90687510612043c2848e510b2e37dc6e0834d21dd3946728970f0b66175446b88d911c6465440488050a36430c1d994d719c15c3e706834d1bad452e0db81a303720d5c169833f11fe1e5cac550efa15e452c19290ee9ca339442d985d511ae236447191951012201428d83d7218737c490c8d9c9ca3430c2ea85b1283a39441eb851b116322c444450c391b2238c40488050a360f5c6fc44d38d0a140c2e78357047208ec03a81dd09a6119423483e52e1d134e34283570476077c0ee823900ea5bdc281873d2882173c1f384cf09a61074861970f8f52562eb8781b8a1870f9c23590c311c21adca1692512b155c662cd85990b2e3002a81c0532a052a4e2cc859715255c5e2e581b6a92716cca495715824602f40f1805529a21eaca8157138b5212d2a9bc2d52a6d513e2fd944e8d8f1eac18946c18d821b1c2055537870a0b5ca9b5711a1563fc40af90feae1f5c3406e81b6ae1b0e7cab3830f061a06fcaa0570b8b5612d2b84c1bf038208dab7bc1bf2ded5c1e2fe860b0db950fe2fb943eae0b16645cf5703801e0034074570189ca13cc5cf56ff96f65bf62768dd8adf72e4c2768e14adf3166c2cb8c0cadef070411856f5a2d245dc21d900ea7370e749cd56f38c5e100ab78c39507262f32420c841033109962da8265033154e61d89538a6471efc1699322addf01949ae56ed833a043aa81c39d009a0144a8155a3a332568ab75c42d0c021452b74c54326595b9e2e781b8978f02b45e356e587262772b71c5991bd95b862798e14adbf466491b56dd873e05d4a8bd1c32a2e0e3224fc39f047608e40ee891709c215f424f8192a24f0a3489356db8d9613fcad850c5a24a40f412d90c4adb30e7c0ba860729f6) (q (ReplayFast.packedGroup 6 0x3c1a20bc05d07ce1f0c3e087bf037e5ca43078611082e342c78487950a7a5cfa784d35d1e115cfe02e935d1dfd342e0af8f00882f1f043df84171f861e5429e8fb2882f1f043df84411f163dfc29e879484e71e8c110838506fe0cec1138d0b2e5209ccb908417255710ec2208f72882f089cb9a8e8e84e7016c13984171d3e39fc74483192555105e0af82738f821efc7808f091df63be4b9387950a4e105c13997069a17089c6858e7f1de3057c7784d0b844e342c32b8ea91e0f057c7844d0b8c76089c02d87a304420e141bf833b0cc6342c18c8e7b1e023bec21d92ef1e0d5cee9c09720ae6b10bc1138e9f086650f69c08e889a1718ec44c88e511da17dc11082270f861ef48df8f071a160b0416286d702be3a7c7518ea12857184ca1e51bf8f3e3e4a685c63b113223944768221044e3c1c685870d237e057c74f9707086e19a474492bb1d26184c02994431d4146fe113866f02be3a7a783ce7b1e0210ec95487971e0d342e685842f237d342e685942b02be3a8aa15c7bf2e6a50ac6d857358dd650ac6d64d0b9a1650ae3cf92bb9f6610ec74d47a3844e08e433b81bf070a0dfc19d8227047218ac3d187c30f825ca430787af25754b5e7958ef51ebe233c7b652bb87ce433c34385850b160f9c2ab838506fe0cec3df8a2d15022a3c3b98f6d1e7a0c6478450cf9d363e4c21a8f7e8f471f0c3e085850f7e194c3ca860f0f4650aa113c21f219e089c96b92baa6fb3dfc21e8fa0a5af3d3421792d727023d1c2198f44a5775cd411390cf085e16142c592bb0aae5cfc9c0973b085e4df2b9fc42f27025cda9c5c63727155cf62628f78ae6b5cd4867573bae7610dc21e8f72ae773e342198f78ae7310bc9c057379f2610cc7bf5735885e01149204227844e087c7a752bb80e2433c2179360a19f087c1138f4f2576088c10f820d219d5cce32e854b0f293b1e46f8ec6ae6315742a6572f867a237a867c8e506fe0e147948f430bd63bcc867833d1eb60c6c93790d300c63d1c7628f4d1233114c29f8918a19f3d3492292d7219e3d1a95dc21f041a089c4768f4f1e52190c9548f570cda185c7a292bb1e995cb63898f470cb23d52b94c7c30f8206fc1f286370c1d5c9e32086431e5d5c867cb8f83086a3a7ab88c6170c2a3e22b84cbbb0d5a2e7ab83c61708664a6ab7bc6510cb608d2b68c6430cd91fee17487faa447190c911428987620e4416683cf05122202b64d4a10936073a9a2c119268a586ab3ac3af2c5f0f541ae8294ac271bac91755ff876216d491a553d826a48dc1a593d087f3188c1fc4159833a0562934c4770975384e01880868c9f193c9344b9d87de14725c8d53d23151bd62d986f52785214e4298b9109ca2e72429c4f309da384a2f6c5b30bd90fe642983f8971713c427b8b8aa827504c0c052db8b2e16c496d93f4abf704d41db8264ab97169c0c95559859a151a176c2ed07ad527e16b9109293d55563b1933eaa471c6440088dcaa0b166c2cb8b0eaa075b2c444487d8f7208fc43e93bca9bb0ef4a4954b986a6572aa52c3c72a4552461ab9558a3ab0e548ea548d81be5292a23c2dd2ce9093e381824e90af01a442b54358b5a52e2a01c5bb28054d560399354a75f0ee4684513b872a44ea44ac5b3112a17529d2c53f1fd54db61d983af075a3462924d003087a4062893d067224e43aa0c2c39b030947561cd8cc8a27f19743ca513b8f4a061288bc2f9261544461d89494a0c70ec49244ff781aa55527fac58f09b93fce2e1854e8b031604b684feb80f610b2420c8410bad07a6330860e80ab4cac02a87250e520d5ca6281e8860f0c1c7f5843b0882442a7f6cff508663fda7f5d111086a445a6ecd13b086a44fa02ac1e9058e01540f483570b963764a6241e58eca07926ecd435073a1cdc33986790f3a1e9c39684dd28321624a9086ae8d83540c20241e583ca18e2357c60f049657ea24fc6b70853400c8319018860f3fcc7f584331fd90be62fb842c83d3172c02a85cf03d21cc439084dd09b650d49fe847b08fa0be43f387b30f521b74b83863106225c8c99c81b900f6550217cc5cf00aa07a417c87210b961cc426e847b27fa136c39683570fce1b743b286310f6a5c8c819933885f31c842e5873109ba11f423d93fd286a136c39695ff083e0c1c17c846b0f521f9c36e97070c620c44aa081b885f318bc36e87c505f10c1e39085cb0e62137423d93fd0e5a1f9c3d986dd0c5e11aa17cc3a10d82238400980512a0a1aba0f4c5cb00aa173c1ab849f0e521ce439d93fd09ba136c2c481e905f21e7c3d49521060e529c29f8560860f172c26e847d08f6136ca1a971f2e1208dc8cf81df0c1e10a4a2342f980aa172c24f872927fa0d5c2e787390e7607a43f387e11bb21d7c3b282f90372136ca53807b078e1d943af85cb09ba11f423d857d286a0e7cb8493ab270a5504a7e819285f3172c26e847d08f6163c2c484db286a05dcb8f82532e1208dc8cf860f06120be4183842923aa0e326ecd48d2daa172c26e847d09b61ed43b490332672529c1bc836f07565c7cb2680c926da3764a4996d2a6db45ec8bb915920a241c480790f908824db20f4c5cb09ba11f423d858909b650d4aff841f275e11ac3cf87a92a424e940df860f03d2511eb8681b8a75f23849d2875f0eca183c009840aa74b06e418881232e19) (ReplayFast.packedGroup 6 0x115c1138665047207d413981bf0f323cb47b9805d0c861e8c97388e511da241c2218f79098a3e1ca158f850e6a3c1a483c643120e3a0e962870d1e0e3e123d1cf730f821efc7c58e830a96197481986110f2a10bc96e4799844e199411c861708821e648eb88ef0cde19b4b68870d0c7a5c9c7838f391e6e131438a8f308f3309cc0fa87990f46110475a8e911d763cec01e8ed29d77110430b87c10f7e01740fb831702c2191c7708541227d3ad630b803308820fd4240827303ea1e643d187c30f7a06fc02781031d6a01740fb83170256049c0ef81d70dba3b047cc8187082e3aea760c7c30b1e0e2c2c2857f07ce5954928853f1f753ad6081804f0f86163c1c585850afe06fc7978f3d07ce49440ef812a8f47110430b837f070a1da431f833d0cda23bc47691d711ca4b9c7978f3b00f600f47998ed30a7e48423ccc4410c2e1f043de86350f3218fc33688ed11ca4b9c3b383090f451e6631a87c30b1e1f041c585850afe1ef40df879907ce494474883090ecd1e667ce87991f253a460b08eec9d071f0c2c7838b0b0a15fc7c58f7311d30f9c92847a382c23b4a22bc1f50f463a0c22b88e904e6191c0818f331d223ad430a8fb89d6b10ecb6888f1255e215c97e80731d953a46113866504723a44b9487bd0c2618547608fc504de12cca1f4e918f463a0c22b8f3308764c4cb6848e98c6e1f043de87670612191e0b08ee288af1e8c741843b00be115c32387a91e75191eb94863b257d115e74187a32e5207d41398eb50cae1e64b94863b08ae10ec76381611dd5115e21d97290c7618dc029810308164e0422b86471f523eac47486151d9201cc42b464788764c3c47692a91f8e1c4c3238e911d8212cc7e24eb58f463a0c21d97290c7607d475a87a91f923b1e98992a89d6b10ec96a4e838f46089c0fa8e7f1d061ea4b9482271d4a18549c08069085e115c4758e931d52515c32b8ea29d07089c74d47a3844e1e8c7478f051d351e8e113866504721e8c7418f031f313a0e3d182270cca08e47828f031f691e8e0fa82270cca08e43d18eb51e0a5ca42c28637037e0f942bf87c30b1e0e2c92886130c763eec7418f329d6b184c0fa82270cca08e43d197290c763cbc74191bf1f393a0e95b92e68f475ca43868f070f463cbc7cc805d0c261c3c7cd86571f3a5ce447547a3ae5219641f687a325e64e2c0b08ee88f471c3c7da938b02c23b9a0fac273044e0dfc1c281bf1d063cac02e8eb51eba5ca47638f5f0f46195432c833d04723d947b48ef52e5219647b486551eca18ec02e81f51df93c1622493809dfb5ca432a8f652e723c12763cefd1d8e3d9277eceb51eba5ca41138e831e560174332843b04723bf49778f04805b00b407880869e0b3a447b38f038e663c1a77ec63b0e1a3c1c7b392ef25893ad67958eb51ebe3b1c7b282271d0601749614ec784423d0a75ac7c30f8206fc1f38eb51eca18aca3a4eb59e5606fc13982271d0601743d18f6d0c9a0e141bf833d07ce199422082391d6a19647b48ec723da3bd6386870f1e0e3d9a763c05d03eb23b447281f5258e0a1c7634eb58c2e19341138e8300660f7402e81bd0f861f043df81bf0c1e18c431a8f671ed63bf43a088ef11da22448eb88e50d1248fc0fa8f691ec20a1c395870a8f470f9c3e1858f0f820e2c2c2857f0f7e40cc2a5865d24a210bc3ca86110cfa0c5c0fb8f6484e7089c3e0837f0f7e0e1419d87a3044209cc7418f2b1eca3bd43218eb51eda3c0c7828f5d25ea49dc7af865d0f2a14f47b152778c86017447688e5248a49dc8694f05844e3a0c1108f651e0601743e1858f071616142bf81bf07ca18dc9288f5f25de5ca432b8f690b0a06fc1f2857f0f86163c1c5863724a23d7c02982271d0608847b28f0325ae3c147b552d78c861854a2b866b1ec63d8438794431ecd3c163cc8f629e07110421d8f5d1ebe1974b944eb5844e09cc7418f2b1dea1e8c1108f65257223944768eb51e0610bc22093811eb93c0e9d68f6b1ee2056c76d4eb58f4608841398f651e563bd495c88e511da190c1138e8304e23ad47b3844325c53bf630b8ef1888219b275ac7a3044209cc7b28f2b1dea4ae442c91d7044e3a0c138826f1ece3ad420b8f5d2e72184c7958ef52572239447687690c864b5c335935d0e1e3da220bc02d0c2650ea139c7a3044209cc20b8d0b0f4609cc20b8efd1de23c14783863f082e4b9c47288ed28563c0a782c4170e1a3c14337842f088611049c0873b1ef13c1647688e525ce3bc277ec2730f46105ca258efd0e523ce277ed44b287a0174483844302be3c143958efca89750f4783944b0c263c0e0af8f02a89718fc33488ed11ca5cd422192e728963ce2b9acef100ba23aaa1ed43d1de1512e220843b26ba3cbaa1ec70d1e0e18fc02e926f11ca23b40af8f051e064b1438a844108764d7477d4f078f861ef4783535d8cb25ca4b9e52f39f263dfc7db86592e51105e11082271d3e39fc73d841725e63c2475186591d1e5cd446752f3a572239447680650c86089c4838669085e185ca1e4f098f861ef4386870f1d423c1e138944a882f4ae447288ed0c86089c3e187c1037e5ca4744861725e65c1c334843d1d1e3a4c1f3860f0c623a8438784c51d4509ce3d18221070a0dfc19d82270f821efc13984171d5219743ca853d1d35105e77884170cba))))) (q (q (q (ReplayFast.packedGroup 6 0x225c414800508313b1e1f283e725a240641f383eb0b861e742a64ec187ca400a49dc5c91275177e1f283e7219e3ad475d83e907d6177a75dc3e707ca3aec801900b0862403a75dc3e707ca3aec21c843f22a93aee1f383e522b210d48b44eb587ce0f947bb8e96908316d41db88409d4b1f744ce4e838b7e4fc22efc5df0bbb17742c94d0b88824022540d61b156529f6169839d277d26c61f383e51fda3fec3d78ffc92c7007400a808c92bb23642ec493b87ce0faca28432b859a0caa475c0ad2149215641d88bf0a3916be2d785d48ff70ecc1e947f787ca0f9c3d1c68708c11e664b1809d143916be2d985b10b5e138c1f383e915aa135c37e8acd09ee2572327c93b09da26c2323c7bf0b8246d231ad61b14f918ae895852b2155185e3498697057517a62fb85ff0db112a6b2480c480b301640778443010d129e30c866a882f1a4caf886d487eb1e142a6438b8b9e1c343f742738e7609ca180c7b31f650bfe3b6889084e71ef43df82718bce1fba113c7bd0fdd078603488ea82b31ebc74d40fd9f263a6c21c8fa0814f4aac74784331d1100f692c8e9308763e32019c38906fe0e1411380a7041e08241058033085e0c0433089272e5203f40ac8e9f087e3e9401e8fb282b310bc493866107120dfc1c28441087a3a6c01e8e9281fb10bc493866107120dfc1c28e891f06110c7bc8f7f007b478c9d2853d28d500ce07e82ff037e029c0f481df03c218d4318866102b200cc138820b0412083c7a78f431eae3d447a48273007a42841c542738e1e13147aa426f9a163d9201ec66f11de475c01e841702be3b3c78c8eaa82b30564019827101fa029c1058f731ef23d74330815f1df242847bf4159806603f405381bf0c6e07a47c693831f2500ce13880a701fa06fc019863503d2082c7af815f1df6058442a8ee0806709c4053820b0412083c0df815904e60c0433081e92e5218440f081df04de3d3c38a866b11de475c0198f5d02be3be2137d289071609bc1fa8f651eba3dac76d871523f10fd67a28f5b1eae3b643a087fa87174a243238f62860303f417fc0a704123d1a019c033247d09ce053820928a603f40538209037e3d1c0f4c7c30f820f9c0f44159814e083c104820b01fa09c431d972902b203f405382090f86163c1c585850afe06fc139863f1e8e3d6c7a883e70c624942139c0a70412083c7a7415982b21c547a7415984e63d747c18f730c7e3e2c0af8ef90a960562139c5e9006612241fa91d711de19bc7a74271814e08241138e8081fb029c104822701fa3a02137c54102b103f60538209041e3d3c05382090f861f04320843b01fa0f9431b92630f464b14337870d03ea1f0c3de8f51094e3d220fac7131ea903f6053820b04123d0c02f92c301fa3e240b0815f1dbe215477c41598f821efc32f83390f2903f621d864100be4afa053c159043a3ca41138159043a3a040fa80a701fa10ec02e90dc81fb056410e8f4d014e239447681f50c86056410e87ad04de5ca4139827106ae03f2139c6151ead09c67a484432e5a19aa137c1590f5a029c47288ed03ea190c10e97111de23d12053c1f502b20874053844308823d341ab8f451e9203f630e805307120ddc13740a782b208740fa82710c86017425f81bd1e8a185c3d58f570cda00cc1ee88ef11e2475c9579467007a021c2408ed9009e0bfc09580fd0fee03440538ec524ea3aba138c1f502b208743e1858f071616142bf81bf07ca18dc138827324a23d6c9d687ab1ead09ce1388f47265e3d5c31b87c10f7a0c043b34271ae520174476924504e23d5432c93371e8d09c69638ec511da491431b83e50c86017444c8317097e0a1c3e1858f071616142bf81bf11be3bcc95c813b1eb651349288f4684df12a4a21828083eb0564112821d1e9d0566113837f070a09cc0fa81590f3218ac11c8f351d060cf43278f9704de4e042248fb284df0f9c7418fc306361f0c2c787c10afe1efc0df8f8315020b1c0ed827104de0b043078fbd097a3afc32c84911a1a3efc6de86eb1b712a0651681031ee21ed429f96548c9f07d40ac862b1e6a1e64139822704723a0c7e192e710ba4abc18d838506fe0cf402e840d1d4a3e0cb9080330c9e2a040b085270776054c772819d009e3b340758ebf04de4dc2752c62b02b2089c11c8e831f661034b9486630e521ef43df8e918bca1fba741c79f1f652a061138087085e5cea516c1611dc918ae33b862a920f179c7d0462b837e18ac22b82210f321f0c3e097290c1e3d1c2c2837f0f7e0e142c58907086a1e7419e8f5b0d0e2a3c516877315021ebc2a6464fa362193a483c7af1efd1e660ac82271d3e088474044578f861f041f3947482b307d4139822706fe0e14332823908ae1e6473f8e890c86185c4838e8f1d06018c73c8e91067a3aa418d81590cd23c2426a8ea282b3089c32188ed11ca07cc14381590a7e3a6a748c3e7044e1f0c2c7838b0b0a15fc0df903324a210bc2638631239e3a4c2448ea09d07089c4838e8f0c861f043df8e8311da239493788991d520c5cb994e83844e241c747807b0c2e190c74d853f1d063aa44758669085e3c248ee8ea29d0751ec81949078c2e190c1138069086623ac754890725521e5c7524907886601a4977479988ae089c33282390f32017c961843b0c821e8c741866e8f4710ec02f92ee8f33) (ReplayFast.packedGroup 6 0x9f2264c7ef0c12180c4a885bf0e16132449d81b692a3180c304870b09920fa41f384d90f7a0a9c7a591b50b4a23f449d81b0899300142f184c9000a089c4a8842f12c6141c4c5879909c61b841f383e90bb2235c8ca8aff0b66500c3e983ab0772270cb0b8561029629024c5c00507ce0f942d491b50f5e3a347c08e8692a3089c3cc84c909c625442838a8d0bb216a446b91b502ee262a4a8c4fb09921b844a888fd037125463cc895109c6291a053c0a72e41262e1f383e9151e500c4d6495193161ef455240058c6a06e431a800512a2132447e87ee948f29b4a718afe92a318d440ac3eb0f311fde1f483e50b56030c25b40058c6a1e6437086090c060fac38586350f3224ec1f580050fee2a3c5448951135a0efc40a493b87ce0fa42e580e709b120562d983e907ca48bc49285990d422a34b898a788b5f205455043eba6560fac2e781b90b9a23f453643eb87d62e2c9958a470b2a0f2c2e687bf158a1f74b738a81102a2afc0d5818b019e16bc471893b100a0f5c0af8ad382c241f249dc8dd104224ea55fcb8b26562b1400287bf0b9a5b9c5408815148e1f741f58595004e007409881550f0653cca7c86e10b5e235c46e88e310d6230c40088050e321c6c55f8ad2958b4cac5c587af159a291c2ca83eb0b5e237441096e70b9e158456287d7026210bc3df85cd150223f447188051002235c461886b0dc2205438c871b15a6418455fc5b10c260f5c55f850b296214bc0f08a09075e56541484ac58f7e4cac2e68a8111fa0f2c1f383e50356033c40a961708ca01fc49dc0f912dd2056275881487d72e2c49d855d0fba0fac54684f10bb2236441c8ea50ef2462a1f5c7e1265624ec2ae85cd12a20fac1f387810aae1f743d785cf0f7e173454080152482141c5628a8c9bb30d4ca694b8b8fc24cac2e685cf037223f45784aeba222466ca184ae586aa4fa24c5c595131605d48da4aa1954213b44b445af8b5e176256ac59b0b2e263a566c79f29f125464a8896909e62a224a8c4f709e22542429c85309d62e2a562c3e707ca2b148088433159710ec8004ac587ce0f948a98d0b22d522be2e988af11b9201e4039110956704dc1324aaf89360f4a523c177148d2a962cc8aa4952f046ca9e4a8182ea16ac8da498b8b3616644c54a5d8f521182523c7bf2c4d28e639987c88f331e643f38ae48d1716a43454a3382d620c444283d2922b24546ec8ffc943b444409b93d0942704ac0c949b98ed24dca4c9c12b0f211e663cc8a5d069e2974509899307ae22048cc8a4715d61fbc1d988fd0b96170c4dc94951595284e52e8ae5072a284c51c8a4715d60ecc50e8a32948f1f745724a3982fa583250ec34d069e28e450e82d31309284e52e8395068e284c1a98a39075a28ce1e7888310722a02509ca5d143a2acc2cf968c93e31b24a5f49cb869a41224d8c3a7032526163b1893587420c3a499c2d3078a58ea48acfed0876110489a490b8b96164a47ec7bd02ea16b48da48979192176240ac4f712a91de608c8abe8eb70ef444a47578766524a371c3c529711ade27685d68d1b0464a09468b87d20f949f546358d161a1c31a468b800a1fa4546463587ce0f9431a86478a02118231ac005148e179c00283e707d216fc74184d90dc2033c31a81750b4e06b432389ad151e0ec48cb4635800a0f9c1f485bf09b226141ca80cf1d061b8400e8015011a06bc0ce94a713e218d41d78837107221ac441829505260f3c11f81ed068e0d3c4e5954f142518d600286348c5718ac88a45df8b7a153a28bc81501ad103e295902e824f469c91c4005802a10bc00e808d07ca0f9c00286b70f3a1e9c20781270bbe10d48ba91730c3e1d0434590f7041e145c86a468b87ce45cc3a092e702c22164849890d0d160b843ac468b804e005409545df87ca0f9c00286b70f3a1e9c0938027003a00548aa916722ca177c868820f21e623440b085270a564244858815502a20f0c90d812a8bbf0f941f380050d6e1e748b387a722ca1d0428b81268a53203428e45178062496c31082e710a210a647e8758881f0f941f380050f621ada093c00507ce0f9489e84352271001675d80050e6e049a1fcc5c50b250f6e01f83f8824f0f9c1f28428800b0f9c1f2800525a21e9c80c4005800a180c1f3801d07ca4b4480c812707b60c5c3ce87b1136240843b9831b158a3f9c83091ea87b7049c51983e507ce4b4480c879d07ca0f9c968901906aa3fec0938ec1203e187c002900b0822103c810874107b61f2c3bc89151236243442f875b24de0b9c7f3820f1fc50f6e1f283e720160014810901f0e82049c760861f081e3aec75a85df219e145c4998ab9158a1fbc1ed83e907d616a43ab8593121613243f986e32039145e2178ebb0bbe141a093c127203e3b0428c8fd707ca0f9c9689019000a402c75d84e30bbe1ec43ce90210a5614a428b92332c62236a28bd021004e00545758773147204ac7f8821504421066b91921a824f3b0480f8519085e0f941f38ebb1d6a177c86785071fae009c00a85c9236a16ac09340059d820f941f390cf1d6a407c7638aaf07de2a5c00285c9236a16a456940059d82145c1f785df1596165c566893507ca0f9c96890190c3e3aec271900b1d2a3a641ed8ad50b661e74919902111ae2374325874111522004002868d0d161c5a002c8911156)) (q (ReplayFast.packedGroup 6 0x233c3de8a8a80b3233c0e887bd0f7e1db4716403da49e0f42000c9450f6200f4467830100020bfc3de87bf1c5a190c01987b70cda23b447888e5255e12fc37682451f523c8c73a803103a6233402c8397272907460008301119e1ec44a2803d006607447918f390c3201740fb41d180020c044678033064601740f781d10f423c9a191c94505ff1ecc79941ef8c7a00cc02e889911ca23b49d681d10f563c920e8c61903ed000600288d50602233c3d88945007a0d1c01987b71d023a4c73f8ea31cfa39cc0de86430e261864253945711de23b474791d7109a239447d893d1cf201dc0e880a1012a0fa4003800100ca074c4668e7b072e09548198ea903de07cc14582ff050e4a1c164814b0e6610b475086052c724d540268e8885ff1edc3df8db11b321f3437683d1112222043a1887683df0e5c00381bd03de0c8c166868905fe1bc2344c68f0d124e4a1f4c0331cfa190c25388ef109a074403b88ed11ca186491182870f424a1c75492b9033a39ea0e8c0331cfa1f0c2c7857f0f7a39dc01b81d1119a3a8412a873307d21b5a46ac301119e1ec44a2803d11aa08a40198f291e923c447aa8ec503ea186449ec28d00c6488a46ac22900d600cc7948f491e22190c0fa84a7011a23bc023804123ae3d148d58eae86031ec418048cf8f620c049ab87b3129d016eb508882807b4d5c2c2858b0e521ecc3d587a1045224f415384d5007a153416488d504aa016c4678fb30066163c2c2857f0b1625444b488ef11da213492293371e2a00c492149518066186430a8f24919f3a3c7548e7f119e39ea49ec58f0b0a136401987c30f7e1964385828712a224f44ad8ea91cfa39e473f863f0c32018c78d495b92b61864018896911da258c47284bf1e6125a6b68866d0c7e3cf24b1c8ed11e2239495784bf00b23b0a4adc0331e163c9479384bf24ba4eb249ec0331e423e9479a8fc31d9a19340318e9f01de24f24a8cfb3129f08a44a4ce9b08863e824a2c21126ad00f601e8fa51d3e10e47cb49418f66154249ed2611c2524e6038930691fb18cc0f447f7808e49022d7c34f15d5060608c8180863b1bf418e44b589ee48d2245c005050209f404a91ee891310949ff43eb87020dcc18543e98db618bc25b43e780224a921f2c3e507ce4144244904a87cf123c248915887cb45e482c848b22c506461c88566804f06ec311803f2789008e1d994d6803b1ea440b4005800a12d200ac4f72e2900160028a6d07d6253c4a8898111fa1f9c53284f70bb2235c8cc85c30b9626a2002c951000a00543de83eb12ea267c0ba85ad074e1f9c57b84f70bb223644718863100a46241eb8a43068e0d3c51487632aaa0b4c350937f13d20e4ca6b83ab2c9d005600283eb15fd0016002896f12a224e43f389690f7a05d41d985b3002a176446b88e3232a20149de918907ae535c4a08949069e24f48708944802b0f9449e839312b6165c2b34005876616cc00280150726535c2b388890b2e23042ec84f703221f9c55c401593c225444bd88fd0fce276c27b8a79076646642e185cb13a252544d040058766254400a8027003a0f9c471880507aa0e441eb83472312091c002802305824724507876303ae46e440b92e906210f9ea5085d90b2e263c1f2c4e30fce1fdc2d7402792a228244ce802711122304a5085d9148e2a92013c00523124724520401d92a225f42d987cb0fce23f450184f70bb2235c8ca85cb07d2268a00ac3b30b660f9400e8015112a159c37583910fce287a00ac027002a2b544c98a9287cb25444cb801d83220ecc1f3801d002a0f94a50889511ae1bac8cc8af12a0e270c4b1808d151a1a0c1638306932f16cc3f38763102e16bc2ec88d723324654a8393bd132e29344de49f989ee17624e2d32111b126a653a89a910fa29524d1c9c5277a268a1f4d19907ce0fa450683bf280652542e189f895131b5413f4a81877e5044a4a4a7991ae1762526c5cb11f9291e27187f693eb16cc9de49ef89ee262e1de9612908304d442046b78b661ada4b1c00507ce0fa42e5850309ad2556a0685d2925b0e6cb0d487d877e52523ccc3bd10f91de612d911e8c9f00cc78e46038712180a31ac43708863ffa002c005096b1e642f28634800b12d400285990c9e2932002c005131616cc4b185d68c9f00144c584b50dc22a4ca7140058dc2262c3278005096a255437f8941077a166444a464f931616cc3bc84b5000a1b841f383e909da1bfc4fa83bd0fa624b4497893110da211c40295070c9e172c26c80cf2c5e29324d6c5ad1425262e00287790fc212d455587250e521c843f083e707ca26b45478465131601fc1f2911f221a176424888dd104203ec4ba49ad87ce0f94272911d221a10cc889498b89da25d24b1c0050dc2235c8ca89628ef31c9c002468b877248ba25ac00507d20f9425a898b0e425c2a25ac005096a1c9c34544b5896a00143f086e115fe16cc4ce859b245e175c1ac88d910721de40c1498b89fe001225ac00507d20f94271868b131612d400287e115fe165400286e10dfe1d6c504498b89c60f941f480050d161a843658951133a16ac25b80a10fc22bfc4f086ff141229b41d993f292c71f4c1d983bd0dfe27ba4a8c5cf262d13261d894d6800b00142f284c8902b0ebc1ea44c9902a132249dc6a10c13548c2ec44c9800a179426446038066) (q (ReplayFast.packedGroup 6 0xebc2e58187134637340d583790bb2238c40296af07ae374c6ab83471309268e3f48dd29343542426d899f82621b84ab7499da81a03e24cbc55d254504be3b4812e932716c4483498f8a22050c2a8478f803e006442c478b8f1e1e2c0f949818b6a3fda4bec0ab2a8e506a4bac5ad0f7a05d451d8dbf0b2e11d44bd8cb7072625d4444929f1182314448385d90b9616c427184f30b26371c6d68511083623ec30a946c92f711d41d385ad0da6205c06194e92812474a4bad4d707661f746ea496f8b2e36fa4b4c41b1fe5258e406851e92b70eccb5740df848e02dc06f93dc92a30fbc24947a58f4a586a02ec7050e0207ca018c03100ba517444c427784d609dc1c6494fa1be4a8a191c5ff06a60b4c30085f706452516a8693fa927b045c1a7950d02fd2466349865903e5241e2cb85d491fb16ec47748fb87fa02fc25b48ef877e46648ca94590fa6033c370948a91cb142c2d8852e8ecf0e143de837700660c2c3b348d58b9211ec38084dc919f01349a4840b0c661f22002c00523412246002949e90b30014b8646af800a1aba405c0052c111f6600295168f9b0014b6e47b7800a55023c6c005214d1e1e002878c8edb0014b554743800a4e1237bc00522111bc60028adc8d7300149d5468f800a5322344c005204919a6002954c8c9f00149994615800a54d2307c005279517ae00295248aff0014a8a453d800a4d0a25fc0052a55129e00295a088770014a2443e9800a1ae2191c00529a90c8600294348637001437b4301800a1e1a17fc005283d0a16002942c84e7001493941f3800a183a014c005005106a61a9921a80d301e40d4833723d100b631f86150cd100060f98069005a1994000803306ee16141bf857f050a08dc2f281b7035601b495e8272850b000401681f30cca00cc142823685d301249bc428580d601a41bb857f262a09ce1399307032507ce1428001005a01a43de81f30b1e16143df81ef1d221ca426b428580d21794142806f0b1e16142bf858b260e4c548fa81b8850b00040168665006608ea139c5e5037109c6023840483e71984493807d070a0dfc9d2853d067e245c9d294a70cca00cc2c785850afe1ef43df858b0ab607cc11d9315011a01048fa81b083e70b143f740fd87660c849e1406984e207cc034802d000200cc78e8f630c3203f47c9929b11de213491c8ee326f63ee492d803104e503f60198f1d000209c40f9806903820ddc3de838503d218cc18680fd1ae109c60f98069038200b40008f631efe0a140f4827111de0ba48198eff02be09ca174c0331e3a1864a228fba84e300cc78e803f0c321ef48eb884d26ee51a40e9827101f90a160198f1d007e18643e087bd1f264da494d82e101fa23bc8eb884d26ee51a43b382718c5a3ed491f86ad1e9a3e8439d8e2883e701a401681f31efe110413941f3800200b40348f6303e6070414281e90c5e3ed413880331e3a252474d84c500623edc92d863d240650aa142cf930cca09c495d41f383e609ce74d827184263d320f9c1c1087611047dc8f9311fa3dfa034c02d0cca0004019823700d207cc035931526c615fc2c7858b0b0a47d43f681b883e701a40f985850e761ca47fa41f3800200cc0168665046501a67a6802d000201a43278271257a3d8c7998ee32472212c47281f306361e5c7dd41f39e66190c1bf838521a622640f98f9300c60a1c819972f1d9509c632787c30f7a1efc7b18f331dfe17ac42c91d7109a48e4771937b1efe00fca3482552a963ed491f827280d300cc78e8001005a01a433280fd0f6a40cc7c993690fee3dfa034c001005a254403482711ec63cccb778efe84e31ef43df81ef24564df2034c00106fe0e1419d802d12a219943e085850f7a1efc2c5854f0fde1ed43ca85f70cae01a4142973680d35c9c33688ed11ca3ccc1388069120e1f647db42719ebe17ac77d40fd9ec60b9c7dc402d805a09c411680fc82b335ec65586ad1b2503f60168159005a1ebc0198f1d005a09c4000821501fa0ba43ce8fbb0f3a3ee41c2837f067a00cc1bb830d1ec63ccc173831b1aa50ba63d3802c81fb09c43de87bf01fa00b413880010caa1e9c10a87c30f821e7433e926d1246149c7b18fb91f76234479940fd83de03f2139c1ef1f4109c601687af1e9909be3e187bd0c4a1b52053c34d2af9017e019805f1e263c941748ed080bf495c17382eb1db500b67a7800104e200b40198236805b3a7c137802d124e14fc7d9402d9eca3a7c016803306ee0e1402f80a726f60c3490b40a7945a3d9202fcf65020628b2016ce9f1f2e017c7c180a702c23b9401692d31d7d00b60198f210f7a1efc01681ef1f4900b68fd880b005909c60008271042600cc7908f651e6a49040088043008e3b947c1936b1096239413995c705fe3f0c937806900c63e5c76689191f650bfe2a08fb284e73cd41bf8385062e0cf486990331f2d09c60198f2100023d941bb83851e0209c4170830d06164dec7c182130c4600fc79a806503a6212c472926f0f2e3f0a138c0331e4200047b2827105ca3b94021969f011909c600082131e023d941bf87bd070a0cec79a83191ab107be39d827083a3023402cc043032500069ab8273060200043d58950800300043d087b31f7500061808945119e0bfc00088ef2da100060e880590602251417f8643037a2134000889083a3) (ReplayFast.packedGroup 6 0xf1c81690371d663ac4a558a3513f60c7c02d43298fd21664276832901f6208444388dd03721fa453c83ab036e0f0c1e5897729ae5bec5384977939246244e3432989da16643f48977015e29e40db89c907860f2c57b920d13c906164c3811100fe1fa44e6818512ee29e41d58a49036e0e4c1e18a2f069a28ca0c2c9cd0fd22a640d3822900fe182c2fe83290db22a7c07d881d107206142d683a72aaa26b2194c7e903820b140dc8a49036e27cc53c839307860ebc0cf83cb145e2a9c1a6902d206e52ac192831f065222024c3c9b1144d061654c8987139a166c0c24a278fd206e250ac39928fd282e2ac94bc929f106c4a74a01872229d24bbcad512ed24f61ca893c93ef182c30282870e1617f430687e914b22b6451a8ae7013a1bac50c839106920f544408887232a20048818ac713ee1c6435087c90f521eac8a449f789c613d42778a832bf22a624f5ca790756182c30282870e1627dc50089eb15e616cc50585cb03463a32505ca7907863a4451d4a0194c229c427b961293ef165c5278ab513d716b41d784f713d6158c2cb8ac113ea4e9c49886a1100a55541ea8391142927ae27b8a79075e584c4f58a2712eb0e444ba49eb837e1d8c1ab9722927f0f0c1e38a0113f6282c4f5893f13ee16cc27b8e918bae3a3e4718805231127de2cb89f69d1b138c97d8a9f89da13dc54f4a6581aa2992744c6eb2add39de0e281bf073a0c2a546c39d06a62a324ccc999072a27742cd8abb14420bdc41c88d9123a2b3c73b96649d0f57cca7c49dd95c203f607e89991cee0e544ee83d49cef0ec41d983ad137e2bec73b8a3c95ab02ac05689cc93bb220c41c961d15751f561a894da81fb1f8c17a87d5068e2a341ce8afb159e27742db834d147a2b543b480fc8fab0bd430281c10c1a071474387690f2a0d4c546836f06762bec012801b02a20bd4546839d159e16dc4ee899905ea0ecc546839d06de070400981c300423a240629037295606744409027232a1f54370828d057e2812744c0ab12d53a1e17a8ad513322b3c57d83b3072a0f4c4409195243228f256ac1c106a62b541a04e83a65a106c0004e7f910246648ca8e7e9d030d5c17a4d5382ee354a3d2c3950f4939fea2c942127c1255e44488c1120e255a73ec8fd110139ee2068e79826214ba73bc3c3038207140a58f94934b0ec41d689a498a30a348744af182363b52508c5b30fa509663dc823f0dd652620d3ca550c1618142fe81c10026006c0df835705ea06e40db8259142229a453c83a70b5a1f9c3ee87b1034e068c1e387c90db21c2c11a84752bce114426e4a1186ae1eb45088013004a293c095811b2109096652a87ab1cee29541ab82f5036e06e41aa8f4b068e39e473d8d53031a055c5108a3d0c1617f40df83ad059a27747a0888104b21f8436b425995e231441758f0f1e1a40c412c90c69cf729541ab82f51cf22b8457d8e7914aa0d5c0ab834707660f4c44488c10b66241c55d4e799cee29541ab82f5036e06e430586050bfa29e41d385ad0fce1f740d381a3078e1f240c9870b0db2129425684dc9cef29541ab8013004a04aa73ac1a305f939ce50785149c270e7cae54dad833a053a6a9c7bf0796470a578caf12265314683f902904b6421a5e7ca7903712e2e055893c95ff0dbc0c949b18b5a26c257bc9c9069a271a4d6c013004a26b2578d04304b6432a56ec6d505052b560e0801b004a07140a8965902a92b1626192fe95730d241eb4aab82fa06ba52ac1c10026006c0df95612c410bd617a87e915750bd63f48aab035e0bd41e181c1038a288452a899907324d14098835506750bd63f48aab14d2288452a8999147a0e6417a961c95571fa40d68aab157229a255fc3552a592ae64df896b15721f8c57d4ab98b760ec41a783910382070cb57957d13c2220451e8a050782564a555c7e914412a96042816a92ef25dc05789869543428c86a4a93937e0f1c5024a8f87325992546c013004a07140df95da93e30b0c4f84a7982ea1ef41d391c294eb16ec4f04a6dab262202532d53907ad2956510834f14d129361b7833a948f02bc0568bce948701cc03d891e94835c245a14a2d945a3f74856816120f528b65168fd502be422a516c15d02b63fe2514c2bb08760ad250fc95501f10ade04e8b8e818f0aec15b85ea802f005c00680c6941f170c20d946c941b51540cc4a0985a64f1a501c5a1015a44ea4f4c6d329cd27861d8953b1fed276e2da89d187ae26f624d890692df25bc5ba49a391025aba4b7c96f1ba525d6a8183d492df26f4628896f111223046d189a31b9a176427689751b7125be4b785ad074e064c3de85cb1b4605d451d83d7068e0d3c6ab812302421d8c3ee95550c2a37541d994d7196e1af40eb937f0d9e549cb9182d7279e06ac0f9807900da270e33b8236937b268c960496f934625bc0db49a989e617624b7c96f16ea063c05089a31b9a368c2ec88dd11c6208440280fb07ae01fc0428347069e36b46ab86871352535c65b94c51ba609d4aaa49a99b460ecc6ea87dd1ba525be4d481a1033a2dd40c3818f134637346d18175147625bc27684f31b7236b43c880bf017211d4a368cb705fe59541c98dc7021616c42c985670f7e0ecc6ea49a996ea268c6e68da3135213b46dc89751ba526a65ba80a1134637344d480cf281d26a66d194a71a2a)))) (q (q (ReplayFast.packedGroup 6 0xf8c43d480b89fa3f823dbc6bb00c901de03b89228b4b16943e4478d808e117486d478b85823f623c3c75f00c9016e01f805a8d6f166435b476d893211b4270474989fa1b7a15bc2b71add1d0e1bc91c48def479455746f18b7e13f444746b98d26594a357c2eb121e074a009c01317d91a3e0098a988d13004c48c405d80260172334c0130f150c8e00983228917004c245400580260012327c0131121115e00984568c2b004c357460d8026202a305c0130e91181600987b68bfb004c47445eb80261e32253c0130f0d0fa6009876c8793004c3a1432180261bda18fc0130de10c7600986b88637004c347430380261a22180c0130cd10bfe009864e85eb004c30a42a5802617aa142c013094d07ce00983e8838b004c19041c380260c6a0e0c013060106fe00982fe834f004c1424065802607ca014c0130051016e95886231125009603292de8027004c01281b88027009400981a7038606fc1d1827b018629540db83571aa6071402d89b512be254c4b289711296250c2cc84eb0381071600981a7037e070c1d1827b004a06dc6a98a55018607140128ae0838b0d5c551896b15f629a451084ed0b3207061c8971a804b1fa417a80250026069c0e09490804b004c0d3860b0bfa070c01281bf05ea3a048c98e77263246e20dac78129f103f61de91a2804348dc8cd9188803708fcb1b401380360b14009401b8606006c2e787ef0606004c00d896b15da173c07e87bf07920c7c01081b481fb29a414396e501fa26fc54981c515f600860738020838b07040e185b307660f5444080e7232a4f2415f40fdadca13dcaff8597157500860e081c3079257da00dc01b06062b8200dc013060607143f182f514d22bec4cc89bf00365b941ab9571014e28f200dc2c100270c0c18e80130fde0c0c4ab80fd13b9004e4d68957060603f400d801313d9006e4ab8a2a802726b4009801b0042354a00dc30312ae26b407e894b134e03541818013063a255c4d680fd134e18342fe860b0c0a59f44a58a610f7e006c012814f035e0c7c09a85e7054a4174277948b149103f607e89a512d628144df8a3d01aa462409a953e935b004c0db8d53074606e24abc9ad12ae06e24d6c013063a05d41d189ad12ae0c0c3f749ad8f7e0f148e14957863a004c17a83531cee182c30287e30e160c0c2fe860d151a06b40c3967d12ae522c36a431f82ea0e8c8e1431d858e004a010c39d05e9004e18e932b060625ac164860d0bfa182c302831d2cfa004c0108729063e032453a89fb013a3a644d64a758c1a17f430586052cfa522a18fc2c9063a0c0c18f87e5140a29a44df8afb2dca29d218ec31d13bb0c0c534431d863a0c0c4cc40fd835a03f24ccc9dd035a2b8218ec5cf06060b2439c873b0e661ca40d981c1002606fc010831f0b9603140c780c9063a4ff40c69329117a068c8e180010836113411b805506aa288457d8acf147628f218fc303036e2b8416487e10e761ccc394830314d25b944b58afb063e2a8c2cc84ed2e350c7e2fe92b3097222f42d58555063e266274cc6fd2af13a4e2df9716928f46548cc85bb128e0662748c39d26453a36098965a863b13fc99484750b9605dc012860d0f7e0c7437e92f12bc214524abc1c3037e0e8c1414947a76e52b2181c05b0606252c3f4895f036e0f0c1e5894712e20d342d9895707ad39fe1e389cc9ca3076cb114d0b8b521f225f6c0e101b600a43c6969a979f1a0c1628af7847201141194af3866e0ccc1c64ae781fe01840054ad985b24f9256ac6070db12b1e3bf82db067d2b062bd841b24a6247c46f854e956b0b0c8e04aaf874e3942553c011001a055254fc7270fdd2a663c694a69507106c9864a79819e04c4a844a71872a159a52cd08d02b63fea3bcc77920751d0e1a98742863b05dc18e47678f821d9a13bc03304ed23ee2d588fa8b5f0e442d741818b3e0602527c43d1a1528ee1a5955894731c7c8e5498f8b8e263a3c7c0110f1d24ce1a98932897f0dec25f4a3592de2fb2301c3770c0507a60e081e8945f1afca7b4a2780663bba50cc0331e4112ae0c784ab019507c61d69678837b06f40f84669817a19a21c3c7b929310bce1c382f294030eeca7e474387821d0a18ec4ff06391ae62e186b893ef0ebc9f946c1ade61b02357c68f0d5d0e0e1c1953685f70e4417d49f3872259c23c3c3c50f0d27c6312969c93d70d6c835460f8c0a183a253c353094d0ede1db95ba897f0e2425f49e5832a4caa4e9caaf0ba926d61d289b4939b1ef4b4549c987920e324e3ce7f286109061a482cd048126d6364941886530e944f8405b8fd21ef402d83a5065206cc8e1493f8b664e9a194c7e9037206141e383c303460eac3f38329136a1fa44f5893f13d926d63f387e9146a0ca4573809d143229641c889fb06920f3c440919524322b1c02d83a50c16181438589f70afa16a4b3149ad943229645738a011369261e2cc8977872212d2194c05b074a354c0c2405b8fce016a18fc0550139016e009802100b6031418f8a7880b71fa45e7805b063f06141e382c9034d0c0e3f48bce80b73b5c02d81858fd206da02dc05b034e07040df8a2714f20e9c4d883c705921ce411b8185060626b20c2c3a70b5a28e202dc1a70fd20704009802500fe08a44c38185065202744e98a19024a02bc53c83ab14b206dc1a783c3033e) (q (ReplayFast.packedGroup 6 0x29ca406c7e7088a1f745748af509d62b0c2cc83dd07c60f8445784930d422abc3a8851b101a1762457c8ad12b9229e22281b8914b11144508ab10b3a2a6a450c5970b322a423efc98120c2281a227c1f9128d05be1f183e102de4d2a17cc2f9089e26321b4c3e307c217541b488d706c20d7c454444f85f2113c3ef88a114a204c409d88a512b228c45488abd0786229c3f38ab6914f00541a3834f2672038c06e8a1713ae1d8c42c48a58b620f8c1ef85990baa235c47188c3100a41b43b48a51146222941e18a1729c24dca452c391069e0da2450c2f90fbe04dc4d9436987c60f844e9836706d24d2a24ac3dd07c2166427684948fbf0be4528844f07be0f8c2d8852f0ffe236c2ec82f911422af43ef895909ee2ada450c44f0b620f7c1f1852f0ffe236c2ea859905f2232c4028ac315222af41d996af142e1d8c40b845ba9ae273a227c2f9088a2ac217cc445114a0be44c8844f15c621ec22d807f0b6e11141ee83e307be23ac52d896114360ecc1c8834f010a046c542868707a6220444188c3101214bc2968521026204ec3b48751146e1f9c40b835515ca1874164823a90f70e9c2d688cf13620144a3b840b0c5e2aba227c2f9114a113c22dc44511d6296c50d83b30722046c1a78a32889f111417c8991114a113c2ca859d1536116c4b0811b013a286a22dc07f088a0f7452d8961010a02745428a1b08ea1a1c27d834f096e11ac0c387b32111113e293844507ba0f7c22d8f7b1ede15844b0809d1436046c76e844f030e3dd407888a688b716dc3dc83dd07c6228443d88bb12a50be645285b70a4e11141ee83df0b2e22bc17c8f7b1ede158422989571d090be645288af0b2e16dc293844507be116c2b08f8f05f2255c74a445b914a22bc2cb85b707be116c4abc5d507ba0f8c1ef88d711b2230c404852f12a7056c28e445b92a63e3c22d8e8a92a711242268e9485f301c417c855492070d4c44748af8b2e16dc3dc83e307c24d2a453c44507ba0f7c75c8ebd12063ada24ac8af0929229645288a6920711242b048eb888a02744b048a7888a0f741f183df15c62bf42d88597120e235c46c88c3101214bc28e81310276046c51f8933144522961ee83e307be22942d885970fba229c28e8a73120e235c47188c3100a14bc0ae83d6914f202492548a5888a1f7457448a187c60f843dc85b7115111162f28444913f4c1c98a89b09093109c0464445888a21243f68a62909311144248a45129a13d42f38445129a21244b38a4490f70f8c1ef887a913b046c4cd44458fda229c4758971113a227c2228849135e26ac27e84f512cd227e44f87e30fd22bf42dd95d511fa008444084c9147e281c97b89de913b25c4424889d1356254c2ad8a7e913b23ac4b888a709ea02144ca881f113a229445080a12332209448180f9019e255ca32948b0d4253aa4abc445135e156c1d8895692e311144bc8a91134e25c244fc445109229dc04284f50bce227a4bcc8a711d617944bf84f512f125fe42487e9151525e627e884912cf021444fc3dd07be227a4b2c2c92d991d2623a85a302ee16fca5380e729161d243838feb0a8a24de000859291d71fa44b648a78fd22bba222c7e30889227e8079169245645622bbd0cd271a572a222c445114e21241ee83e307c206b42bb8989126e16744c188eb09d2265444f88ad1012124c24a851b0a3a1a8405787510222046c4bc94df12fd15de4248a7b035a27b44c6444592ca0ecc3dc88a70fda2adc4dd85bb07ba16741f183e102de22a445d851d113a212454383df0aee056c4b384e9088927b6475895892cb229c4b249dd875e2a3a475c4e911d526561ee83df010a11124c4c989132926962028403001a0be24cdc085146524de4d289369313269c55b4983934e260a40fc08507ba0f7c07d84451142207a453c7e913ba26242dd87b9076205bc1f183e113da266c2d08395114d27b64248a8b09ce27b44fd85e50bce48ac4b68085201d27ee1ef85e50bce45a24f6c9dd10922a2c27387cb07ba0f7c4f6910b03de454a4f6c98907ba212454584e712da06544f68085241e40024f6c07110920234240870d0082010cae583a30bca179c36d83e493bb1fa43f18afc937f1d4455749538b72254a4c4c7e913ba26244df49dd8fd227024c4c7e9131126b61d98a8e931326b44b648a7914e22241ea4971835a262217dc13b05f5212642489710fd227044dfc1ad133525c63f48970936b08ac114846a92e325c41ca87e315fa0ecc1ea88831072587455e49ad89de23aa4d3c3dd07c621524d2c3dd07c6256442ac59f02322154b0e49a185a656fa4ccc41b1fe65274a84850f0a221c94b5d831b07fe0bd243dc87b118a14ba4b8c7e914d523ae1ee83e12aee16844754957a92a2a52424c7e912ad15de0b783e307c215dc424819892af1f8c57e85bb12ae2b44535895392a644424abc5e70fc62bf42f285bb077e066e4ab80cf03363df44238769125e5814280841b12d74c24af0495390861ffc4a949658fda2bd24afc7812545255e20d89a092a70f8c1ef81370a5d252e0fc835507825b0414c82be8a4314842b285249287061cb5a812a926b0a940d54919819e49aa487c09d176d23a6169835111fe4ed4014403d87661ee411f83930079224e123837105b209f455a804b00512246b708e40911f0b4c49a487b87c2) (ReplayFast.packedGroup 6 0xe0018ae6804f000c01341bd800606f2353c0030d4d002e001800a9157000c45545f5800617d23f9c0030fe51fe600187f8937709242f549b7810a57424d9d465277247ca4d7c75f0eca0c6a4d5c0852d4d269e1ab830c8c7f000c4d387410e3618fc8c893ac934f0214b1a4991a37a51623c3c1ad07131e1c73042f387864ce417985eb0b1e0e24b0346b1869a53321dac34d00290cae1d78d4285ab0ed419540c78586091c1d183c702ee1ac47e8960f03860aec06381212aa60b542c596ec9307275c1cf82d306a64eec2f7878f0c0a0a94abf4981818656323c3c1b9036e04746ff87871cca260473489832a361c24acb94a729e633a4afa8e3b0db6372450086ad015e272a4c1c1b7023a06e46ff87871cca26047348d41075e260c4c4899085e717ac179899588fa581a4c8c3cb02ee46241eb96af1b920d1c6c48e910f064dcc169824911fe17aa4c1cdff1a820ebc08e81b703721e1c732898d19d1260627b89831a820f1c073899119d22604a7186e123cd26461d9898da9ae262644488c113f1260e4c589818b2e393a3c3cdff0f0e1f84734497f875e08fca6594aa92cf1664b8e47878f0e259c6744787876616cc0bb83a32db638ec27685990d6e48d446b88e3072246544028d89278646241eb87691b920d1c1e182d32ac6486c9bf956504021e1a4b3c3b30b66535c44488c112cd25e67008d2113de37f24b9c4f709da38e24b8c96d09ee339a4b6cceb1926262c673496b98fa3504aea8e6492cf241c727496183e6224a416c5a9102e11d436985930e8a55b495986332416004428a411d823a1f745d8411d823a2ecc2d9882c92b346549e4948a823b0474416494795e60afa475c3b3231e4ef2450c3c723c104764508b27023a2ec44a388eb167a25845c08baf076605dc4bd8b990b3213aca7196130dc22d3c1e38247294e039c4e682bf06670ccc084895891d72ec447589618fba2eca475cb8107660e4c1ea8889118223aa4aec3af246904765d887dd1766251c5d79505162204745cc84eb17020e54b8d495980f2055208ecbb317622c442d48959167a1b4c5c08395076655545d18b61023a2e424acc8a1164e172c5d98947175e5414588839b17020ecca6b971b1102138c8ca93bd0fa62d3c37080e725f5255e36485cb02ee205c2d48ed708ea13fcb89923b0c66030418d86152616107445e495387ee4ce24a6c6811245251e3f38bb091d7241c5d148a985a60d44ab848a7848e0b044f448a5885a006428a48a193ca20b65d687e91761203e40794f88007000c0be88a6903f0e54a39480f89aa481a3efc62900b9189e3c2877d00c917ce12685ea8be31b3c3e44529883611d427d95de813302640144521910246541b4451b8a2200a224ac5c702ea13ec23a8a0f0b2623ec28882f488b716dca6644458b8e06fc0d543e3819e54221f0ce87240d0f7ea6b844f11010f762c194c286d3106c3e987d10dc21da44b54009874e0024a04895313610d9e05c80bf00510be63138625155d05be2d5847509f6283c47d95e100e600a402e8095244904feb56846107f60c6a043c23f01f9000e17c8003088a1f7c2d987b907c60f84556859726960d9c1af856714a5000e3ef8445000629ac1d985b30f722af41f183e10b2e241c9a588e306be5392001c7df088a16cc45382f907be044422d80030a4225644bd8528801301449bd93b9155d001e3d48aae800704442d987b907ba0f8c1f08003000e16642e888d711b222a445684930d422abca3b87a91ef5000e08885b30006001e2908a908007166427684e50b661ee40b785f30012001c00185f10baa1d5c1b488db069a20c43bd891b101e20b4043813f02c9116e1ef81110fbe11142d9852114a10f7e45387df088a16cc4d880a10fce0f7c53184951496253427b881f281e251c52243df914e11143ef88a10f220ecc4d885ad0f7a16cc3dc817507ba0f8c1f088a50baa4d2c46c88e3101220141ef8aaf0ea2146c22d43df87ba0f7c25984a51ef614e47b748a18fbe111445385b30f720f741f183df07c2228443d934b06d23dec7b78edd0a7e057477b48a58b2e229224ac495129922964ac88a50f2214a64e78393076616cc1ea88811112465446087d30bb21b8427184f32bf229ea290c3dd07c6165c2948906888b1f7c45382f9088a2b242908957088a1f9c56d834711d6286c3b18a5b069a28dc16995bf26fe26dc4ea85bb2ae213244fe9471110123ae222834f14b514862228521036d233e97888ce8a43111452d8521022211141ee83e30766255c4758a1b15625abc4408883110a465440488310fce14740b38adb0ac604c49de94a713f9255e2228ae28a43111452d83b311d6286c4b08ae313621114558811b07220f74b57899b11062a14404855d0a4242443a88953a6922aba465d32d0aad20361e587932b791f7e45382f9101a232c535844515c62b443c087e115de25b44fc88d711c6466443588050fbe2704a7c86e120c2281cb3a80cf2936462451f47df888a1f7c5714947819e283a465c8a7101a2bf2457c51102860484913480d888a0f741f1880d0fba1f9c4578ae915522bd45618597128e1d4428d880911b2232a4a3c44515d2165c1ee83e3155e205c35089e7128e236447188631012201428e811113620284a6b83652cc1251e2228ae9119727e44b948af8fba))) (q (ReplayFast.packedGroup 6 0xa62517c597145d295616c89cc94a71da437093fe891357f40f287850df212220f2c1f30c2a19e40f2445180e21142528cd611abe4ffc20d840d1aba0fbca804a4b9b0216cc48388e3100a29268c48d58947b5b541c883b30b660d3c4e949bd8aba26f251bc5970b3231b2517c5991c69288e28395ec9437139491949ed8836119a4e0c04f050526f6281836893330bd40a48995837e09cc4ca498d96962e245c28b7f0b6627d4278922d246525e6281899892e717ec56a497189de4e9a4b6c019001a04aa4b3c6e10c11254e0ba8247128604144e64947803e04149c348f3ac7e4ca2459c9c127f521a61d3881701861b4c2f3940a90bb0284ac847f9a60e3f523f2c7f311d9015e3c387e900ad1bde3fc885c8dcf05c4167803c863f11d491d831e8d5728bc0324623840218521c3c3930acd015e02b87e70f0d0caea468028853302f401441cb8d56072c13041c98392072c4f340d98cca1e9c37b4057823a015c14c8dfb013a3614672839701b22e2c60840d9853237ec08e8057013a36141a783d7110a20c44408ce51cbe1e1c5118e6301b206dc3f2847509c613d471088fb0b5a05d404e8d850f7a172c2c98e4b02360cac69f94a701ce55fc08586df0d1e5952195c86b013a36141cb823f0dd6006c1c380cf01de37140b183c329fd03666fd811d0f0e06dc04e8d85072e16b40ba834f07ae221441888871002208444188ad10c622043de81950b96036471b8475065634fca5380e707ee392c557811b0d422a9438c8e210dc2477a195c5cb0b5a05d443587bd047e1bac00d8719070e033c3508dc5155e0f0c4a940d9815e1ab424b89ab01ee03ec4fb80a504c21c6438e86230102036437388f30cd90a660dc81b70532288c08e8057065613dc6738e670b660ecca6b89bd1c990cae02b829914460cac6738e672e3a165c726432b823a1e1c02b8299144621a419585ad02ea1ef42e594a708ea039c2c9810b07ee2abc35088b30b660ecc49286e12bce137403d84fb2dd522ce00a834f069a362c4c18dca865704743c388b306562632459cceb116616b40ba87bd0b96529c23a83f719ba165cb8d801507220d346528983196522ce4b6859719b921a64b9886919ce399c4b38e3890d321a41c9856d13da165c717486992e6335467585990d6e25c4b8d88d711c60f1c1c89195100a3294b9591890ed21f54659477fa40e1db6abf85ea8adb0e4c27b8599015e1ab43bf94b50ada1264459880510d21db23bfc39311b2238c43188050edb1ff41b294d6853306dc08e87871446015c661941d1bfa13dc700941517e625e43b68d630bb21ef40ba83a7072e286c6cf89471bce236c41883c70b5a0e9c0ba87bd0b96039ca538475026205046f88593023614540b3877f13960d1c14c96c0928f0f1c27b86ad0d6e236446e88631002039ca5387fd0e3208f43708946943713dc2ec834b11b620c4a5381311be2223e08d81668edb1e1c661811d09ee50545f985ad074e1ef43b195550d421db41a9826705a6223c2f7824d0c091db63c38cc3023a13dca0a8bf30b5a05d43de8d9f0772249437085cb01ce529c3b68475130f579c2c9810b2ca91db66618787023a379c5008599015e1adc4d888d9024222b4b2a876c92f325e42cb8df08ffb02bc35682628ad702147f842f18b361664601405783721e1c02b88a7036e0bc424dc3a5078e05d412389cb0f7a037c07394a70d1e2bcc05e82bf10f626c4190804f05f21d84367863885e305d412383c7139a039ca53810902aa01e416082b484831b3c35e806480af06dc511878704aa047424d8dfb1cbe34fc04e8d851cc60cac1c8834f2d5e1bac47588811106221c44285630ad646544378809100220c44bd87cf0fca1c6438d86a1155e1d44725811b154a148c178824100ae1ff4a34449b94461e1c1d287bd023a286c51b849b1456261c1958a1b1cce361c2d98391246a16644bd8e38930f25ec4c34a2b86a2075c1698a2b04cd261e1958a3d1a8634d468085b3130d28f651e8a45869e005251ecd8b147a35da51fc3550ec6534a24dca23023a1e1c51b849b1cce371c8c4888912f6230435b8e3889371e1c4bd811d0f0e28dc51f8d431a2234d48c4849b0d6d28fe08e8787146e286c1da8dcb1b6a28f62cc898a946f25e42cc897b1bcd28ce060882c9463585ca7c4a2b87d64ed4ae68249024200a2511c7dd0f0d288637286a30e31286e4bd8972942f197c3ca4a07ab8a24aa502c5fb21b127f62c9874d0a2927ee73e83d486570ecc19549ed92e65c6c71e49e9905222aa4f3c7f91155277e163968092d7075caf2823691df1e7433e805d29f11f9627b95888f0f37fc1c487e50f0e25ac63e83b113be39a42dd80211b9223bc44094d725ee33a24efc7e3071125ae6ff83890fca1e1cacb81ad1cd2304c1d989de8fcb25ac6a0811d13d231f46ff8787035e1f9473485bb13c25b6c1c98ce88fcb0e243f2896b823a27a41c4896b13cd27a66ff8d4107120ebc0d68c1313bf0e541ea88831072587472747879bfe1e1c63e83b1023a0e244f487e31cd216ec0108dc913da33a4a6b888123324654a2c89df2b5d27b62dd802125ee37224f4c7e31cd21fb44b54787823a37fc71d83890f0e304cac183b313cf1f8c73449dfa7c252b44eac131019e1b843b491c6939f59ac0d749cb8f8248724e0c56311d5) (q (ReplayFast.packedGroup 6 0x6ac1bd85cf151a1fba489c5cf036e016439f81751226063c0c380b7138200044a98a9185ea14449968ff292a7171c0d5837927ca00a421389530a9d270620d89690a220bd44a9d509153e1602489c5cf036e016428d873f1c1a171c1d18175122650a42a889691fe6109c04689c10316284c3d08953098e28b2509c4f309da385a4e0c001265a1e844a9ca9b208d244e2bd85111425016639f80588e43485c021846683df19d433d806480b3173c0db819d122602f40a583a30fde01644a981930e4207bc3988a608e4315e4394872114c1254e2e781b70fde067495e804f12a607bc54849538b9e1fbc1638cf080b3171c20d850315820164a47473f8b9e06dc28d87e713821574003850710a61a8455880070d9e1af431385ad0f661ef42e381750f521ebc55b873f28f20c0239fc1750b8e1ef42d680070d9e1af431387a9156e1ebc3d9855d136225b498a8a85009e254c39f85890a1e14d4aef843b046d254e2e381ab06f2254c11b843b06392ade28894471196164c2ab84cd06392ac62ec88e3100a052c0ce853f09b61b843048e0b14472a6c1eb49c18b9e06dc51189c0955b10943c285529383171c1d18a95084e1094545898f0aa22a142878241155e1d8403280bd049627044d84a8b8efa1e5c53f4a238b9e06dc0a18149150a2a2c05e814b10f61f9c28d85c71562214c5568a229563106c23396ad0f4e19d453f4aad9362044454d8131155320d41eb4935878e24d2551c50f0aa12a6e1a6834f1ab52a662ec940d01f52a562a996ad0f2e1e1453f4a23944637e228dc5cf0a3625ec549d6db0fdd29d64b4800094d3030c3f786cb130207bc25c4a3d829206740df887784e63c5a00ec8170da6171c00e8797131e154490b956c8c8b1e440db86d3018616ac0a1921722b5146e2d987b90b9e06dc28d85690b2e166434296d51aea0ecc1c8834f2d5e533444086e10c8a04c40a5819f033a36cc16689f310ee07b411e828b057e34ca322c5b3294e34cc47587e71c61146e2e781b70c8a146c0a5819d14d228f4a508d2711ae236c8ca883113ea382448980bd0b660ef43e986e102620e8c4de8a750222064c2bc81d9058e2a46398827e951b0b1c19749138292050c139891294f7171c1d184e12bd611f40c98a77817a06fa53ac165010a3782534c5cf0ef723e43f7472f8b165cc4000451b8c8a16cc2e781b70b8e529c397949b267228f41bc837b06fe0eaca508d270ef6235c8ca87d30fa227d43b4851b058e382228dc6e1084a109c1d181750fde254c30a81f30cf20a0439e818f016e13042c980bd0a35254e28796730aa11cbe2e781b7294e19144a98a692942349c46b919510d627d470482c70b9e06dca538d27077a16cc3e887690fa61b840d180cf0b8e1cbc53a80bd0022171c1d185570af6064c4a1823d07020d16aad83448e5f033c397842503b20cbc530868328c60e040f987ab14d51cbe05e80110746155c2bd85890a1e064caef804f128609fc11e81f30e5e556c3314a698c8a173cb0185cf036e191451e895303461fbc5348a75884a29841aa8ac703e529a63c480bd002216cc2e383a30aae15ec2ea819311c6250c402838129c256fa4a9c5cf036e038ca5385b30b8e05d417a851112a6528469388d7077a46543e88769131e155c2ae84cf098e0004046859303161ecc5168a5389e65bf24a9c51102ea29a451e841b099e0b6400085930316043a489c143074606fc09580b7032615f404f47c7848e0b04197477b8b66528446b91950fa6294c3e8473f8f7a1a7e996854f0f3e232a322c7e710f616b43de85cf036e171c0ba86452942235c46c919510121deca4d869f028605240cf8a85017a076454589b10f8e254c55786cf0d7a189c4898a750c021cfa53ac70b15220192489c53f0836130c42996508d3f1f9c2d985cf26720de41bd83ab0fa61f4437087692cc64ffc34f84c1155e29ac367831c8ef71f9c2d687bd0b9e06dc2e38175033a039c53a8aaf0d9e1af431388cb0a12143c288806505ea109449080bd0aa60ef44d8855d1a3e347468d8111173919163f3887b0b8e05d42e78a77293629ec0a18149033e2a1405e81d9151626c43e38aaf0d9e1af431389530c8a1804212873f8cee0b7c54689cd0f6609a411d4645955e1b3c35e81d900561f9c2d687bd0b6605d42e782550a4e0194385873f1522106c261885329c6175c017971b11ae238c1c89195100a0734b9583d710961914489834d0ef52a46b56969509b5254e1d182c112a51f1e3f387bd074605d43ae87610e8e55943138065084a19dc54680070f661f1c11d4a8da612119cb364a7b87661f9c2e3933906f20dec4908a8d155e1b3c35e862714d60192490c785084a248453d4a8d8fce1a7c3d487970dc2154ca71841b10a52a2e05e8a87808626c234fc3a30f521d743b087970f8a154c2c1898f0d3e01942158a85017a07641414a85825600a405b89b094ef0ecc3f385ad0f7a171c0ba819d14ee16242878a7b14ea29fe1208aae94f7173c3c284250aa6157444a8507274129de9968a6894eb0e8c3d4875d0ec21e5c3e2898f0aa60bd421280bd03b20194539c24b0505292e1aa823086770b6419d4a3d947a292a535c50f0e9d29a62ab87690ead298e36482c714c302f40ec827e865f0e8c1974a5b8b023fca511cdef0b9e288c6f14299816e) (ReplayFast.packedGroup 6 0x155c86f85111021203e2e281930af6487c407855694630f840db49df803a1e04a9985c50b9e26644ef9315084e01ac50dd0df0aad277e00e87812a661f842e789991342214c866892103cf176446b886b0b9e00743c087e12a6626649f685c50aae437c2c4850f0a22033caef81b70dc201743d782f503ce1ea43d98a490c721a8411b81ed0c120a4c69749a18b56030c23a81e2933306dc1e58a3091a3457c878900111a244da3bdd055202e03ac839472382960bf44c783a302ea1534984857b032606743bd81232d5a1c8416f87229243203c0db42dd85ba4f9232ac999060518360a681450051079627b84ed1bd50076995801d0caa18345d081e50fce2ef427585d911c620145c48921132b1cfc5b449218a3646245bc46458f0a2a2a306c01d0caa079430683b3172e2254a5088e3100a191499586e10fce0ecc49086eb132a267607383c723cd26561d996af168d2486b578b648c8b183400e8655172e07943f385ad0b9e5554afe8241036e0ecc1d185c712420bf40ce8645032518362e781b7003a18345ad8b7f0caa2df42cc85b303ca1f9c5c294b509d6236c4c588311696046c4ca849b16d526561a5898dac22059a306c5cf036e00745bf865516fa16642d981e50b5a171c48388d7232a1f9caaa95fd0a362e141208b6b13ea0ee45a5892101ce037c21281490c0a26520f2c01d177e18341d985b303ca277c00e865517522e7c5c98a1b11c62014534460d803a2e1a0f2c01d03ca2efa244cba9173e2e4c1f7848883cb4cac0f2801d0caa5c14a5088e3100a146c8c48b76891313948ac41e58a36277c32a860d003a5c142e78b7f16f62df41f784e5133a12243b4915903ca1fbc02a873b0e622984920451b86a62682244c01d0caa277c3068b7d16f61394b828b6b133a1a2c3b486e103ca14fc0ce851b024629ea0f2c8af0b8e57f41d194a7131a0794244842501ba0bd407185570c0a02f4af749df8b9e06dc00e8bbf13be526c00e86552e0a16cc4ce85d50ed2238c4028a3d170e29de1d98a69ad5e2d9a51ec55d147a0bf41d186452d6e064a51ec98f0b8e0e8c0d585530b0625ac1bd84230532064c04f860493bf15744ef814b1505277e00e8bbf0aba1954b82899d0ed20674a5e499da9261d5c1dc8b6a92d715ec9b249538dc2225243bc2fd036d204617a81b68da31b4435f80648f3721dc0144723aaca07ba28bc51710211b3e4838ba68d8f165c5d4465592f6173c549442b9396019202cc247058209ea00ec5cf036e171c02c80c3003a22bc4eb8a3d0f2216acafe865503560dec3918f170c0a1b1c211842b261649b435f847709791b1e02c801d018619542e781b70b8e22bc4eb8a3d03561c8c1bf949b0afa16ac0ba84752db6283caf386df0b264c2c37084e32ada1a842ec88e30c12201470491891ba5195600e805913ae173c0db88af05e915f63b1881683c712dca4184ba80b3173c0db801d115e0e8c02c81e3031e061c05b80bd00520bd42e786550afa254a360c35712d51956afe87632aaa1b3c35e824104f2189c2158311082f1ecc2a94313933a17620f1c0590b9e06dc00e88af0746195420b831303c615f2306c3a328121b022bec5c703560de43d487b3061d0c4e1d184170b9e06dc00e80590caa22bc18981b703c71b1c0f182f48627171c1d181930af615442a7857d03560de41bd809f0626109c30643138746078cae6879b062526be3cb87a1061d105e2e781b7003a22bc09182f50b9e06dc02c84170aba433400e865509121fba20bc5cf036e0074457812305ea105a395c0332ba5105e2e781b70b8e016400e88af024624d432a83a303560dec391840b0e56183424484270aa6153c2c0878503ae105a395c09f0b0611fc313472386f20d5cab14655915e171c4d88763024619543d982f503560de49bf46558b5a555435e86cf0c4e57f412089b102461d8c3de88af0b8e05d454a85830856195430282730f6a39d404f405980b214fc2e781b705fa067400e88af0b8e0e8c2ae89df032615f43bd81e314f6136428389af0e561c8c9cd4a49a022293c565915293bf173c00e81b7033a191202cc5cf003a06dc4578149033e067417e8059074619140c9857d0ef6078c36344178e16105c53949c18766244a4cac3a305fa064c2be85c714f6136437084e3245d244e1de93ae8d8f1fbcaa183810d8e0faa3bdc149037e09cc04f46458246146a17ec0b714ed01662d695550d7a1b3c31395fd04821d8c3de81751362048c3028273013e0bf498486550f69007602c87910186173c0db8645003a2a4a322c0590f22030c2e781b70286191451e9217009e29a239fc34f07ad146e0a481431329016628d85cf036e171c39f8e0d00b215740008a130bb2238c402877b294e0fa43c4949b1226270417a47358e6a141a4e0c7ef0f6656fc1c08a8c922705d428882d91196062c9f2477b82961dec1f4d36d2d5e292202cc51b0746173c0db873f1c1a0164a538913017a2a7c50989c10346171c3f783e9032615eca1485510f0a1df43d094850f3a277c30a43e9874602f454f800102ea062c866804f2a860e0412583e90f120d5419f43e995362ac42a9879d0f2e0fa431c86269563109499684c70a1e07cc30a86790c721eac8a049c19226173c0db80590e7e270254fc011083625a42a9857b0f3a1c840c949c18b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106c0008427122e095c3f783a70dfa1f2436c85fb05f21dec392c7a10f6612244c7819f2d711bf63ae876106391316213841b122e095c37084c50e521bf43f387252daa1ce43ad877b84664d8411c475b91221ecc88d473996aa1d6c5df4729899a106c26285cf037206cc000825710a6198c2d685392235198e20d8853098a173c0db82570fde481c29f911a87d71b6c520911e84af095c00e82c90e721cec39487330b861decafe8055043e084c03583eb230e135c331929d00ca162423e874b0a9e010c0df43eb86ae57f420d8425011a010c3a583eb2a3201923bdc01d05921f843f38257019e1cec39485c311be0f34a88854e879b007420d96d507522d545df83bd07990ea644883a9281e0c4c0428cbc87535b545938a9b2daa2c9c40188231c9202140578cd284af095c1b78379003a0b24394873b09b6109caba83a900aa0d5c10f95ad01190ea600e82c90fc21f9c12b83ab2daa0ea45df83cd8b661754471880514d22e1a1d4c01d05921f9c394873b09b6173c0dc96d50b864d0412b87e1079a067c24483ab06de109c48b85792aea149c44883a90f3e1ea42ec88dd11c6228c40283e9164e29443bd88f515791dee0c990cd262a41143bd88d106962a221f4c3e91c190ea62a887690bda383454d914084af007416487290e76136c21284270b86137423d957504ae57f402a8065011a010c3a54257803a0b243f087e70b861ca439d84dd08f611f412984db0b2211b4aba8a930e721ccc2e78257075206da244c7a112810ea6b6a801d07520e3c48b81ab088a063429f848916aa2efc1de85b30ace2e1a244d6d511222cf403f8047091216ccb8d8913143d12261f28e4884af173c1c681b70596007416487e1122e170c0d58335028614fc16f87470f6a17ec1a38229043a100c24496d5112200bc59e80a104ae16cc2eb88dd11c6208440280f707ae244e6938913112a0a3487c425791225b547248e0d26da0fa40ab92351106221c2b78571115a208441384991356095c6694b3daca222462e784ed11212c9e0ab971a840b091c10243f9952a0fe2564c1d7298a561c119806f10b202dc5644b118dd62252587c04708152c16375875a923f0a640c393e48b0f106c2c3891e8cc71e14331427d90b643d413e491f8836170caba891f21be2aea57ecbbd09d62e8257dd06701de3fc24b0c5892bbd13462e184d114c1081610182051e960e32102c2db040a25821fcc7bf07f1122e0f982d909152bd623d9662923f106c48f4aef866a2a542a64ad9828a2b62574c5c309b61364984847b15d12bb611a96f723d52ba632b927095cf076c11a4ae38f821b443014a8d88c22b84234458d8b1a2a32570c04727112b6e2fb933a95ab163454a46178c2e1b52568c17923ed2b3e34a94c2959710542c94ac983ae549c8dc4ac3922e4a042a94017802e4c1a560d08521fe05748554abd8a7e109c9838a2c95771a643854ab7ad7e5c0c0954ab1850218c413d4a9f840605349884a958b1659dc1c64a938b1e5784000409f80520a6404f45578b3234e22a7c5570f3e153a424c96910923fca546c50f2cee55940324a8b9c5a01fc20d855d291d2a266ce8d9b07de3662541c7632082261253dc461008e11a2530c79b05fd290e169878907820d4c834937290ef140c90988768cbb2db42728b6e8ca719743298468947b106ca4e4a3187660eb462a4a1587da12e24efc3ad2b0524fe27b893e9393046471a49a18cfa5a023c9c79307c126669c0827e92f3091c73f492188ea13fc26b49019bde35ac50a8bf8827f157409f48d5869a5b2209fc4ff0b86106c340813f0a5121de281841b0b8625e40df80dd2e49204602390e2901f0bd405d479b82f224022f8c3a50ec217c200ec01d2dcd19d61d286750f4e09043e440bb8f3602ec01447dfacce53e417a84cb0e0201741ff81ef08c11c8e5828b0f022e2d7a32ad38127720a0a2e2d0f90632450228bc46908c618a420544958f7e091c4e441e788365784ac287df08d100d64d08790803b00d43f0801c806b173c01a81b6831f16ac24a4035806a00743c094f9240e0f2c2e283a30b9e54ccb0b80e309aa28c42ab857b0a1e144402e829906064894407804300a2214c0f340b380e647a201ac01d0b9e1c8c00e85c50caa1e043f093ed006a173c95e8a61133206da01ac5cf102215ec4cb85cf10221e441d182550a0e214c52180350a7e28f448f82fd250d00d62bd817d0a9a425490f818f033a0654828971f20e200d404890f90166018c28b4811874621dc0c946558b9e204443b801d0b8a1e0440889df124229842e787e10f22141c53d88530fba4fb41d182550326487c0ce83cb0286195446a971f2ca2011c0228a83045a19f45444a83805e2a0c3d5907122b245fc87c914128d2018c8d3926e95071ed4114911a94f70e8c2a68a3d0a22437c039829894c31e042e285cf14c215140db87bf02ea53e426691fc94c31f843c085c52d5a153453080c326de141c86f4a61820606dc0ce83cb29f2195486f870500a2141c368956c93bf007440889210fc20e8c2e7853f13be1e442838877147b064c48f819d243d277e408801d1242173c0db92bd1333040c9f683cb0f5e19540a587b3009e234c11b49218b9e1c8e20d81b70aba1e042e283cb0e45204600e87810b8a0e8c2e789991462277c40780bd1242) (ReplayFast.packedGroup 6 0x195c4a74941875e0ecc1d88c3a92270ebc1d98b5691eb007459c48a3872a301a448c2571122294c5be825711221394b7f4891a656095c1f481e5114622445be41e78b86106c2ae96ad0f02257ca9993090a2257840f387012bc607bc5468abe87d3106c1f4489189da1f8444848d18b86286a451c25703ca224468e8def1bd616cc4fa892f1182241c6f2489189d62e12413c5990b2e38c2145c28b104d21de47583911ae90fc61f983f113cd219e68b89331a091f7e6dd89331af5116606784db122e314489043eb9c1211646644257a656095c3ef801d07d6155e2ab8d3916aa325c2b6971d1a96215e3f08d4e87d71f7c1d7801d04ae0fac0d9851b2daa2c9c42b43eb803a095c2e383cb0366052ca4d951d2b4e585c067934d09aa105c85483eb21fa057c189485792ea365a3efc2571a4e095cb71801d0fbe38342d983bd1316175c70488d711ba465441089bd0e7337b45c38cc90e7237823efc01d04ae0f2c3f08781036a06cc164814b293654ccb0b80cf07d6378404283128d1b37b47068bf71bee33242d9868c8eb738344c58e0884af1ef42e7801d03660f0c0a5949b0f1206e412b87e72a660b2428390a91fde446c0af87b321f91a362cc868c8e4b198c3408725072e1ca44c58b851bbe1ce605789aa8e5308fc70587fd17111c9e0588b348cc7198c6b547259bde262c6f546f99b46262c6d346dd872651ca34ec3af29ad1a36058868c8d03331c4c58cca8cc7262c6b344c58142060222cc6ad0e310f861c9924c879f2364a0088dc879b1f847248cf71bae0e4c057834d079e221c41080fb13562a2a1d4d5fd0eca01921bec1e124510c7630289b084af16b41d381770b86078495682f513621e6c23d8946809707ac027804b136107860208a868367095c0d9831d0aba106c1be86810a0611840f08417155a2384a3141e188360fa428186812bfa599c0f0957503be0c6a1bec5cf036e0c740d985cf06fa038c06e841b0b8606e446f81a3073e22bc302854f082e54cc181857b0f2e3f2c0c9437d863a06cc2e7837d083615742e1854f2a66481c52d857b0f2e1fbc94b933e86fb06cc2e781b9063a157420d8ae902ee095c2e1801d06fa1d8c55784590d7227c436c437d8366173c18e855d2bfa1fbc3c081b500ba0d5caa8431d8b9e06dc0d98257063a0df407183a900aa13140469485042e083402183110f52237c2a943a986fa038c06e831d036600742e781b911be0f341cf85ad0c0a105c3b191b703250df618e81b304ae170c1be83a90a9e437c3938580875301542e18149098a023495e8045042e49fc872831109c21ea4984437d863a05dc00e85cf0a0e0df41d481b886fb0f3418ec1b304ae245c1f0831d02ee133c21384c50b9e13540da87ef07420374000801d037216b4302853903264ab4b66431d87c2173c12b81b3122e109c26285072bfa170c1be963d240e06e43b183a106f22abc31c966326820c7423e84890c0a597231cd1470d110f8612b81b3122e109c1f084c58d060d5c3bd43e18a7e095c2e7850710a6446a1bec5cf0fde198c0da41e18aba170c26c894f09564ea20d9c37d0b8600742e781b3037206dc0f087e7074e0f8428384c511be068c2a79533152a1e5ca7d85798d2e2aba262c7e707c2141c2ae87dd0b86131452d9533228e4b943cb8aae898b0e9c3de819f0286052457784c5001e094c34e869b2cc51316014812b012e26c222cc5ad0fba1f9c3de85c30f421eac5628867155d0f861d385c30752237c0d1854f0b122a5415684d6875316b43ee87e70b862ba426d90df000e17a455d41e18b9e06dc1be82570b8600741d4855d2d5a0fa43f7878107c2078493d87de87d315743408877291d07862e1855d2d5a10bc0db87e10f0206d446983e100ba1b6c574927b0292184433d83e908b2445489190eb03c244aa22cd0e72202215c87d43e98cf61eac1f48459044618e21f4caed0c3a119a1d4c37d003a0f343f084c509c60fa406796d5075215e21f4c37d079a131439b872709c61f842e781b704ae170c00e84e10b0212ac2a7813102921dec8f585f708060fa22bccbbf164e2e1a1f4c5d911c620141f488db10625b54593857900fe05a46b4834b1b4915e61838de0898b0df41e687e10b86007426280cf11be153cb6a858909ae1b841d48738882f1e8420b44c586fa0f342e781b704ae170c26c84db2bd2437c37c854f029247ac3bd84ab8f421ecc98443cd8b9e06dc12b85070fde1e0446983cd11be038c1f087b30f5e1dea1e6cae9240e1ecc3d781490ef50df612b891709560df420d8001084e00742e781b9036e068c1e685ad074e4cb454a94fb0d2e2abc3d587a70ef50f3625584d50b9e06dc0da80cf079912ae213841b122e095c2e785790a0e1cdc3bd85cf083615e428387e72daa06dc26281b504ae00741a387a10f6612ac5aa8bbf077a16cc3928b868957173c0d9841b0002109c00e86dd095623d498384c32d991c960ab89d28dbb138c2ec88db10620d1c2e781b70372521c03f931502d204c4b1e896b15fd15e6213841b122e095c2bc86830ef6170c26284dd08f615e43f3801d04ae106c2e781b7036a1a0c39e86dd0bf65b5423e8253268206cc00083470f661c941c7911b2e0222445df865d2d922dea2bcc01d0b86131426e847b08fa094c2bc93410b9e06dc0da81b90366)) (q (ReplayFast.packedGroup 6 0x3742f54a13ac024b6a4decb3b101220e42cc850b023206049fb84850a3923d64c58b5485030a0413f83810492076446ac5eb067d23260678a1e912303d402b48418b66166444684eb108207742e88c4b111f419446b484198b621046cf488d98be07746fe485386a61d8cab1964d038217ac9b947fba36633020eec3bf156506ce242934a81eb06cc9f681dd01ea2bbc39a87fb111a0e4c4298ba11c8e0ed46de488d803a23d465883b519ad214e2d985670b2e209c5cb83b51b651fee3f380f503ba2bbc39a801d03ce5b542b385b31c911cd61d983ad1b791ad6b5881b68d6313c42ec468d87660ec463b43238f120f040ba839f06a60c8c16995fd14d22a7c9708065028a0f24b2e951f00520c34345c24d060919fe44682be8b6b165c6d941ddadce03d40d985cf16fa4cac1e396b11b3616d43ee8def0cfe07943428de529421a2c46d86e11062529c0739663026211f427284451abe048c1ab81dd0ec60c4233fc7e70b6b03d46f64265872a166c2da83b10baa274c51582648cd34e746af465d97e237bc65f8de50b6622422f6cb0d273a2d722a0cda71bf235ac272c34b111d03d699581b30b9e03d43f094a720c21c240738ead2cc6050c0a4854b0a82141c23d847d005219a41ff808b0cfe119a1e6c6ad1c110c761a6942281eb4cac0d9801d01ea0c7427184eb09da0f3457e88531682039cb5885b3072655d45ba86e10d610f3618e932b03660f349298a12879b03d40d9932b063a1a341c984ed0b325ac41f488d50cb90c7607a932b03660c741e696b10d6a0e4c2f6856d09ca37522f6d6b10bda1ad600e8b4519ea0ed465d43cd81ea16642d983b30bae238c40294d715de03d42cc85b30bae238c40288d910720c7499581b3079a55dc8c4801d0b66175c47188050ff6538c37a88c90b5a256c46e88010ed21b842e78a3519361d8caaa83d701b20d1ca5380e70f6a1ad42ae853f0e6a136a464d18919711fee8c48bc4879b16cc2eb88e3100a00748c48b32863b1f9c18e80f5003a4cac0d996b10ff6375c1d683cc8ff703d42cc971d063a03d435b88db106206cc995801d2d62529c1f4813119720d349cc8cd0863b03d499581b30fce0c722f6cb79072613961d6834d2a060f4a249c39307222cc218ec01d2d622efcb6385990b66175c47188050ff60d345bb40f581ea0c7427584ed17090c7607a932b03661394b73831d092602bc2f68e0b0d5a176470585990b9e2aea2f6c1b3265603d427296e7063a124c05785990b9e1adc46c88dd115a20844008abd0b5a4cac3de81770b3206cc2e796b11b461a2c1dc86e10bda1da4a5380e72cc611b44644493863a16642e78b89170a16cc35685d711b222b4b588b6b0d160ee437085ed0ed2039cb318b7f08da162424983ef132e2dea18ec5ad0f7a00740bb85990b9e2cd466586b711b2236c45688312d6232bc34583b90dc217b43b494a701ce04c40a4966308da11f418e80a1119312643508aaf000e26f437e431d874e16b40c9831d022232741a5816689cb51bc07ad32b01ea139427683e916f51a3600e9253119103d699581b315de1a343f380f495ff171c073842509c103d657f8e0d0b3216cc2eb8b8711ba236c6d280af104220c434586e10d060b1407a8d6906962c1a07ac8af06ae1ad406782a501ea0774ace4b079bee35a44c6c11b13192bfe00e8cc88d6b0f1c15d86b5070223fc222468d8fce00743464aefa6565ac40d949ab87265b141b289aa9577236446e88ad1042200455d4aed8a1e3e4237dc2c50df64fba56cc24f00c92b160fc8236957b1ab455dc49901ee1c6423680cf0dc2598a54bc3c124cd2a5658380af17892a2ea6b8c1e839f314c1a690c3039d2a269e689b0950f1f9c6134a7983f248047ec4a6986a64d9a52dc34d1879294e2da8a9694a3241c6bf4a478f3600a2518c6ad182d26aea1780b12a8d25ae41c892c92ab25544d548c989ca13b459b4891920e2324496436988360da23efc6ad1851195e0a58ad90605148651a942f196d0da68ca91990b86500cad794ad0b123a3212bca47162e02c45a241b392d622441b481b32daa3924a5088e3100a34e434e801d19b1079e1c98cd8836725ac12b84e311220da40d985210fc2079c51896d514a2195c1a7831704ca04c43ef46578cae3912528d6d5146257ec6dd4a3198e613c463241b384ae1f843c088532a66052c0d94a2b82ba27124b5c7e712d5284e50996d2813f09cc04f4793874628aa397c1792d510da624083688c734b2431c472b82961e4a182c3050e5516162c2872e94370e749e0495f8aba257a506c3b1146127c600e805693b71134915478b848e1e2a3eac3c10fa90c8e1e08322937b170c562428986920a224bec3b114190c0613c830092eb0e6c4be48078b72201a4b5c25710a6095c271841b0aba5b9c43d87a28f93033c9a094b68d930e9436487c8870f165c1c3465789e231944ed8e0e8a430ebc1d88c3486d30da412b84ed09ca14843f38b928a430da4429825686d3166412b84ed1122138c20d855d0a42079c4a083690cae501453c82648caf25042cc8b2d0b6626f449788c129410da64a0855d0b3213ac2718587019e50dc2ae8c850b660da449788c1120e31e2290c55d09d613b41f485210fba2eea290c4eb09da138c00e8b531682244c57e869d0b6614822c3d5750b0e) (q (ReplayFast.packedGroup 6 0x5284471880514ed002e2cc80f500ae50740168b8914de13b42e988d911ba218c456882110020814705946f03960b84b73825d199602bc3568499092e1c74304826101f6255430d857308de11c431e805b007e074c040884b0fe6002c08a82d1036509762d6817507420b84705859900ae50745c484ed0ba6237440088d91012235c46187632aaa1a846ec8da70276075c1ab97232a4e0c447e88df90222090428594b10a3e147431d87410c3e0fbc3ac890d25961c720e5c0f500ae5074016820528de382c2cc8b8909da174c46d883111ba200446c88ad10c620e44808d6b0856097466580af0d5a0e5c0e5895509321c74304872908de18f433689110de510ae6d3813b0a81097602b941d17124cac12e82c31a5109762cc84ed0ba6237440088d9101229bc5108df90a165a9408d87530a3a1d443aa83ef155e1a8438e86090c7a1f9433642058fce00b470641b382661fc2016c0f500ae50742cc81dd005a081412e82e108561ef41d0853109da1adc46b88d911ba46544618863115a200490c87632dce2abc35081b30be621046d18caf0e3a02bc24c849704c2529c2b993691cf117ce3b18aaf07421ef42e8932a836706cc33185d184ce0d4c34b91f12a4d14c61d087bd01ea507402b85990b9e2cd458f8b8502ee13ac35693a70ba22d2c46b919524322dac54b94a7049a06e40a38605120510ae102946e84bb081401680f500ae507421587bd0be613b435b88d711b223748ca886310424864b738175074e199c057825d0a6221046d18d51078e1ab41cb860904c61b8411e94a7071a5294966453181ea015c2f984ed0d6e237441080af0b5a05d440088d9101222b443188d711861ef42cc83c1265607e41aa81c71ace172ca53813102821a04350849908da15cc2c985310ed2570c28a41c7815e1ab438e8261038e03ea340caaf0ea25a946fa425d89da02bc2cc80fb12aa01fc12e83550cc71be4684425d8592166412e8d251a361ab434394c704c109763318725047e0e5c34394c704b9199e35b88d7232a486446184ed0b3207746638caf18461a041e18c8d01ce529c09885ef0ed21fea2f7c1f906aa252cae185ef06421a843b08aae8be716640ee8b35163e2e145ad84eb0d5a4e9c51d85d116962dac46b88c301ce529c09885ef0ed246cc5bf45ef92ce252a215c59903ba2e1c27686b718c235a43ad88d91c12332451d83971a4e218c3568da50ffa0f1c304823d01ce1b840fc82be840b1f9c102430f85a60d4447f85eb295d0816b738205073e03d402b88930d6e235c8ca921902ea00b42cc81dd18c236941e182d306a610ac97085ef07925934187830d0d162162215c59903ba318435b88d7232a48646d282d311ba20844618d27077a537444a87690dc24d4409881411bee1ce447f88e50a060bd49a343f391fe23a417a9656840b03d402b8893005a50743f386b711ae465490c859903ba31846d28d69040a0c061aa82c503f22f3c0098fd90be6501a102cd270d6e235c8ca921911b2369446e882110c613b43dc8599077a53743b58771199202bc1cb823f14ce1ce41aa868304c6255428186a71f46450c4f596a083e71034472402d8b3203d402b81dd283a5b9c0ba83a303e6081427686b711ae465490c802d0602210437c8d09048e0f1c0738fd123ce0c846d285ad0be10c061d1817506a60b4c14295cd2ac606cc1e195650382486c9b9807902820a641398267139a00cc56e41b3911a262c618402d81ea015ca0e859903ba5b9c0f982050d6e235c8ca921909da05d401688411b461be46848da5048e0f1c07394a701be2734553810900521d1c03c8aaf057e1a844b3402dadce03d4a0e81f300ae16640ee8205265600b40d982c38f8e004c3c541b387861adc46c8809074605d42cc8cfb1a4e16b468f85f10a16046cb52851d0ea20fbc1aa8aaf1a361af434381c1036626c424581e103b20b0c11b826904d7080421541b382ea09b452a8300805b0f0c35b88d9101213b412a87b90b320ef44f7866329ba225452f87690ed61dc43768df50a16046cb52851d1c121d443aa83ef07e60d5455787f31bbe212c4768687248600b413581870916076481a8f1f0365122e94495c902550b0e0f081d9047509ae4d89479210508162cc8b1f170a13ac2e888d7232a48644fa8b6b1696126c5c341f38b3203d402b81dd11261adc46b9195243207cc1028c4b018e0d5c34182c72922531456489172b6e2b84037808d0a062972102c1f301ea0e8c0ba835305a65734ab1932b078655940e09351028e050413982670b1e4c9404f41f381ea015c44986b711ae465490c87e71b4a4cac1d18175078609ac12382c3040a272c36281f3038656e2135c7e71a4e03d42cc805711261adc46b932b0786230c1d183bd29ba22543b486e104d635841aa82c7050206740718341067e2b1c100838109150a0616383c307464ce409881470282239414c840d05021cc426d426b81ea015c4498599077a225437686e129ba1dc43b586b726560f0c46c880909da1f9c38683a304aa299c6fb850b02365a9428e875507de1a0c16387f31bc2212c476850328d2199c39e8a19005e425c0ec826b15a204aa449c7e7170d0816161824707860e8c0ba8ab50c0602dc102838d056a038444949038ec6240a534c48f1f9d231e3b988c6945725bc4fa8b48943f) (ReplayFast.packedGroup 6 0x20142cc88072dce00b412e810102c2072e2d687bd073e09820b0cd4f0d3a33da080c26b0e7e341a063c00b022a03d402b84ed0bb2238c40288dd10025b9c016810102c2072c99580c707ae0d1c1a6896f1bae1d8c16080d91591072e12384ed0bb2238c40288d910de16644038175153600540e583c705a2273416582970fce365214bc5ad07222ae44b78329052e1b22168cd97157223e44b741cb941a5abc62441618746015c27685d911c620142d88599100e05d4511816107ae0d1c1a68d1903ae20541b0835f1bae1ef42d687630f1e549cb918dc31fa2142c28a81cb269505868c48c548203002c08a80f500ae13b42cc88072dce05d40168101050a59ac624834f2392005437f8c8482035b9c1d1811501ea015c27685d911b220242cc802d0b9e04040db879301e61ef472e4101801603d408a805709da1764471880511ba200446c880911ae230c2d885992dce00b4124834f144a341c40a836106b60d7c6cb87e71b2a28846c1850b269611c4102940f1532034c0af81612d2e23948d981010a3a192c3a083f08493002c08a84ed2e290456016800b0b3203d41248115023a16c42ea88e3100a2d1436e8b78850332ec34e8d18822b1664140811500ae2de42d8834d027617544e988d711b60d6c4388831064e05a40b381ed00fe04443604281822a2a6c2cc811d0b62274c1c88b6884935b9c016800b0b3203d4140839f049204742d885d511ae46648888b2d177e1ef4133824d061d09261248599023a16c42ea88e3100a2d1434e8b56850303d4005802d0b3204742d885d511c620144ca426b875e1a74b578cac84bb30ac34e8c3a849316641d1811d0b62175446c880904922eac079c2d306a2075c18580f326fd092608e85990b62175446b9199222205d412483c1048e2cb45df89cd05b21f1c152878a849304742cc85b10baa238c4028b6912265aba08ac3ad16f100fe16983c302ee2734124839d2aca214a016c00b0b3203d4016803f09da1adc02b88070dea5c7446e877310025b9c08a825d18420d5c1358c8b197216b43f387632aaa25bc3c780d901ce529c2e595c702aa595403c86b92bba08da135c9ef12de1f9c65c425d81ea002c016803f2dce04541cf80570b3213b437a87692e3a201c12e826b0f7a16b43f387632aaa17443ea8c1c84d7166437a87690faa325a12ec39f0d6e238c40288d71186166427694e30dc21bd43b4971d100e27bc1eb834704ba1ef42d68a8704c31f9c0f9425d85a630a49a888ff0b96338409881410bd60bd4472847d27a904562cc84ed29c61b8402b86f50ee6201c1d985b30f72173c08a825d04c216b43f3876312de005425a834706be09ac4ce81b684d730bc687937f0b96142c1c1846d2695098668b899d18a5097635b88e3100a235c435859909da538c37080570dea1dcc1d9881513de0d744b783d7068e0a1c0eb82c729221a0c11d81ed00de56dc046828f0a06116208aca3f00ae16642768807022a0b4c0ba86f50ed20d4c142956318720b4cae6839f02ea0f0c9a89565243605040a3827304d5045635b88e3100a235c435859909da1bd43b483b30b9e20541ae83d7068e06dc16995cd073e0f0c9a8921b0282051c0f68273051e099c067858f013d00fe016800b0766166401f81150eae52843b988e3100a097413094d7166509862cc94a111c620141d994d70b32528446b88c30766225437087570ed2077458c835326a22cec098814111ca103416985cb07e509762cc94a111c620141d994d70b32528446c89bd160107ce3b185d12aa9045607a811c807f002c1d9859901ea00fc08a811d03ba1d5ca5088950ee6235c37091952dce1f9c515899d163906ce0eb8058822b00fc51f802c807f002c2cc80f5007e015c3ab877316ed00fe01f802d0b325b9c0ba8bbb050a13ac47a405b93764d4201fc02d0016166407a811d0eae1dcc5bb811d0b32077401f82d316561e4c1a9956329221f04311403f8b32528446c82d310720e7458a83532316075caec402d80160ecc2cc80f5005a13b435b8057100e1bd4b8e88e30ed21dcc402895b036600fc545811500b632a464d83c302ae262c64481d381ce17ba01fc1b3001600b435b88e3100a256c2cc84ed29c61b8407a80570dea1dcc403946f007e355c61e898b133a33e201fc59909da538c37091c90b3213b4a7186e10d6e238c402895b03a607cc1af86f50ee6236441c9577007e202446b88c3100e16cc3dc8c2d1a0600542e58cff0a164d2c23682051532503c0af80cf27aa23920f9c3b30b6612d48e48d0283a71adc471880512b6236441c957711ba208440488d71186166427694e30dc2201c2d987b9102a27bc1af8c4517c20f5c2e58d7f0a164d2c0e9820515320f3c0af81f2840b02842428a8883671f9c0d941cb88da242a0d9c00b005a16642768b27001600b407a805703660d7c35b88e3100a256c2cc84ed0dea1dcc6ac88d9107255dc5f18807188e202446b88c329c61b843b485b30f720f5c1aa8d810a164d2c14080cf281e0c4c24281ca83a7121c24180fb0397058428e41b380b6002a01fcbdb23922f42016c00b0766166407a802d007e04743ab88950ee61b845ac81b30fce2d94275898b23922d1a0d9d4a111c620141d994d71661045602d8393072a2f0a02dc59921dd00fe1d985b30b320642016c00b0b32)))) (q (q (ReplayFast.packedGroup 6 0xd3400a87e11c890a1e4d794f884cb188435741d383961f7407a81cb2656099402b800b2daa0984471880503a60b52132c1cb0fba072c00587e11bda35ec7228a45173d092eab3962b02a107ce0f98bdf023630020f9c117023235d20e9c78302c21f541f5416186a60b4c0bb81611d22092cab1875f094d072e005832903a6391c6f781cb1b7a0d3414341cb8016074c07a8e3d1c921ef46f781f304ca3024148879303950a460e9800b1bde0ca47238d7d069e0a1e00a8ba084cb002c0e980f51c7a37bc2cd891d072a236441c89c9030507ce63b868d145e2aca0e9c32903a6002c07a8057085607946dc8d9b0b6a002c0f283b304c2225447186e10dd6201468694d7133a32c20f2c5b307721dcc1da85652925074e19483cf0f7a09942d683a711220a1c0e9803f03e5074e19483cf0016099444882870b66074c1d981e50522165c1788b5d13f2238c43b880519fa535c1618ca085e30d3c00a8b9685230ecc130889511c61bac402895b29ae33f424d8ca083cb0ecc2d98d7907220d3c41389d283a71a140058deb050e16cc13088d7232a230c4fa8d1d16fa07946f294a703a604c43b491b283a70f0c0e9428780160a1c1d9829107e2279451b8757112a1da437587d518690a46005829105e231041f98b5c85e316bc1a7801516450a4663985af1af10a1e62c8deb10fa466446b85d909ee2df2132c265079e0ca4005828707860a441d082d306a600fc32e9719150626e43ab429180165c642d9826111b2238c41c88050522256c1d98bdf1af20e5425a85ec850f0bc44818111050e166c4f28bc0850f0a1c0ee8261138a3162178c2f10b362f045f885af17bd0bc614381dd18b226b46204265879e16cc194800b01ea38e46f382f118060ecc1ca8265151e23ac6378d771a6a529c1d082d306a62a0a215c00b0b6610ac2b2859708b20ed46274459827a36ca215c1dd04c2223c62743f390fa13dca0843f198e6209c0ee43cfa8de0ca63f396d506510ed690c813b118d0ca63f3800b1c920b54194800b01ea0ed41cf83cf00ae09843ab88d911c61dcc40488051b7638cc18080f307d7336434e8d38879f002c07a8e3b03ba31d21dac00b11220984471880512b635ea1afc92b0ffe46ca194d71901ea002c19487e7180e38ec13088d91072587471943298fce0b560058dec85a32dbc0558cb0852319a45f84287981207745e041ab826204ec0d583c31bad07de3028192839f04ec09b8c4a838f04ec3b991b280b70cf416c8150805b0e740bb83c306a60b4c9dd964d061a5594ab183050382016a005c59901ea07dc07a800b005a071c3f085990b9e073c3ee86db00ae16c413088d711b221c4461883905a20a1ca5390610e1253cc09887690f3a1e7c148853309d64a34283842f11360b5465c856d16ed0b561a6832c85a3002c0e7802d038e03d43f087dd00ae166413088d710d616c41eb9189069e0b442758557075e25741ae82d5061f1a7465c42d58f0653e4370860902b249e437142d19a961a74679429199e61b7429041cf81ea002c01681c70b320b4413088d7233244443ee81cf29e60a42168c7dd19d2132463e429198521a7461c41c78b3203d40e381f7911223041308056838f03d4005802d2dce4cac3f087dd032a546c02b81f70522071c5aa8297876a345a148d51b0fc2015c0fb88d3032a1f742d885990baa0a4446e880111ae21ac1e583a307ae46241a3896f1ab213ac0eb82970dc253e43ce8797046e0b443c795c706050a5e1eb83472cea1c6c0678665240e56ac11b41f7832a1f74a8d85b10b32175414888dd1002235c43583170f0609aca7c86e11a0a36046c98b670a1613ac4ae96750c121c6c1b0835f01a607dc9a5848712a90a461a796af075e071c00a8b5484d71efc3c942618b6217520fbc3af246a0d7438c82910c2607da0e3cc832a36352a0b0c1771d220d4c0eb9526818f0ebcb57402d8016166407a85cf005a13b4995816100ae16c42e988d711b2237443888c310c6208440096e70fba1f84063828701ce1c24a53906129e657d409883bb154e1da43cb8da50a6652c420684db0a0e10bc44d832d069635a442c826b00f2071c66040c78db613b41648cc91c120fac35680c72249058600587dd0b3200b44f884ed0b62174c46d883111ba200441088d711864cac00587e12a360a5c46981611b4a382409d81d706ae0984370871b0e321994350823700fe03ec0b280a102225342130d4f90ed20982168c1232b9d09ae4b7813b236637d20b0d51b13e205843b494f90dc209aa0b0c59909da16c42e988d710e2349c6d281611ad10a5ea8d89f10fc21efc3c194f90dc25b9c3c9826b8b3213b42d885d311ba200441088d91012235c4618a671a4e38246fb8d691442142cb52811b0eaa147438d87190922503c31f80d3258614b2130d1b31bed058609d82d4822b04ec27240c78dc22b32016c00b0fba2e1a005c00b005a045427685d911b2238c41c8805018e05841eb834d1976375c2b687e70a4109268c4828082c3002c08a84ed0bb2238c40296e702ea173c0b083c104920b4c1cf92e1036e0f5c1a3830f049a2a5c01983c9061909761268a9684930584063800b022a03d402b84ed0bb2238c4028599100e00b412e8249069e32b4180856d1b29097639f8c4882c3031c00580f5022a015c27685d911c6) (q (ReplayFast.packedGroup 6 0x2f4408887908493040401f81610492322427b87dd1a0e5c742cb8cfe849313dc0e985a90f7a05dc1d087630fba555435085d9002a182446b88d911ba238c1a386e1232a218c40088050e3a19941408c9904920e4c4ff42818b52555435d876307421ef41d9972b05021da41e1826724364dcc3da950f29f608040d084e121424bea140d4d72312322a080c03f09ee05840e983af020227c42be85b10bb21f742b288d7232a4ef44bd8be4820300fc0b08281052e1f744c48100852f16cc4f788eb0b2e0e4c651428189ee074c2d487bd0b9e0e843b187dd2aaa1a8436686bb127e0a5c2ec80150c1223744718347069a1b8440088050e3a0a04332826703821ed42e594fb23be158214bc7dd0a3626241244161807e074c0bb816116ce341427b83af0b9611d414b89f1003a16c42ec80150aca235c1a3834d17c646544358d590b561e441d193bd0786365c3df8783078a164c370810708e2272c28a429796ce341427b92a12a0620520b0c03f03a60a5c5aa83af070e2efc18789f102c216c45bb8565069a462409d8b15110a1e4441891ac861f074c1c38bbf075e173cb638b4307aa2204444886b11820e2c1878388871706d437092990bb2033c2788a0f17250e1e2d993bd11d624bcb6388c113e20c3e4c98ba8852f00fc187838b070e058414b4387807e0e2c2e687bf061e13dc0e981772dce0e7c2d5801513f20d1c1a688dd1a2e219c40082d30a364c8c1e2950f266a1b841fb8719061a1a84ab5430f89ee074c1d7838b0b9a0c3c4f8801d073a05842d880150aca0d1c1a68bef08ea16ac3c881d7070604445098dc0861f0e2c2e683af09ee05dcb73839f0bb2235c471886b100a535c8c483d719720d1c9918783078a1b84238403f82ee0c3c1e1838709ae2eec5b28b530f7a1f741a982d307421d8c01f81cb1a162d0435083930d3a3a74b2744d78fce1f8448981d30786173c5b38bbf06a6146c1c486c71752098428588d70b9613fc23a84d6870f0c3c27981d30ada1f742b98d031b2a0ebc2d9856517c225ec65483871afd15ce2d487dd0f7a0f0c1a982d307421d8c2be955504ce0c3416486cd0d7609b4129950f0136070419f921b2c16083c10682010f6a33c485092088adb0c3c27985cf1b26352c28d83af071216c42b28c17073e39642cb89070ace23641c9880901e633ca2b2c59b14e113ce3f384f2835706ac0b244f383a61f842b28d051b2e0ebc2d984ff09e615b446b88e3232a20143e988150dc2055c341856f858e4d622b6c9931b0113ce0e980570ade526c04284f3019e0c4a2b2c1d30b9e146c1c485650ada235c1e183530fc2353c1d985cb09fe11d426b850b1a7915b64c98d3c8acb0d4c3f0856511ae238c8ca886b100a205434e835d072a15b467b8c1b0d9656622b6c3af0b620f0c3e9972b0dc21da490d81ed051e033cb164565875e0d4c3f083c304c2264c2ec891d0aca397427185cb08ea135c440869d181a5b6c67044d78b62465446187d32e561b843b484d71cf64dca187c30f0ada2eec5b28b5303a615f43ee85d1177a22242d988c10d9d15b63f38b770ada1f845df456d8b6607944f896c728e62224460890717510c3e187856d1b26355c1a683d7111223042b987dd1b2915ce2d98a508adb15cc0e9857d0fba4db42b68d151a9a46242d988891182241c69d456d8ba2222446085b500ae16c448e82610bb228d42b281e50ada33d22dac7bd0b6917468c4869d196d16d64d488811106465441c859919ea38aca0d818f183116664d485b30fa6241c37085291c3515ce0e98dd3075a462444088831112465441c88c1135238a42b98e710b32264c72c45998f7e015c4f88cf32836063c60b45738b6607943e980570dc214a2187c30f0fce345c74787e710ae16cc4838d3c8adb138c09d834d07c2220444288c3106214bc0b4840d01de22f4370897e876b13fc17a856d27fa1b7c3618688861f074c18783b511c620148c487e71ab10ed60e9830f135215bc2d882610aca1f9c6ac83b50fc2365a2b7c0570fce04fc6b8430f8fce0c3c2b788e3100a462440a869d072a32e40eb82c713022fba2b7c5b10fce09844c985651b820ed43f08e5c861f1f9c02b89f10fc215bc471880523120c3a2b7c9a90fce15bc2d98907027e38722b7c13f1c5915b62d585c708ea0bd4a4084d90aaf109c1b3407580ea136a2a4c79d29f11506924900e8a670144203453180f605421f5c15b21310496006812485e35bcc178420587d60812292c0cf0bd6481a0e3c5b7038d14861b88a4c890f0efc8cc919528b256bc067813127f2566c2434503a982253a276c42b00c913ae09b956e8983164c2878320896b4bec31c86de894f033c1b6446f869a120a102c59d08de129c2b98204894f139c4a84499910215bcb6f446d872611b2243c3c114f1012e1d385ad27ae012a242c38105ae28a2241c3b31115076e33e81db047511c611e927908250f161e287da85170a2c873446f89ce55ca122c46f0dca1a8c122869088db4f4c74e83e088b30414a57407780ee1372215c3c103f20d540e095c286930d24166803c87e72a7441b43cf815e1ab41e7886087e3526c0a595c087d716741f786a1137e14921e7c56327450ca6260854885e3238414142d5898e0ae2148c19f15a906ce1ce81b283a7072c3ee81d30396002c6dd8b9f1bda) (ReplayFast.packedGroup 6 0x173cb7389d72afe1fbc1ab876310b207ec044942488e7173c170805500ae0c7c0dc4429a16a14ac8b443b593ae1f321d0c5ad07ee2aba1b0d1670a5642c21acc24d1e2d0c7e1e388af13ae0a94abf8444861f17ec2fb8794852f2b4c7ef42958f7e172426f42878d0e08ea13bc4d32221002e240800a834f069ca40426b812a00a2133c5971cb106ae43688812ce906062cd859717a904063e186270b090156995803f8302015401f8cfb02021f7469341019a52072c2d98b4b02022f4ca0b8c8d0afa349a080cb4b1a4a13dc08080570bb2236440481e51a120f0c1cf85ab1a3e165c0798d270f7a555413386a10d9a1aeca7d860903821b8405181a8820334942d98b4b09ee0074afe851b191a2704a0a8d2717a616a4aaa89d7115e1a8436686bb124a0404032418180aa00fc3f38d2681af1d3416f405580aa00fc06b87dd1ad1035e02a803f16b635ac06b8d6713de165c6b040d78fce35a202ac0550b9e06e42e683cb0f7e035c00e826b03a60e7c0bb89d708ea16ac06187910b2604841c182f50a2a0c0c2fd875f2caa1b7c90584bd04ee269a06bc1d301ae1f743f085cd02ee06042d58475073e1efc499835326460f141fb9527266a591cab541818b9a11d40bb87bf0b56164c4eb839f07960e0c1c68181240e0c0c1568121050d060608583bb2dae145206bc7e105920f2c3df87cb032a05dc29380f509ae06d4457818f0f02275c23a85ab11a61c0438282f5192a0c0c29d83a9088a419c875912b2252023c05c80630c9a1d043bb948701ae206448d410f819e1112075c07f1191024e2e290b480ab024c01f805501d62fe40e989d7171216a41d087bd02ee173c3f3857d2aaa382c16486a10d7613dc08786090302037407181a329f61f620c0c5cb0dc24bec05184fb0ac2449a087c5a92aaa1aec36686a10fce382c4eb95fd115e019430481018dc20bd421294ce81d7074c02a85a90fce15f4aaa818102022fd4075810f00ad060635085b3170a2cd4375823f274e03f427180cf0b9612d2087c9d70fce04040f281810b2e37d2075c9d70b52555435d86cd0d4215f43f385b30b8e57f4457806501d62e1459a86eb047e4e9c07e84e3019e109436f40eb877a04046fa82f5084a165c4a994ce80ab074c70696e713ae51bc07583bd03a6452c44a86e10b56275c1cf81770b9611d427f813f2c5a24841c181210326068c0ce810f0b160e34136932913b601520c0c3bd13de537444a8a350ed21b841e1835303524d4450f80a2827f0bd4b1640ebabfa22bc2e383b4814711d42e584dd2bce13ecb8f4093839600fc09f82970b96120404980eb00ae166c48e88d91072028c1cd941b030604645d540a3852e247446c88390f7a172c0bb81ab0146396c0c08cf483571ef45a28bab0303131441640a38b9611d40bb85a90f7a164c28484810afa13dc48e88dd10022364404883911ae230c2d8859b02da338c4f181190302586c96d851d01460d843a8934b267e0c3c49d40eb8f0e2efc2798e0b09ee247446d883111ba200446c88091072235c461886b0b62166c0b68af91cba142c08c81812c364b6c28e80a306ba0d641b0934b061e0a5406780eb03550c3e30f850b0dd21b9443c882911ee23b445586b30e821c74b83852c812711d42e584810b3605b40bb87b90b660ef4270830f0f7a16a42c9889529ba175428486ed0dd623649a5883910120c7c3b58565023206049fa851d0126187c21484728acb15f42b2431f93e2339a187c3bd0b3622543758e08852f172c0bb801d08ea0a5c3de85a90b26142418f8ccb047e0e6c2d484750b360c3c5d5892d023220f441d883910ca22fc46c851d0a3e17641f6875109c64cfc42e84b6861f16a400e847502fa0c3ca0d86a1107223642ec89a909c613dc71592b32e2658fc507431f803a12042cd816d0f7216cc1de84e10aca2254a6e85d526961bb437786eb11b22d044ec8839101204640c0851f0a3a028c3a0861f13d10a5e00e817d063e2efc738829709ee225a2b2ccdf13de2cea270c3bd0b66166c2ea9417112a23643758839125a2e9a18fc01d0b3613844f7831f19e513861de8b1117750c7e1de859b283627bc41b8839232a23642cc413f82fa0c7c01f813f09c21e1c2b284ff0b3633dc48e86cb11b220e44048e5d0a1604640c0851d0142285218fc5cb02ee255c18f4565877a13fc2e5859b112a1b849fe892101c633244a6856e89e716c4a0b8bbe89c305dc0be85cb04aa0c7c3c385b1123a505c46c896b175104fe01f84e102ee172c0be801d063e33dc09f8b89283620e446c89a91bc513860bb817d0b96007418f8cc902ee16cc0be85cb003a0c7ca0b8b8689af0d4440644718b2e34f21c5c7bd14650c7e2d483a11dae592c02a831f070f0104949430f847e25d214bcc1b19ee506c5df4281aaca07020b0cbab24322dc2080c9ef127e16543509554807f074c0b08101007e2d1c2be87dd165e244c5ab94d70b66092644488c1120e2d3201fc10102c200fc1d782490fba2d7c5b48597162109261d781d30afa1f7414080570b6209245a283930ace165c5d5428183a616a43ee95550d761b342be851b0c4e09245bc918911125b2c2788b952a66237c50742498b664ef4475892f072623044838b3a8203058401f81d309ee040412489f1102e15f42ec875111b233fc41c961d25b6))) (q (ReplayFast.packedGroup 6 0xfc46e88db11c62084418880512b6349468f8d1b02362a944db834b019e526c68440a3a656009c2d9800b007e028c23880a51a4d028e99580270b66002c01f80a31a7634942cb80a587660642051d32b007e0b8407a81cb00aa25ec164804b004e28ec2d9800b09ee176446c88dd11c62024400880512b6347c68485972d4a1d44557835501b21aec119823b2c1603ac0514055a656009c2d9800b007e2d2c124895a807b002c0c085b3265600fc27b85d711b220e402a85b3076625da013d32b001603d46a6803f01ea2d5c5228d288017173c0dc80270b66002c48380a5135203d40e583bd265600fc063803d04c2015c07b86e1142224c4402895b07d2376a07bc4ff0b9605dc45e842701ed00f607a81cb2656031c3f396db09fe009c2d9800b120e02944d484750b960ef401f856909c2452c70e823f072e1a741a4834f11f622046e094cd007a465443583c30dc20b2c3e892fb027e1da406781410689031e01385b30016241c05289a901ea072c0be84752656172c1de803f0baa17642b484e309ee396470d8df50f7a25ec0c788fb07220d3c4ad857300ae533401e888109061b841659195146a4bec3e883c306aa03743b488d48017009c2d983bd11ae46543e986e1265603d40e585cb02ee002cb6d87e727fa038c07b80c700ad03de49084ff0b5611d4549879b084a164c1b3850f034d031e01385b3077a235c8ca87d30dc203d40e5932b0b96248420693fd019e00fc471880512b61bb437787d111b22024461886b14761dac8a58a671bee332408d88e527ea08fc09c8755051e17d442f88988017009c2d983bd11ae46543e986ed0dde4cac01f88e3100a256c4fa88db10622364404886301ea072c2d584750b960294005817714be37d42cb811b1c121ef44bd8593198e142411f83970a3e14743a887530eaa2abc45586a123fe097c1738aa526ed029699580a50fce009c1de85b3007e2e1c3638190814b009c1de85b3265600fc052859703222c145c240a5974e18845bf40278b9e06e40b7932b007e03d401387e71c1a39740e983af07220d3c08d85b11336015c1f48e2c8103046c07b402782de4cac01f80f5004e38345228e70804f1ef407a81cb0b564cac01f81770b9611d44bd85930a12009c02b818f0102382c72d8e2b075e0e441a7889c810303d4995803f09ee176446e88db11c620844188805018e37e46f1811b154a26dc1a580cf2936369a013c0f5004e165c6fc8a451cb5009e07a826111b2237446d88e310c620244008831100a031c6fc8e0b1996046c07b851d09ee08fc1cb87510ea6020455786a1014a097c38c82e50dca1ba40b38133004d05be995803f04ce05bc07a8b1713ba2e22133c26701ea072c995803f177e2e2408e87bd075e5abc0c788890fce2e5446086b11779099e995803f0b62099a0e9c0f51c1a074c72e426781ea2e245d581d3875e165c0c8416f81ea166c311410f8dd613aa07ac0f5265600fcacb81d281eb03d4b7340f78b2e264c285896281eb1f8407a80f7069e1f74087805703a60f5c44488c1135205bc00a8e28821f005413396d904c103de07a87dd17760d3c1eb88891182074c5d489930d62015c0b78b9281eb03dc07a85ab265606d43f087dd079617340ba82e10f7e11d414a879b0a1e01745c38e090b561b8427b85d90c1223743508821021e55b4b4492170802064c22283731e2d03de99580570fba2e1c0ba87e103a616ac23a82950a121f742d88e0903a6452c2ea88db10622374400882111b220246fb811b0a3a0fb407b81151b4903de2d584f7078a1b8438c86a1097a02fc05080b90a4a03da087c0a1017e02e408780f68103020406983128c7f1b849a345a9978e32fa168c2d10b5118f66d28a531bed015602a8bd28c47165c6074621872223aa1e2c5cd0789187e91d94468a5b1dcc29642f1a71a0bc2215c5fb0855186e3838afe8c270f0c32b45f382ee25e22f7c77d15d9035e08680d68bdb250c09445d382ee2a422e8c5c311951726390812a8b8b0c8c521449b92f6126a132c179128d00ee01d82648b6b1de401742e585ce0b9496d45a9952a2fa22ccc2df0a79165628383dc8afb16cc2be416f82ea16ac14a850f0b921efc23a879b0f0205bca99432b86ce0caa2bec3b313a5015602a82f71a3d15ce66f8c9111d6338a2b7d3410c72437a2b6d09505d645f22b3c257174115961d783b317b114ee90c918d157114b650392188983170c26082bc89f7383409e8da489e7314c643921918f913862cb8ce089bf28341ea44d7a612196caef425d82f60972168c0ad05a1036e06d932a89a7005459644c5a336132225ac5c308ea298206dc1d305c20154ab480da890b10e48b74473a0423f7c295900a854b2bec88d40e18af64eca06dc2e100aa173c06d80e1126606e40ce89d70efd03860dc89830ec61fba06dc2e100aa565c06d835705c201542e781b9063e275c2d5839f0fde1ef43b1878f054a0f1c0bb94a70b9611d4b2a83832636579a06dc2e100aa565c17080550b9e5b9c4eb87ef0ec6036c2e796e70fde16acaaa86cd0d4212d4004876313ae11cc293856105c201541e3957f090a0d5c42c878f130a544c0fd818701c2571ca5340e18dc216ac11c94870cca19c427185d911ba200438b896f03ca2ef206dc0db01c20d5c42c44b585c2015407382e100aa) (q (ReplayFast.packedGroup 6 0x28ec2e146f58bae06040db81b90b5a009c2e6897b05e617d4073859d09de13fcb5287510fba2abc25f86a10b6e4e9a1c5c0270b9a06e434085270b9605dc0c0838b0bea167437a96a50ea2126c3ee87e7155e13fc25f85d70d4216dc4b846f5830222ec8ca87c714c613fc2eb91030b871b7425f42b78b861fa46c9400b80160ada379c00b2d451ba6005968e8dcb002cad446e38016542a36ec00b23b51b3e0058ade8d97002c5b946c980162d42363c00b186d1b160058d468d87002c56b46c180162ed235dc00b1cd51ade0058e408d6b002c5c146b380162e6a358c00b1a251abe0058d548d4f002c6db46a3801636aa34ec00b1b411a5e0058dce8d23002c6e8468b80163862342c00b17491a060058df28cdb002c72a46698016395a333c00b1c41198e0058dfa8cbb002c72f465b801631a232bc00b18e1192e0058c428c7b002c62e4623801631fa310c00b165118260058a568beb002c6f445d9801637722ebc00b1c0517560058ca68b9f002c5b145cd801635922e1c00b1b1916ce0058d8e8b63002c6c8459b80162cfa2ccc00b1969165e0058cc48afb002c676457380162f222b4c00b17f515060058b1289f3002c27c4525801634da28ec00b1a8913fe0058d2289ef002c71f44f18016394a275c00b1b9913860058c8089a7002c71244bf8016381a25ec00b1cd9121e0058e428907002c5dc447180163522200c00b1c450f7e0058e268743002c708434980162e3a1a2c00b1add0c4e0058d2c85cf002c667419b8b76066a172c5bb07620d3409a80a7246e0d6c9d842bb8bc2164a14dc6c52d050a564e783c10746091c0ba89cb058247240fc835513420c82139c2472cfe4702133c00b0bce3812130d0cd00a226ca0e1c1c3097e0aea12fc625259d0926202938d008e3f32113c501124d07963e087c300c90776038842c83a7133c29c41cbabae56ba0e2c00b19dd069e0058e6e832322c42914181801638120b7c54102de45dc21f916082df110c60a40f19fd243f4078903882c3002cb594075922e01d48f5413f874609cc14c827a81ef170c17f96e92c4903d6005958e81b7002c5db409d85825092040c3b114da0f5202ac5bf0b2500fe1d983de807b002c48740278016027200ec78929b100562f8806480175b9c07a81cb00164cacab4803d2656009c06d800b010200542d983b3007e238c40294d700aa0074b5891891935015600a85b3007a0ecc040803f11ae46543e986e111c62014a6b932b004e036c07a81cb0016015c0f280f71956015464d40f7804e036c07a81cb0016229c8e48d58802b020401e800b01ea072c995802701b6365400a8a9b2d6201546cb40eb83f21a1c11b9529011617acb4d8028810300f4005932b078e009c06d80f516d22d7c2d983b30b2e241c44a88e30dc2201407394d723ce2cc201ec0f50b9e1fbc06d932b001603d40e5808101b6009c00580f503964cac01e805703ca01546a840a388ea4bb201fc02701b6241c2ec84f71afd00f607a8d6a804f03d40e58027007a002a013c9e5004e0e441a780f5039616ac0ba800b007e16cc4ad94cd11121b844608907014603ac63d85c708ea529c073852909ba533c00084c281d7028c06d80f50396002c2e78081036d028e01f85b3004e256c44488c1120e22048ca89e501ea072c00580571476176407b80a301d613dc72c40f781ea058427b8dbe81d7028c27b805518f1028e2718ba7164a13c45c68475294e039c47d876c807f009c07a803f177e0d3c07a80151ce100fe01f8027069e2794051800b01ea072c06d8080814703d42698c8481035ac4052403f804e0d3c02b85b113a203d472d8015175500f6ab4932a804f002c07a81cb004e00f43f3863d2ad2318201ec00b004e00fc2d9803d1bee241c46b82c5090e0c04630403d8fce009e013803d007e16cc005808100ae03ac7048da5229637dc31e84f70bae028c63040eb81b603d40e5800b014a4caa063c3c7074e1ef40ba8aaf000e1d743d387610f56263c16f8599071a07f41268233046e0a6c0f08444814b171c1e383a70f7a16ac0ba8475031e529c30d879b0b2600240a481c50e8e0d9c287956d0c5a14f2040c027007a00fc07a81cb0b5605d40058527147636944b78d9d0f7a13dc0408a810ea2312c55786a10c121b8423a80e70b96261ca53402780164cac013932b01ea173c3f78527001603d40e580558f7a16ac0ba84750b96529c2c981410742145435d842a807b00f401f80550b66002c5b58b7f0146241a02ac03d163e2dac5298b7e807b00f4005932b2d62047201ec03f14762dac06d80f50396002c02a8b7f01021d445c388a700962abc36686bb038207e401e835509da07844e1405596fe00fc2cb81dd163d00fe07a803f0fce383201fc03f01ea002c7058e0d09ee01546d389e518c637e42ec80a391b620c4b0884e480ab002c2e780550d6a015a02ac0f51c1627946318df909ee176446e880101ea072c00588a701b6012c0408751155e07e41aa86cd0d76036411b81c103c200f201fc0f5171100f61aa80130eda4fa2013d6b100ad002e99580270fce002c01f84711a4e0e441a7857d001603d46a740278146009c2d9800b265600fc0c08055007a029469240a380aa4cac07a81cb004e173c0518057018e089c0c740c78b66002c0638907135234aa063c00b2656) (ReplayFast.packedGroup 6 0x14fc29b818b01460db41a285d907021a8c0b38831110a2ae21b6c55d009e014402187af0c6a141c1b687b304750db639d8634852706e40c5817703a6157418f804f00a2010c091836d0f5e1ecc3d480e7019e08ec164823703da0a4c1c086352966132c40b8acd0fdd0e061a2834f0bb10a4e48a85d908020c4c1eb888109a621ac3ee82930dd60f7a1b6c683019e157418f8111040a048c1b687e709a6060427180850b660d3c4198aa486db0144021863506d71f9c269431f82465a640dc85c702ee4a24227844503160c7c34f855d00010c7e091844f251225a400085d285c70b241184259815a02bc2b9420581b606e409185cf0d6a0d3c1c887dd09060ecc342811b05c6529c36483d11102220c8ca82590d660c7c1028348863f1f9ca9985d50ed24f6212cc1230b9e1ad41a787dd05c6529c24183b307220f44440886b0d9225ec3f3859b0baa006c12c80cf29361b2a102c8ad101208143f385d485c7048c2e781310d0a046c35a87dd09060ecc1a788352d5d048e09187dd007909e61e3948d0889048e0bb8123078e529c07381b92d620c7c0988149073e009c35a86cb0d660d34372825304f2028417e859b07260b8c2ea83d30d5a2204441887110c6098c11e836b1fa21d2c19042e3804e0ab63f380da84f326c401e4253830e52343024123804e06e409186c90d6a57f401e85ad13621d8caaa80a10d4227dc2cd8a7f04f20bf421284170621048e28d86cb0d6a0d3448984830d92171c0bb82530a8222bc09182f5007a1ef42d687e72aaa175435086eb07ae2204443919510021f3c38c876909c615bc2c9847d005206fc21388d084a7146c36586b5069a244c3d28684849b18541638ae682e71b343db417188ea15bcb8940c7884e1362043c6450b5a172ca99841b0aba050c17e96ad136219d42e4400f8e1a1ad401385cd072e06e4007869d06961b743f784bf0f7a28ec02b86810236021c27f83cf04b217d4417818f154a1762043c1b90d6a009c2e6870d0dba1fbc007869d097e28ec02b868107721ee412a804b074e1ef41668e93072e05dc1e394a701ce02940a185f5015e1ab4277859d0aea08f41c6833505be25cc063400f830206e435a80270b9a0e5c12a870d00961f7425f800f010e0e040b882c909fe1bac8648f5306aa56fc882805705c616dc3cc417181ce093434781e106aa252c3ce8ac4810f003c0dc83a70f7a0f0c0bb838d010e529c0738af30e85021e0dc83a707861ef40bb838d0596003c3ee84bf0f721ad401385cd072e095438682c909fe08fc37583bd1ea6129c0b8400f8fba12fc3dc81b9074e1ef41e186b5004e17341cb825502ee1b8400780cf01ce0ab427f838d047e0ef404382cb0ae20db2007c6b50e1a09540dc802700960e9c3de83c31d264ce40a3800f05920a741aa87030e0e0cd427682f90ec22b143da81e1011a114c22f97250d1d003e1e193390dc21ad412a81b9004e012c0b8800f049a0aac34781e11495003e34d800e82e31f7425f949b00ae16dc1e1933904aa06e435a802700960e9c3de8e930b9a0e5c304817715e60e3419a82b5059613fc3cc83bd010e05c40b98f591e1a170c069876b0ee21a940e4400f84aa4cd412989b1001e4a22075c35501d50d461a88a7c87e705b41a582cd07e64e723afc3b12b4652521ced145073a454438a914e873b45141ce871322990e76388914485af0e7416b875f06191d6e21b9018890b110c242475386de55ea31ac7531492293c31a47598a725baa3abce2f1b661dcc71a45a58c6616923a9ca490ea610fc218900c8ea7401421c91568d7b0e9435e8a728d834ee420291a91a1513de27b87e91c8903ce1ce80f28bab1b043f48bba89270ecc9f3444f8a2204aa1b4c19515550bb62eb87e91c1106962f595c900510206b79899880b706541d983c1115207e42ea81a51662020464f80cf1efa0bb4072819b0ed20d1c02d93e8834b0da422781a50ae5113e2dd83b1072a0f544409199232a56bca2c93c313aa1f4a1b4c70d089e015c3a980cf0e9a26dc3a38492834b113c19181a5019e0bb44db834f166106963c48ae5133e252a040c75301020ec41b4819b1102009c0b083d481030f042dd83b1115207e464f8391069e5abc040897d138e220414e8131232a06948e347538b76015c43e8137108e55bc49786e127861da44a5444f8766206c410844f110e53823a6c3b12a7653ba3a3c73f0e9a1fa467485b70e8e15ccb78875318522d0c4758c970766560c1ea8cd901ce256444047538e9a1fa42db88eb192e0ecc09e8cb905a60d4c1e08fdb271d1d1e3a687e919d21d1c0d68c29027a22a465c47478e8e1d36013859a8e8f1fa46748c97220606b44978c29108e5b0a39fc57d0fd233ca2b9c5730fd22f321afc5b706be4f0a24cc0d70b25066e2ac850103350a2609a8ab909320a2233fc34f023628721b5c23d06d619fa1ecc0fb07b205fa39cc4ef2c3d1cc623a84fd0b7e202c31c84dc8e5313f42d188f328c91c962fb91068e43168c9944717a16e450c0ae9096852f0a5c857470984ae02ac604470599ee39c43568e488dff1f7c63a46f9979628c460246f5870a00cc18545c38dd62494076802710c20e5c2e6449b8d96173c51d84828717170c0dc81b7004e06042e686f90d3a1f9c2eb849b07161bd224dc8bb232a440c24d84fe8df3))))) (q (q (q (ReplayFast.packedGroup 6 0x15c2db93c30ed60d3c1c894cd0dde1bb444288311106202443587ef06aa1b0c0f68201052215f4164804b047e1b9c860828f01a2034c0e442918bae081415b834f07860d544bd84f109ee142c08d859d02ce147c0988751158e29fa136c18f06aa081425e85d7056e0e441a783b32d5e22048ca85b7299a4f0c370876903f209361e18341067a06743a142418bd60cec01442318fba1aea102c0270ba9074e2eb800f0b2e1ad4340838b03a507be51d869c83a7017433141bfadea12143ad900a836b44b4388912e8347168c23a8054833f01740db4193a9e61fba0c7c05d00ad062e22d81a682970b14975414984aa1c242b3414394824272091c2590b5202ac5f840f5a60e4d7a064ca410e46421a03ad0b3227a057c805405d80ba1f9c003405d82460814003805d0fc20fa4b588075030102961a6834f0d5d01d6372807480bb048c2d98205000e1f841f484d30302021c1a7805d0cd9021e04384ff077a12fa043c3b3075e11c200ac3a32d25001e1028123000e1fbc36e8781036a4fb43708015010e1ecc05283af0d8902962d996af110221ac36283f100e9021e00a8205000e1fbc9f686dd02461cac371807589a616cc33680f500bb0e4444e40158372001c3f781b50e024fb43df87810316048c2e38527085e106c2ae818f2a66257cb5693090af601740f78611002a0e8c36d86e9059244b42049118802b052c1e5817707f2064c17e9334800f062c0dc81230b8e05dc3de83a71362001c1e394a72d62050c17e80a510f6005420d855d2d5a0b7c1c692e1012e07bc064804113d900560dc8123000e5ac4052887b294e05240c589b1040a141c98380150f661ebc29f8635068a1a2c1c084010742046c277908a802b001ca538149040a062c0dc89b1260e048cb5880a50a0e21ec17e814301ce0f1c05087dd0b5a0e9c3de85c702ee005498085450b2611ec26686fd155e1a8436c85fb05f20b7c0b7838d068a176434583df0d4610041d082e7047a0e44372859d0f720b342778574802b001ca538149031606e44d8930702465ac4052850701ce0f1c1d387bd0b8e152c3d0833509b60a74b674007831606e44d887dd0b5a1ef42e38177002a11d40c780b9014602fc3cd8009037e0d9c17a842702e212b40038aaf0f2e154a00ac18b037226c41d381230b8e0054212878500ea141c18d800704da17a405e82fd0c26153c46881a315a901d63c285ff031606e44d883a702461574043953325464cc40a58290802b062c0dc89b1074e1ef409185c702ee005403a841b0aba021cb56804b0592074c0a5819f033a0b7c1c69331266a2bd20e9c55d083654cc20b930d0f3a4ea200ac18b037226c42d685c702861cbc16e956708f6005203ac507031606e44d887dd0b5a1ef4091817700ea08c400387af0f3e4a54a3c95a5048206740e989610ba10906a4d94628463141c0dc818b136208c4574842706fa0a6416496ce8463062c0dc89b101c60674983829912c901d60c581b913621ecc3d58aaf2b4a01d4071819d260e5b3203ac18b037226c43d58aaf2b4a048ca3c87dd252a1ecc3d8949b15d201d41be8234831706e40c58379078e0f2c1188293084a090412687ef0f661e843d585ef155e05cc31c81a3033e1652126c241068e08c40c583ab0246044410287e709a60c1c0c583c30372048c12082e3078e0a4c48b842512da08c498a837b06f20b1c126832f0a1e1df4095898f0f5a1d3a183c18102c2266a120c2e303160f1c1e18293122e0814091896d04624c5411b877b03720de41e58425009e04ac12082c70fce0eac088818109a6058407a899a84831fbc16485ef0c8a0904003898e85c7062c1e383c30526245c212812312da08c498a83cb06f206e434187ef0f4e1ec42f78a7f00960b8a149c18b05261ebc3ce819f0aa50a4e091896d04624c540c583cb0b8e0a4c3f781a32c52433426986350fde1cec18342938316067c0c583790bde06e4118800907960f1c09185c70fce153c2c4844f0086013c02481a321be1604283914723a625ec21d82c9046908c60c581230b8e106c2ae819f0a9e154c288879d0b91062e0dc85c7063e010c02882930316106c1f489ed2d5a19ec0f787a70f3a54cc11887ef00ba1522118c5c706d9062e118836b040a08c4149831f00920144021812303720e0420084d30b5a1f741ef818b0ce20e842778397079e039c26a83130dd645ea1e7d65104090e5e10285c7072e067426c84ab20890e5e20b91408637171c1fa8aad033a437a0c5c23103721764091838108020f5c443880109a61f741ef800105260c7c02480510b8e138c283818b08ea474cb5686a102e61c6430d86eb062508c6149831f00a2010c0dc842f000208c40b7818b093d08c6102831f00860a4c3d8823102964c4410a856a846319f4091831f00860a4c18d8397084a1e743d8804f12da06e42e383cf294e2b0c2a881890462163416443cf833a06e421782050636000418f804305260e5c0c58049010a3f4cb2880ed1f9d0e5e3ce87a70372171cb5685530cee19f447780650fde0db60ce86b9155d0c6e149831f00a2010c2e3836d2d5a127c339867900ca0c6c39b918686db081418f804300a20a4c1b681b903161a0c0b7418b82ee131c99c818b09850db60428e9a85271574000855d063e04440dc812302ee0a4ca4d93390262) (ReplayFast.packedGroup 6 0xecc1e981b70296120c06986b507661c340648881232a1f4c02d80db0dc21b2400394a701ce17cc199874281931ad42e78391069e067c08e8aeb0c42052c24183b301920f4c4428831131a1a120a5c7dd01b503262cd86c9055a036c35a85cf069e0f844409195014e016c3ee848280b74ef49f1801b81a61882005c39f03ed002600580090bb1002e3f48de10013002c00481e91c59002e3f1800a801307a400581c3029600240b6801b00b6220c41c80c902e22c8461294a918cd05c600583950e92586c1ca8b8d199a22cc69540c982da016c441883900360e5400580c918d61d2469888eb0ac6060c08c8e1c8193002c36980c901825192064c00b0bce1b4c1d285a30d824ca202dc3952c85006e1ca83b313f6002a004c14b0766002c0f88869049e0024aea81c9191e23f4118888101925abc02d4009840e002c4348c250766535c4418863110221ac8ca83930e1a002c0ba85a300021f2c2df84fd034605cc619801b019e00240b8417388ea0e9c0ba800100125c2c25b86a10d9a028405f80b904c608f40b980c92432015c25a879b09820d9a0b9c3c1071a272c16c860f02e5093e0058869040e2cdc59081c98766072400541f197260ecc005820718d608c4aea80c91a6223f497b888129ae33420a5c1e903e205b45c9814b1c29081e0d6800a8297002c0a581ad18d507c60f483b31726560c70a41e98fd2002e0db800b03d20f7c0f880c90a76017433341f186d606dc00581e907be0eccb578881232a029c00380570b6e440c3e887d306261da437080e7129507a63ee84d283930e4c4fd41c38fda38a20d8c1192c66586a0c2c491091e423a0a5c1850362052c3f18e2c82970ec42dd95d50462560c69880c902da052c6b88391069e16bc4be8493299a467402b81310ed21b84067855b0bce0f720a5c1750e1a0c8c1a98285007e052a0d8c4d3030b06540c2416d97fa1fa42b4414b8fc61d1c66940c99b5e1fa43514079842e032410c966900f1050e34a879a80f30cc410b80c90432052c0df816f0a8a01e402e92a728b6050c202805d014616ac0d8414392923eca03cc2170432052c0df80c90a8a05bc1988079254e516c2028001034501e610b8219029603240b7833100f20a448f5821101ce06b43a4816d19e209e402880812de64bac3f483570e46050a0b6c7492719052e1488211066201e48f58217038603240f68131068e052cacf854503d207240d6874903e20a240b68b6d17ce280c6d441f18e92039c0bb8b7b19e2032c45084cd00020aea0b6c3310386085c03c91eb042206b43a48293040e07b4098834713e605b41ab8bdc82db27cc1dc87b901ce05dc0b6839503e20b2c127800119e2560c06591af1ad90a4e6d88de3172a2ffc4ef8e16839304c40f683310192070c0e48db106ae35cc4f98de2839307a448287e906ae36bc1a381c9064e21d442395af18d507261ad82cd187e07246ae41e9868e017432d83df0d461bccad7884306ae21cc9ef8344829703240a585c70f424c0a0a5c14b066201e40e180c903da04c40f48769052631340e58db085270d1c196887510e6211c44282932b5e418c6f14293903e315a0a5c33100f2070c06481ed02961e840f4414b82960d240d68b0a829701e414880c9066247ac0f681310296039c255925e8297009c0a542918192198432f84d685130eb41d98db0849f2e545b68b8d16160ee43d241e9829e042c2a685bd0cb60f7c35182e50bb1070e06481558fc205543f181b682ab1f8c003414b8d4617644f9834481930cc4144891729da0a443f483310512245c148821100f23d2c0e1824f042e0864493846b0296082c330921102aa054c9a981ad0f421eac1ab944700ca0fecb378cf104fe03220e1c289042e0864493846b02960cc448b82110cc201e431781e902aa054c9a9810b040e068c30b414b8662245c10c814b0fd618bc19889170422054c9a9956911f2513c0e142918512085c198891704220a44053805706ae126c0a980e72ad223e45008cf085230a241088331124e085c10c846b00f207b41a3870d1e96015c148815502a64d4c08585cb19e21fbc0dc87bd074e16b446742918262120c29686ca8513086419881ed02620d1c144821708d20a4c148933d035a0a2410c821708d20a4c19881ed02620d1c14e82c517fe378c1ca93451c3d0b162968056853b1fa46d742938432085c2348289066207b4098834706ae1f8c35183450bb20b341c894268523199c351852d07bd0a2610c8217037d070e1e386fb0385044e09982cf022614343f8426d83ae0b5a118c5bb004107262dd897c81a716dc069403d807a1f9c053403da5821a5c270803d0b6607240538a3b0fc2069a102c7730a8e0d6c24941c980ba0e22069c05d0239029e118851d0392175c1c880d309d60eb4b57888110e2081431180a7076e54c425e420581a613ac10281c8846307242eb80d309d609b4311820584620812136c1c901a60a242754205897a28ec003865c8393081415b40d3836e08c406941938fba064a069c1b9097a1ee41e18205056e0d542eb87ef07220ecc1a796af1102220c4429195101220c4136851d000e015c2db94cd27861da40698341067a05040a382cb03920b241488a8503c20a2e33b81d9046d072679f828a81a712f42eb83b3040a0adc2ea96af11024654136851d000e)) (q (ReplayFast.packedGroup 6 0x1fbc0dc89b10b5a1ef4003817702e6529c0a381410a2a0d9c2c9847d01d601a40e685070ff1062e01e87ef037226c41d385ad002a17c405b85eb06aa0f0c0bb82f301c60c0c0c2816b85b20a0209cc5b70766463c9e140878816057a01ec02d007a1f9c2d9403d807a1f9c0c0403d836e0ba408d834f072200f41e180070fc20f5c4408883110a21ac43788310fce0c041aa86cf034e021c362805d00ae044c0c585b702ce05ac37786ed092604c409c80830ed21dac99c833f0682033c16581ed05de0a3c3aa824313cd0ba63f3866c807b1c3401e40c98f5e0322173c7b30f4218aa0c5c18b03010b962d192b485c707340f484f685c30f9c92040258c9a0092148c3eb05210b7e8ac900f036a45a216ec4f703d2175216bc5e5221d0b3e0e585e520350b1e2f29124858b13f439042bb8a9a1e7406d42b3a136056c85d42ad9f3e06447d842ab8bce057a154c83f0a5d0a7680d81c322e100268b1800923010a6e0e59162852f1be42b986ad180d0a4e1ca83930ae5045e08b8572852345e48b693a521710a268078a6920350a0e887911b03963fc20b4c06902d109e63f2947a84c705e4b4240138582004a12fc47509fa578494b8a0a80270d543c5817303f2004cb0a8af70cee1b42052c0a50d3a0d2c2e6425d805a1aba12bc10b2bc509462de91990f925162127c42922fd090683c905f0a5641ba11ec035035d082649380c8840f33c40034025804a0c9447342038cb23faa0fbc929118a1f4c31f852e83e30e5439c41ef86c245520a4c6db0e0a052481f41eb885e19aa004c441001107a62748008839b13d400441cb887e00220e4c43d0011070e21c8008837f10dc00441b5886a00220d5c433001106a62188008834b104400441918886002204ac09522dd052612b8148831f0f0c12041858786069200ec3c1003902069c6808083071c7c12f417b858e0a6a0b9c607085505c61bb86f482df1fa4016412d83ca182a092c1e50afd03f684c8185205503e631485328033006409240cd8efa2a8a04ad0bb0a564612042c7050396014a03ec0850206157c07c807b0a0211ac0288029019a5a642d381ad251e02542de807d0f6903e62af809b8bce036a042c103010a517a04ac103029e1e249474085820602141aa8094810b040c0428095835a578a042c0850f1206b4a5d4085835a040c021812b00da4a3c2de855f0f6a1d442d387ed0fc61fa40818043005201fc088813105c20e7c191830900fa153498485850a1202140d4841304660eac1648255016e027c14180cf0d42179caf08461151a1b8494a83ed090218ec04a80f916550256293842f012a026c07c8c61190e31ec61c80fd232a21ac9de96750ac6064207ec88111762054291835d0ac603f207cc197033621148cc8e0d0356353a04dc4f9116e22d445c884d248a23c4923866f21ae413c01b81cc812b03e440d8825233224240cb8719190502160bd820115e609441d4407d8eca05ec21085450752079423f859280d3021400440538dfe320a002c00500d2014c31b800700fa522c205407d80d2001c03e809501361f8cb05409b80d21fb4003409591c201a400385bf0c6e014c93e945b27021124002820b0aaa181c34c8e73020e042c097407d800a01a401980530c6e0254205945b00fa12cc1ac8007005216fc1b185130d12522a04ac069000e18dc029840b0b7e18dc029803328b64e042248447041e082400281f9012a0ac4155855500fa026cb3483210346144cb2a8935035d026e01994e72afe0ed430e4095888e102c0788094800b001431b80530066516c03482b301360aa447093750cc204b403240f1a50603c40da412d85fe144c0d180068137001415788e10066014ca2d86370cc212bc073932d05fe144c08681730a7a18741cf81ae800b4e0420d803300a6516c31b820f04124e0410588e1000a026c99684490aaa01f4096801f260a14543a287b4825b00a4083812e8137111c22485550b4612bc26a873d014e05bc1ce4005922e014ca2d93810892082c31b85550412060cb6780530c6e00cc081800501362bcc182812d03d504be097817083070abc19b891682e7144c26a86aa81e34a0c38987152261025639e948b014d01a603493810892082c10490fe80d34e0422384490c6e155410482a5012a4e04223820b0c6e15541048cf101e2014ca2d9381041218dc2aa844904165b3c0b7819d00d24a248408304812b014c31b8095081504be0978296812b01f40298095005200cca2d93810892082c31b8555096205cc097829702164cb20b9c0950c6e4ba417481d7272105260a48cda8233011c08c417194b20a5a0b7d58b1fe105b690a900e82bf05bc23580088297139c004412f82ba057c7eb4119a1c616942034117822e046465140c587762a9c06240db88d206fc00440d38b9a198c0f784be8193119431a800880b7127c004402d804e001a00dc3ef0011001e0a58007036e006c3b180da80371ad424183b301a61b2400d8007019200b42cd839311d6016a069c00701920d4c16981b9073e05d41e092e10792593400380c906a606e41cf82d3061a00cc342825d0b8a0f0442c811d1412051c101850b0262188409781a88193036c36587dd0d6a120c064877302760d7c34240c9831e06da00dc5bb0035001e003805b855a029a003c6b50b9e0d3c1c8814b0906) (q (ReplayFast.packedGroup 6 0x2cc2c58a74836b001c2de85a702ea04bcb2085e70a223a0c15d41a7800e169c0ba8328813b001c0c9811300ba0a540d681a102a6015c04e81a71fbe04ec0e78c3d069e3fea04ec1371fbe06d409e887d077e4664440809d16d65abc5ac41b5834e02745b485af1711069e0d3809d165a2c7c29d8b1a834f2c7404ec09d00d106863f180068327001c089805d0326179c0d087b102bd0686003879107460664ae54193800e0b043e3811300ba0e8c12381ad03424be413d8ab1044a036c0af80df0fea107c0c980288343001c28080070582044c02e81150746091c0d692f904f64704a30822500b6062c27e827305a9067e0038247033e030c8f9419f800e157c1d180d300a2030c32a405d800e179402e4193800e00cc0ba81070346238202ec007052a0e8c0d687c703260174af1806d02060234ae587910a02106c3d18199a6922384b11405d83261f1c424844f000e0e8c3c895cb03260a5416080d7123e01c402e4193800e0a541608115032506567288ad8832706b40a980572156063e09d813718a5062e3f6800683030b0411c414b8bc6001a03ac55300ea015c23981b503dd04563f480068227179400340d985c6052c08d40d3800e157c178405b88ce016a068c2ab000d029e92e947a814b001c2d38175093a177204dd1f3000d020e00385e5001f026c003c00f000d012e038806d082d00f63d787b1025d009e1a9879d0f4e1062007c03d2582009c0cf804b0c7a003c06987dd0302012e013819f00ae02941eb88851062063c025866d022a020a04bc069039a03ea025c04b031e0e4401380a507ae22144188193033e015c0db81b913621f7404b853b022a19a204bc3c7001e0f5c4428831110246540cf8057032a1a44098819d0342116c0b486e123ce477c500404b836e003c013819f00ae02941eb8881232a2214418818f012e012c05387dd0332440c34884e50cd1012e01380a507ae012c0c788830326020c0dc86c5059a06dc00786e307221e4416481c5047e2bc43364097833e015c09d8083033e015c09d80970262012c01380a5036e0ebc05383d7110221ac8ca8193033e015c0078195240e06e4067879113621664050846d25321c44411404b814e009c05283d7110e208444091950326067c02b804b026204ec06c81b9010626c40db80a1032a5514a44408383161382025c0a7004e02941eb819f00ae22048ca808300961f7435b40838106003c0db4083814e009c05283d7110606e4277819f00ae063c0898887100220844408193034e1fbc4d880a1104603ec04180d10333025c29d847081a3029c2779195033e015c881824501a2066434841a7804e02940c781bd0fba069c27041bd8fba1b120d3c0a707ae13bc0cf8057110a20c40b488871002220412287dd0d2e1b3c17d87690ede1dd4a7c86e10e321c6c354827883330bec4f9876f051a06f43548718831f009c052864b004e067c02b83d7001e22048ca818f0fba16ca052c0a5069e003c3254193836e064c00781990fba1a5a0ccc193004e003c0528111033e015c36e813b1551064e0c98027001e0294088819f00ae034c1eb8881110a4654418952f032b003c0ca80a70d22440ca5380968327009c007819f154e4a220c7c25d243216c20c5c00f0d2d019e06a80672a9106160d685590836283c07180e7033a097c0b582c528ca1ca4026880e82e7142c42a416b8a22177a0a5c14b05b9059e86283e519b103be80f965101de41da0b0c2ad1d2d046e5cf87e9000d03de2dc802081d70ec4262819881632e7c58a80b11685036632b800f0d4d025e363800f0d61017602e804f0a02118453d85a702ea025c5058ff3293a5424205858b0fae03dc3f69146812f013c02e850108c2015c31587e3061e2c3a02ec687009f013c89185e7223607240df82d713b64452027d255221e013c88a81a90bce446a027c07108aa4c540d6808d260e08bc10d95cb15820dc41b792a70a960cf2025c5252206121a016d30703a1003e01e800f0326003c3ee802d0302012c1a785b2809700b42d9800f03020f5c4428831110221ac1e286e10f060d5433686c50236059c098967a801f00f4053802d03720f0c02e8097009e012c0078596809f06e401e87ef0b5a0e9c1aa83c302ee17c406c81e1017a058402786bd00ca0b6c075416186aa080414540eb807a1fbc0dc85ad0be21af40e083a70f7a0d541e18177071a0cfcb43819d040201943ae8aaf102e09a41438507040d0366095816b0915012e00387ef074e1ef41aa802d014e012c164816102e6221c40080d903c204ac2458ad104ca1e5c2bc40d984760a1c0e680d8812f00f4053802d00ba25b4b4c81b90fde001c1aa81d3058607e40b0804b031e05cc07581e1110e0734562880101b101760dc803d06aa00b402e809703a65ac416181f902c2015c0b98881232a0614334811b0b6106162db83b302721f4c3b486e1049905ce1ea83d707660d3c2d84097807a029c01687ef037226c4050800706aa062c02582c9012e01a40e680fb104a242406c8233047607fc44f4097807a06e434387ef13620e9c3de8355078605dc02582c9012d017601e87ef037226c41d387bd06aa0f0c0bb818b009601740b982c9034e1a1c04bc287046607840448185003e025c5798302830b17ac0c2879f1581069e2b0908482e701742e5803d014e) (ReplayFast.packedGroup 6 0x27400481130085035e06480df26510026a20800901fe035c06f819503fa013408c90db2301046606f81fd08ea032429c80a881ff3ef47c2862908ad035e04e80d701fe4574089829a81ff269406b8009084a03fc9d290cd217e427c0ad90bc81ff42fc8c040d78012401c8118629080618a4b87819480130024089901a8013064400480ff02322694a2080d68233064420694410a6a04640a58fa70345046686684030bee052c14840ff832202748bc40d782963e9c054c1950346013498585fb0bee2292004c1910cca00240a5915c8107026c00140778526533202cc363000500963a08024808707bc8bc403b98161dcc5f54003822602740018083217e06fa001c0030057062c06c4003813a044c00187332235000e089809d1f3e000c3e2862d00ee3a4c06b80010daa2b6c34a85930f564504b79815f00e210b498a8545212a057485a40038316010c2fb811300ee0274317815f00e210b410386310c22035c00080d9011a4c1c98a802f0076414401581150db60954921884b10a220ac2a581bb1f3e456485a90950ada5ba428c83db01fe047c83880a90005011682581c920ad010e0c58077013a044c02196f302bd010e06c809d00e2035c089800100860d0c2a594a310924c1c02281150db60464b74837500b250ca08cc6d5259e2b3a021c077013a044c038816d0daa1b641d28119011a00ee1038045008600ea0b6c0710bfe1a54349842d298648f498a89db008a081c01dc02f22fe42548ac87410a3200ea03bce9301ae027408980010c4a1cb408a87b10daa060c34a96f300ee05b411680712882164c2a29315158105b603b82012882164c2a280d902d9020e04e8113030a2044041420f80d2403a0dfc1a9030a08b40df420d803645620e5d23d036906a616f81cb200606a480541cb85be070c0e591548417036494684f683bf04545d4408783be467c04341df83be5912104c2932c8507868ca93e10dc20782103d17d230607248b24201a28244e40e58ffa837f445488d81a9221d06160c2915922aa06fc8b04185830a45a40d59176830b06a40e4916e800f0614003416b82d6001a0ffc2e5000d07f63908006809f013c00341fb858e001a0f7c2cf000d0786128800682330464003407d80fa001a0edd1d9000d074e96c80068347068c003419b8336001a0e8c731000d073e1308006838b26cc00341bd8e92001a0dcc577000d06de3788006836b202c00341ad9c26001a0d3c8fd000d067eae580068333522c0034195a8ca001a0c9d27d000d06062de800682871564003413f835a001a096c505000d037e27e800681af178400340d38b4e001a064c5a3000d029600385bf064217f430f4075800e11d42d18075014a034c7e08fc301924612069c00708ea13f42d181911f5a45fc7d780c98a72445a052c00700ea40842ad911680eb001c23a85a3002201d47538ea903461d648104075800e11d42d180751f823f0c0d18759230901d6003847509fa168c0c88fad22fe3ebc3ac81a280bb001c27e85bf0dbe0a9c37840558dae00ce312862d0f69001600387ed000e01740fe81f90b4e05d402a8005006601d43ca830f0c0e16fc0964075800e0e8c2d381750f7e170424c84948067001c0d6805d03f200140a9805503fa07ec01982990fc64be49a7405ba5f204ba019c0070b1e162402e87e905820e8c123805923822ac4107820d0d2a1b5403a84a1014a057a002c00700aa01740fe87e903f60b043e383a3048e156c3be80c90066034c00291c115621b4420a4005800e017402a855b03fa0324019877d0746030c0028195000e156c0d393490f3a016a019c1fd03f60b041d1803303ca01643018ae30c5e09bc1c2891f0a96016a069c0070b7a0e8c2d381750b261e6c22782992b9503260fd87c70746086c106808d00b2588c9a480b3800e106c3234055800e01740fe87e903f60b040fc87c7074606b42d3817500aa16f42ad80c90166085c10d820d0f6a588c09f862d0a22079456540c9800e16f42d381750f222b8c8f4844f0b06164a059c00700aa156c2de805d03f60b043e382470b4e05d400280df005214442a8854d09860dfc8f1409f8a02001a002c0070ab601741d1809f0d0e474406d80050332016204fc0070ab616f42d3805d0fd207ec16087c70746091c13e800102be083c33e9623027e050c36a4055800e01740fd82c10f8e02cc02a855f124e02340ed930b0296032203ac19f0f210156059809f00ba015404e807480ab001c059809f00ba07f43f483a30b4e05d410d820d0f6a0164b11862d01861b540f2869500a901d600381ad03f2054c0fe81fb05820e8c123817503b607940d1812f01a6057c8e8892300e9034e13e94772a5902ce02e83a3048e085c105821900b2588c06180b301a606640af40d3800e4d24113805a8167001c0698180813f001c0d6805d03f2054c0fd87c70746091c0ba85890b16035c1c682b1055e027c08395cb0f2206640598217043203440c0c55f0bc60822059c007022604bc10d80b30c8e0232059c451268102762f3800680bb01741238193013a02cc16081810cfa0ae415a87a70f3a0de453583208167001c04e85bd0326044c02e82950746091c0d68175036a02cc0669397036e0e3415181b9020e17b20dcc0070b4e05d499685de836f001c14a81ad00ba044c0c9809d036a)))) (q (q (ReplayFast.packedGroup 6 0xa920c8c11302f1063e04f8586803b0d5400e40a38192028a0c2c09f147906060898abe82f7027c4a7417988c206120a1c35704d900ce08980328167050c059416983161cfa022c09f0089059e09688fa82cb037cad8416181be48920aac0df2565051e06485da825305e40d2401581a60052091c1130f69045e1cc83f2809f013c14140fd8246070c08d40f7813a414a07ac35502a503be1a78a5a80c70274b7c403f822a0684346806318ea04dc88885af10864664418888102ca0f5408881e706a200fa031c115004100ee08d81a1294e039c098813f00c6045445180ef007603d403481b080c70274a538147062e04fc09880e70236062c27b80ef0a4e03640048069223641c48a0900f00064c54046822d0426087c9469095008e45dc101806281eb30242378be881df027c08a81a1180e38cc724961d0a160ecc2db883903ed00860108c7701ee36f2010c5b718ea00846dd40c187aa5abc8c4839505262f7c1428be8815305a408d4093813a078202cc09f00b101be6f2818b00dd020674980d302ea0534306929d08fa4812037c3bf09ee02040cd806e8103046caea8d1d00ae597c4548d9a80df02741b48bf1073e046c06c80690372012c06c811b09ee575468e839f01a600b4036806f00e222a412e8d9b02261ec4049407b813e59a203ac1b708ea037c74984d90192036c0d486510c5208540329221097500ee6e080750a4e00ec3ab87731756277c6fc40759cba30346fb83950271002e069800a80b3140caba404b8226403a022c1432aad00c61aa81130022045485a8025831e1e1a008c0090836105a004c7b10012044c04e80db0022015c0c28047011a01b411482e680231ec40048113013a036c0c2804700960232006c115000629040214009813a044c01880c90f6200940b0815f0012011425984a11d2624dc0e28011001a5baa022c009006200943d8811302be0584054403182261ec4012815f00122692012c0090f62044c4ed807103ba4c1c8ee809b0316045456d83e5041500263d8834702260d5c04e81150062002403f822913b6088c038808d260e4c540ed87ab0316000c10380d901ea00bc2da8b43008a00944018cbe804b03f41069438801300c404e835703021ec4089815f02c20024028844f126e034c09440098012044c04e87b102c200c40c08355004a03243c881af0f42263c00085930a1e01360648425084e203c36880c109750096089815f03020554202842700220134201808102f60b0406c91472df236b426e4009822602743d8815f00620d5c004938d219a5bcc021802b0226057c30e8181022a00bc82896f904b615140ea81168013044c3d8809d02be060406480010062002435084bb009a05842c985450f36062c10d82c9126a155c0d740098192044c04e87b102c2060401880010b2615141ab815f0f421eac3cd92170a4e00249dc800d00ea044c3d8821b0422016403d8191203e3f9c0128fde80f7044c159901880b3044cb7c40318302027408a83570f62044c2c485910b1e1eac244807b0062059c068809901de016400440998b1e16442c492f12ace013404c40ef8b1e16442c481a301dd045e5a1811700d23f52077c11301a218740c5811501b2056452084cf039e00bc077806905d63f520b3c07b0452276c1119307010612e40b340318b12163c2c880310346000a022c04501da446a018c1810b12044c04e848900f601e43d88031045203d404640318226062c06880430442216c2668031046908862c785910b12068a09acda7026a318a10ac04d04d5022e04580890051083e1df819a835746ec49641a58f82144c0d1419383de068a075c13701d502d61f381510326098a053c6430632029c18a4049902602d2020c049095100c601886a1034a13dc0d5804104e20f92020c041260e48f4b0c41ab81b2083a0d2c0d90d424a34116820e806303648bd86a10baa4a3411680d9201e045406c85d502361aa43568b87042a08ac11090f9228200bc324834d0061049e04e825c80c7049c8aa90d521ee4dac321806329e1049e0d58641034a4344879812711310976089818484a348f408cc047023107d60788e9306c607d47a7424d8302560421181e5148d091606480650da249a2121c39517dd086e10d9122847f07941fd80008477311c6b4803f1ab208ec07b8d88847735a462381550462365a01fc18b1ad206846cb82b7007e08fc5f18239047508fe09f8c472baa34140d3800511021324655403f8342365c6b482b7076635ecac18be3027e311caea8d05000a32ac1aa803e84770e5462383b11b2e590cac18881034e35ea11ccd69027e2f8c1ca81a11b2e590c44188392c3a36020d4c463035108be089815e844f3f9413f422580f64a1c942841b264e001210dcff10322446a10cc09d2235080634683d483fb01ec06d41ef820e21fc9328049013507ae9ed81a2816302c40f582590156301a0f5c0b104b233620eac0d323e9072e749859283930d8c20541c38e4e2c220dfd11b207a03b48334183a0b6103c826416d8c32075490181ea82bb048c1a682d0808b0114828415b819212ea0a5c0c92565047e00081a282334c1c04d40ff808e072a054c001015100ee01d8c0e801302748bc80090539010e021809d01fe070c08991788087002404e804322d903fe004809d2026010e089829c8013) (q (ReplayFast.packedGroup 6 0x7de11d800c83933a4c0e4418b8316089a0cdc19b001907c60f8800c82bb057400641bf837e0032033c0670019025e04b800c810b062c0424149831605220e6c1cd0019033674980cc80d301a400641e984b200320f1c18b052d014e0c5805283c3062c39241df87b200320e8c18b03a1075e749969083ab062c2b741cf83161c120dcc18b0799063e0c5818e83673a4c91041ab8316451a0d3c18b140905b6749872e82cf1ff40064159ab0600320a6c18b269905164a2800c8287062c945413d8316056209bd577001904d6401800c82433a4c2fe411d8316552a08dd5d500190466749947c821f3a4c34c410983164b22083ce9307ed03ee749929c81db3a4c91d40eb9d2647d2055c0ab001902b6056800c81cb03b400640d989de003206ac18b1ce1033e74984dc818f03ec00640b583161c2a057c18b0db5028e0c58dd28127062c6634087831633ca031c18b182d01560c58c188087062c164402d831613da013c18b1c11006e0d7818b003a010c0d0802d004e009402a809d022a1b6c031818b001a01a427b81e9022a044c04080d90036063413882888103062c72c4027813a00340c581a100860ec408981151ce2352c2dd823101aa541c53289e112de4e7c7be8845068e0d3c1ae83930dc21da443682b7051e33cc0eb82d306a207b401395cd2d0e0d04043837f010252ea016c18b003a037c0d0817501a6010c089802d0d0e024c02b8055026e16bc12a80c302ca009415b816103a25afc0a18245264a145431d81a31f663aac0b68a268127062c08a8063841e39c2016c18b01be04541d88113005a00d402a80c7056e5abc44080931ce101561d8805704ee05a2021c18b022a320a00ec18b003a0bb2012c00507460b043e381b303ae0d5c97c830b0e96193a00ec01d022a318200ec01d004900b623a80df0226034c004803503be061c0f14025801a03acaea81151a4d007600681af003a13bc08a8ded001a073401280d308ea14a450781670e0e1344343823f0165009608a81a11c1a003402b81cd004a11d40b381372ade1b840cc82ff05b20d54ab84025801a015c0e6811302a604dcab786870e2642ea00ec1af01d6007402b80af022611d409b956f0dc206640db80cf01ca04240b3841d0656003474984750b760efc089817501a6525c4c8807f0142026c0ca8161047e072405a810700c5007601280af02ea034c00e809d005a144402181130aa654cc213800906ce0cac04d81cf008e28b2021c1130ed2150c1f18f7c805b3a4c08985510ed23df40678475008a24da00ec1312ade56bc3708847125e52b43b4801d005a14444cb851102ea0004051402dac82066200ec1312b5e211c49794ad0ed205340a28367041e034c08a801d0d42055200ec02d06e20072016c18b0012044c069802d033e010c02a8695013a078a084c00d00d2027480782e1216902be05780eb834202f608a8e0c815f009405e81151bda01bc0578cc881274664049887d00ad02be00685bb077e02bc49289910dc2033c1aa81f90e8655c205ec115017a37b206cc1b9003502f60068da5199202bc06c406f8d5a3322012c00d022605d4002828502de009408e81a11c1a01bc13384fb00ae075410780a11bee01a4124820c804b082c0028175050a075404e80250047044c0114025817a4be40d0816f022600940848153083603ac28b4109a17209d48544025826a083c01240ebabc60d5c50d40d9801a04f4ad98057108a083c410809681770034ac18c1a801b00340fb403d80a200f2052c79d14f5008e0019178801b04545d4800d2c3a20e444183950342590c5df400d962a068409f8bbf02ea2cac0068023041e015a011c18b0b76175433f965f026e03ac5b38b771d122d0c1428b54801b062c089802302360364006809d041900360c58023219a09c420280150019006e00d809d0226456203ac1d70ea5008e0d08022809b062c51c928b02f1008e0848075009a07dc08780a50226037c08c80231102078405d411983ee0ecc58c8b31034e268a084c075009a043c052811301be07dc1d9816f2d8e0f5444081e11655031e749816f08ea0e7c4eb8175019204640d680c70a221cbc0848937135e265a063ce9301be11d41b382ff018d04660c5847513ae03240c3812104a6026c0aa82ff25160af203ac04d021e029403a81af041e25ec5954075840e013674980a5022603240bb813f08ea037c00381bd126e143c28881ef03560d1c0ef804d036a038c17a811900e9077e0c582c92d9e2b040368119248106ae0fb810f076606ac3d281de835704fc08a8b14823b1a840b240a5814a043e08a8bbe814b062c74980df023a07dc2ea83b30b6e043c09f80a5052623ac0d580e725f61b8498f41ab965e2d340d58b02814b043c09f8115162a062c08e85b703ee17541ca88eb16aa004e0de80e7294e0b040098aa70149043e08780bb822a2caa052ce9301be4bec383870308ea1364064841f01763d2c09480a50da208461fd80d6821f06bc0c581f70baa0ecc0d3888129ae0474108810f12f605940e880cf273e1bac5aa410f831617540878b2e842304740fb83b3034e2204a6b813d04162ccc59d867f11522cc2105c0c303a9081e06f823c83ef04545c341dd873e48c20eac1b300090716749838513f9070e74983830615069649c809a81a3044c068419b80fe) (ReplayFast.packedGroup 6 0x4c41a383d7110a20c44438821110246643d58009022a00d4002841b264d001608987b10f4200dc06d8009034200bc1d180052512067c11280b703361eec20581ab251900be08987b103fa04c43d581a1022a1874057802f007200f484c835523d100f602995af039d00e6057811122f215b409e4035868e058c0638fef022202840d6819f0746087401a802e806f044c4ed80f506aa095c9ad4035815e404c80a82eb02790056089800d0016006c00a81cd00d21014012c047201d005600e801b035e002c0068025002a19ec22e803d08150056005800d11c2007400d81af004a06840898115006e061c0c4947700a2048c20587690bf617dc2fc862f007e00d401c8795016a07741ce8015069e036408d403f91c2446c0c580f101b21b8434681e7040222048ca87cf1c9100e608980350f2a077422c812a806f238406981a102ea044c0978ac113b62c3c57082130bf617dc2fc8123062200d43ca8521033e00dc00292912c56559c04c81c4806f02d404480fa806b01140c282a7016900960d08115022604c434381fd00fa2384019862f0c66048c3b4803506220c3c0a78039004a021401b81fa8073599c0c74037941a02140ab956722f2416426f80e5110241d48cc814d032e03bc1ce403582461da408981fd0262068408a83390f12015c0a8823700fe00dc0cf838f074602148bc905901b203943a68c7480672c3c205807b07cd005608991cd2236087c109802f009e4502006c1af0016044c00e801b002a00cc01a81790836007402b801b035e002c01a8049007e00cc089815f00fe0454026821f042600343af803901b231d201cc3d7110e20848a18135215a00bc8769137018e0184048813b026606ec321889900721bda006c01d003606bc0058035007e00cc00a805b0226057c03f800c80b7044c017804fa16a45dc87c8619014d013602b81132236003606c800c809300fc019811302be068408a801100ae0d54114802101b2446a01fc033022605e400a803f083603d201fc0330226057c03f817901a6068408a801500fa02cc298810b006e067c075836f06e60e8c26684cf015e03c410982bf008500de02b80a10496009450d8941006e031c06c8c750b5e019c6824037903620848cc888722225abc6234035803a006c0d7800b013e0052019c687002b073404e8113002a01a4807822d009d0056093809d0012044c08a815f228201c449c834f262a02340d68015027a008a005c1af0226006c00e809d0206002c019815f02f224e404184b88067002c0048113013a00d423a801f13b6086c021803f270208da00fc0ff001d002e039809d006e01240268033083e12840ba80d30016007c226811300f6107411f81a30a2a4c1407681228017128425983fb07fa11340898115034205d4069824d001600a40eb81230ca6048411f81290d7e07ac3ca861d019e01aa019c11300e6027401b804d009204540d0817501a6057c038809b031a4be406184a506ce069c0f0816d00be068c08680330f2a52bc94381d4806712940898115024600cc0eb81c3043e2b02026c34707ae22048ca919900e6004402b87a10f5604540d08181222213ca024c03700e604540d0809d009a016c024801106ae015c1eb888123320174370814b0186055c22d9111190d0176069811301e226d41fd841d08ea055456c811880b7068402d839d0f561e84a23805d01c253d4a90874f07fa04ac1b8819e80bb107c1b3405b8c0e180405a814b083e04a405f832a809b044c0398115034205d40698347009217ec30380cd00ae05940ca818d25f2557c0ab804d024611d4076404d8ed2070409c8a9a809300dc039809d0422044c20e8065028e11dc226805b02b500de0898073013a036c01b816b009202e40454049822605e41fd85530c4e3fcc0d980e0806f044c039809d02f20fec53d80db022a068401b87a10f2e01740448049223606fc035804d04162b2455b404d82f205d4047878f0c0a4c140ff804d03e9023e095861d156e041411994af0252285a035c113158101260358791009101ae08980db011201243cb87a102ea034c10581b501d25afc55b8479038a4dfa02ed2f901860124560403780ae044c0bc80db02ea034c080862b006e060c0c692f90946087c11481c303ae048a01bc11300ae0254072824100d6087c5508037009301740214037806e12040be825504162334074884f011e0122081c6870226006c0d780730f3a02740e6810102061e340d24103803606bc0398113013a07343d891cc8203093c2a9805680e705d4080800101be040c08e811300e609743fb800e80e705d408f858900e61e34036930703b501ce089811d022a06a401a81b7036a28e40398215029504760008175023a14c42a281a2823b0004081c10b03450406089812d0d0e081c081810b0202057c1fd81cb025a044cb344101840e040c3c8810b0d0e05d408089db08360454096815306aa068c02fc58f0f8605c40e9811d00be07da080c12d02ea034c089817907f604040e5c15306aa072c3e187670382048a0e5c17503450406089935b0202189c23b81ca840f044c096868703fa04540ba80d302a2053c1b38789083605e498483fb03020d540eb807d035907f603681fc823733f46be811b188107e60908122819f2b14021403f853e0a84067400d807e003204cce930131))) (q (ReplayFast.packedGroup 5 0x1c0c0de81b5022a0684a53813f1836001c08a8475019205dc055893d1b2e0d5c343807d02e21d2c08381f88003044c002813f0002010c00180090342003400b8041001d005e00380c9027e05dc0ce80c5036a06640a0841d021202d4739810e801f5b345608387042e06d40e882230896035a006c1a1019204540218113027e05dc0ca809b02c2050c0e881e107fa07940db819d0392276c0f796cc8013000c04f8115000a0004021813f019602bc004800d0222003c81f81a103c6073c8ea817f1072220cb21801701b237b200bc02d0372024a007c1150161003604f8009027e032c0218113001e0d1c04f8009022a02bc09f80cb008606840a4800d00ae16dc3d88017005a05a40f4903f03c606e42468144802f02bc02180d901e21b8403b8dec801f2b040ce906701ca40f2006c1a1022600c40c787a1033a2b02004c115027e032c02180b12075000e00080430226000c01582188007002400280010086044c06f801f0506086c31487f52d9d0006002800d013a0004089813f003a008c0018025002e003c07c81a8802f4c5400b95b500ea0062012c02500e24c52012c02b00d2012a011c177032500760048001022605dc00e802b0346007c097819d036a06642a28202803f007c4ed81a4803f06d40718250803b01a404e811300520074080879d0322009400f8404803b044c004801d13b624e4038809b011a000c01181d907ca09fc3a9802d045a4ce438b84d50e1e45ea014c1130012027400e8069027e01b4920930703b2009404d800329a20f940f99094801b068404f8113000a003420d8031031e067407180dd02d60294014400d822a001409f800d17ee015c08a80bd004e04546939103125224ac41c88090ffe37dc2cf81c705ee36940798238801b015c0068395006600d42db964311d6220c41c961d022a34f201ac395022a353c40a88831072587472e4033822a03541ca81152c86220c41c961d01010036002813f022a306c002813f0aca045403180570b6e00340198881232a045409f93bd17ad00ce08a813f2c865abc1eb835d04862f8c0318bd7068e1a1c8d2835100fa2462018d533033a063a017c0d90ae607a410486ad1106221c45688211002125c04b80c70e3a0fb404f807f0cca08ba010c3b32c8616dc98e401d80d2403a00dc1a11c910056016808700c626acb6283b30342073a008c2851b2d00361a68204801739246eb83ad0175001604e800d035e002c00e801b03420054002801100ae04541aa803101b20082002c1130f62002400283ff0065001608987b10f4200241a38115006e001406c807b00ae1d7c63a400582261ec43d0803701b6) (q (ReplayFast.packedGroup 4 0x342b981f102d10036063881d104220e44318887026e590c1ea805506ca059a005c005027e00040018007001207a406580690056031c40e8839001615cc04996bd001a05bc64e400ba85e04545fb400980d200ac00480fd197e2fc46f6839b03be05bc0f94009805a529c09881a1022605dc01d80572d621cd40608887110a2084418809702ba02a2003c1a101ce044c09f8177022a001c0048ded0076015c00d83b30182463402c4009822a02bc06581e90012002c007400d815e01bc006400f9992009c356800d81b203da005c115076600540ac802e801307a405780cb039e383407b80d90029001e08a81a1027e05dc0038e0d183639242d0800b2d1a0042003c247013e0f1ca5380e7022604fc0bb8687052a0b048f382b50e061c1c0f6807900fa066c0068115294e04c40038239001e00244f98bee801f1ee45fb8da50b420ee408b400daaba0492004c0ad0b4207c41d9913b069a028a003c115294e04c407381131bda36ec451803b063a015c3b4817a8007001400081bd000e004c0028001037a039c0da840d022a529c09881a1000633240038057027e045470685b717ee001c02b81151bee24b428582a8800704fc07381990dc206f40038057294e04c40d082930042000c2b9868719c605cc0d883ed00fe0342001c0e70332) (ReplayFast.packedGroup 1 0x50002000c004800700d200aca538113013a00a495e900e801300140018001000e01a401581a1027e00240f4800b0526)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38045 : (runProg 6 (evenMask 217) (s38045,get4 s38045 0) p38045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h62 h64 h72 h76 h80 h84 h96 h103 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38045 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,Z6840,(R u1 Z3 1)⟩,⟨(R u84 Z971 84),Z4406,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1757,(R Z5158 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2512 113),(R Z5742 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3614,Z7207,(R u12 Z146 12)⟩,⟨Z1145,Z4568,Z1145,Z1145⟩,⟨Z1924,(R Z5305 u62 62),Z1924,Z1924⟩,⟨(R u124 Z2671 124),(R Z5984 u24 24),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z429,Z3827,(R Z7637 u24 24),Z429⟩,⟨Z1348,(R Z4753 u72 72),Z1348,Z1348⟩,⟨(R u103 Z2061 103),Z5515,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2827 103),Z6272,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4148 u96 96),(R Z7818 u44 44),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z4853 u72 72) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R (R Z5636 u62 62) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3031 124),Z6546,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3395,(R Z6867 u44 44),(R u65 Z29 65)⟩,⟨(R u84 Z1028 84),(R Z4462 u62 62),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1799,Z5210,Z1799,Z1799⟩,⟨(R u49 Z2531 49),Z5774,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3654,Z7312,Z247⟩,⟨Z1181,Z4608,Z1181,Z1181⟩,⟨Z1956,Z5434,Z1956,Z1956⟩,⟨Z2734,Z6012,Z2734,Z2734⟩⟩,⟨⟨Z491,Z3868,(R Z7663 u24 24),Z491⟩,⟨Z1375,(R Z4774 u72 72),Z1375,Z1375⟩,⟨(R Z2160 u44 44),(R Z5536 u96 96),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u128 Z2868 128),Z6380,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4196,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1533 93),(R Z4875 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),(R Z5658 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6604 u44 44),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R Z6978 u24 24),(R u65 Z62 65)⟩,⟨(R u29 Z1050 29),(R Z4508 u62 62),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,Z5238,Z1834,Z1834⟩,⟨(R u49 Z2578 49),(R Z5809 u62 62),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z292,Z3713,(R Z7501 u24 24),Z292⟩,⟨(R u84 Z1228 84),(R Z4670 u106 106),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2004 103),(R (R Z5457 u96 96) u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2771,Z6092,Z2771,Z2771⟩⟩,⟨⟨Z550,(R Z3996 u72 72),(R Z7705 u44 44),Z550⟩,⟨Z1410,(R Z4809 u72 72),Z1410,Z1410⟩,⟨Z2225,(R Z5575 u62 62),Z2225,Z2225⟩,⟨(R u49 Z2895 49),(R Z6451 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4247 u62 62),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5064,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),(R (R Z5691 u62 62) u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6666,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3527,Z7087,(R u1 Z99 1)⟩,⟨(R Z1118 u24 24),(R Z4538 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1865,(R (R Z5266 u62 62) u96 96),Z1865,Z1865⟩,⟨(R u113 Z2617 113),(R Z5855 u62 62),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,Z3763,Z7543,Z343⟩,⟨Z1307,(R Z4702 u62 62),Z1307,Z1307⟩,⟨(R u103 Z2029 103),(R (R Z5492 u62 62) u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2787,Z6200,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z579 12),(R Z4031 u72 72),(R Z7748 u44 44),(R u12 Z579 12)⟩,⟨(R u29 Z1472 29),(R Z4832 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5601 u96 96) u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z2983 124),Z6504,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u84 Z925 84),(R Z4364 u62 62),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5123,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z5715 u62 62) u96 96),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z6798,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,Z6848,(R u1 Z16 1)⟩,⟨(R u84 Z1016 84),(R Z4416 u62 62),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1762 u106 106),Z5164,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2516 113),(R (R Z5748 u62 62) u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3618,Z7238,(R u84 Z177 84)⟩,⟨Z1160,Z4576,Z1160,Z1160⟩,⟨Z1936,Z5418,Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z5992,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3832,(R Z7641 u24 24),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z4757 u72 72) u96 96),Z1353,Z1353⟩,⟨Z2083,(R Z5521 u96 96),Z2083,Z2083⟩,⟨(R u103 Z2833 103),Z6288,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z709 80),Z4155,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1497 93),(R (R Z4858 u72 72) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),(R Z5641 u62 62),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3035 124),Z6560,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3410,(R Z6905 u24 24),(R u65 Z34 65)⟩,⟨(R u84 Z1032 84),Z4468,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z1810 103),(R Z5220 u62 62),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2551 113),(R Z5784 u62 62),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z256,Z3666,(R Z7335 u24 24),Z256⟩,⟨Z1186,Z4619,Z1186,Z1186⟩,⟨Z1963,Z5439,Z1963,Z1963⟩,⟨Z2746,Z6024,Z2746,Z2746⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3882,(R (R Z7670 u24 24) u44 44),(R (R Z508 u76 76) u106 106)⟩,⟨Z1382,(R Z4779 u72 72),Z1382,Z1382⟩,⟨Z2206,(R Z5541 u96 96),Z2206,Z2206⟩,⟨(R u128 Z2875 128),(R Z6404 u24 24),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z767,(R Z4212 u96 96),Z767,Z767⟩,⟨(R Z1552 u96 96),(R (R (R Z4887 u62 62) u72 72) u106 106),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2363 109),Z5663,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6616,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z6987,(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R Z4518 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,Z5246,Z1846,Z1846⟩,⟨(R u49 Z2588 49),(R Z5816 u62 62),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3722,(R Z7508 u24 24),(R Z296 u72 72)⟩,⟨(R (R Z1251 u72 72) u96 96),Z4675,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u103 Z2011 103),(R (R Z5462 u62 62) u96 96),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2775,Z6140,Z2775,Z2775⟩⟩,⟨⟨Z556,(R Z4004 u72 72),(R Z7714 u44 44),Z556⟩,⟨Z1414,(R Z4814 u72 72),Z1414,Z1414⟩,⟨Z2232,Z5580,Z2232,Z2232⟩,⟨(R u113 Z2933 113),(R Z6464 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z900,(R Z4326 u96 96),Z900,Z900⟩,⟨(R u93 Z1594 93),Z5097,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5696 u62 62),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3209,Z6704,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3534,(R Z7114 u24 24),(R u1 Z104 1)⟩,⟨Z1125,(R (R Z4546 u62 62) u96 96),Z1125,Z1125⟩,⟨Z1869,Z5272,Z1869,Z1869⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z5862 u62 62),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z3773,(R Z7570 u24 24),(R Z347 u72 72)⟩,⟨Z1323,Z4707,Z1323,Z1323⟩,⟨Z2043,(R Z5497 u62 62),Z2043,Z2043⟩,⟨Z2794,Z6220,Z2794,Z2794⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4036 u72 72),(R Z7769 u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1476 29),(R Z4837 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2301 45),(R (R Z5606 u62 62) u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z6520,Z2999,Z2999⟩⟩,⟨⟨Z929,Z4368,Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5129,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5720 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z6818 u24 24),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z6857,(R u65 Z21 65)⟩,⟨(R u84 Z1020 84),(R Z4426 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1774,Z5178,Z1774,Z1774⟩,⟨Z2522,Z5756,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7250 u44 44),(R u1 Z195 1)⟩,⟨(R Z1170 u24 24),(R Z4595 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1943,(R Z5424 u106 106),Z1943,Z1943⟩,⟨Z2705,Z5998,Z2705,Z2705⟩⟩,⟨⟨Z459,Z3848,(R Z7646 u24 24),Z459⟩,⟨Z1357,(R Z4762 u72 72),Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z5526,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,(R Z6356 u24 24),Z2843,Z2843⟩⟩,⟨⟨Z714,Z4171,Z714,Z714⟩,⟨(R u29 Z1501 29),(R Z4864 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z5646,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,(R Z6574 u44 44),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R Z6947 u24 24),(R u1 Z38 1)⟩,⟨(R u84 Z1036 84),(R Z4487 u106 106),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1819,(R Z5224 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R Z5798 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3677,(R Z7355 u44 44),Z267⟩,⟨Z1192,(R Z4655 u106 106),Z1192,Z1192⟩,⟨Z1968,Z5445,Z1968,Z1968⟩,⟨(R Z2756 u62 62),Z6057,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z512,Z3886,(R Z7678 u24 24),Z512⟩,⟨Z1394,(R Z4800 u72 72),Z1394,Z1394⟩,⟨(R Z2212 u44 44),(R Z5549 u62 62),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z2880 128),Z6420,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4220,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z4892 u62 62) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z5671,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z6630 u44 44),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R Z7009 u44 44),(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),(R (R Z4527 u96 96) u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1851,Z5254,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R Z5842 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z303,Z3739,(R Z7524 u44 44),Z303⟩,⟨(R u29 Z1273 29),(R Z4687 u62 62),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u103 Z2019 103),(R Z5471 u62 62),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2779,Z6180,Z2779,Z2779⟩⟩,⟨⟨(R Z560 u76 76),(R Z4012 u72 72),Z7723,(R Z560 u76 76)⟩,⟨(R u84 Z1441 84),(R Z4821 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2238,(R Z5587 u96 96),Z2238,Z2238⟩,⟨Z2946,(R Z6476 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R Z906 u20 20),Z4348,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5102,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5701,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3234 u64 64),(R Z6736 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R Z7145 u44 44),(R u65 Z118 65)⟩,⟨Z1134,(R Z4550 u96 96),Z1134,Z1134⟩,⟨(R u45 Z1880 45),Z5280,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z5871 u62 62),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z366,Z3799,Z7589,Z366⟩,⟨Z1333,(R Z4716 u62 62),Z1333,Z1333⟩,⟨Z2047,Z5502,Z2047,Z2047⟩,⟨Z2809,Z6244,Z2809,Z2809⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4046 u72 72),(R Z7777 u44 44),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z4842 u72 72) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),(R Z5615 u62 62),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3016,Z6534,Z3016,Z3016⟩⟩,⟨⟨Z954,Z4384,Z954,Z954⟩,⟨Z1729,(R Z5139 u96 96),Z1729,Z1729⟩,⟨(R u49 Z2497 49),(R (R Z5732 u96 96) u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3317,(R (R Z6822 u24 24) u44 44),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R Z6863 u44 44),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),Z4450,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1791 u39 39),Z5189,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),(R Z5769 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,Z7267,(R u65 Z227 65)⟩,⟨Z1175,Z4602,Z1175,Z1175⟩,⟨Z1948,Z5430,Z1948,Z1948⟩,⟨(R u113 Z2719 113),(R Z6003 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3856,(R Z7655 u24 24),(R u12 Z472 12)⟩,⟨Z1368,(R Z4769 u72 72),Z1368,Z1368⟩,⟨Z2156,Z5531,Z2156,Z2156⟩,⟨(R (R Z2864 u24 24) u64 64),Z6370,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4182 u62 62),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),(R Z4870 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),(R Z5653 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3081 124),Z6584,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,(R Z6971 u24 24),(R u1 Z42 1)⟩,⟨(R u84 Z1040 84),Z4496,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1825,(R Z5233 u62 62),Z1825,Z1825⟩,⟨Z2574,Z5803,Z2574,Z2574⟩⟩,⟨⟨Z282,Z3694,Z7372,Z282⟩,⟨Z1197,(R Z4660 u106 106),Z1197,Z1197⟩,⟨Z1973,(R Z5452 u62 62),Z1973,Z1973⟩,⟨Z2764,Z6065,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z521 12),(R Z3980 u72 72),(R Z7690 u44 44),(R u12 Z521 12)⟩,⟨Z1406,(R Z4804 u72 72),Z1406,Z1406⟩,⟨Z2220,(R Z5557 u62 62),Z2220,Z2220⟩,⟨(R u128 Z2884 128),Z6436,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4236,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1566 29),(R Z4897 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z5676,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6644 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R Z7017 u44 44),(R u1 Z89 1)⟩,⟨Z1105,(R Z4534 u96 96),Z1105,Z1105⟩,⟨Z1857,(R Z5259 u96 96),Z1857,Z1857⟩,⟨(R u113 Z2613 113),(R (R Z5848 u62 62) u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3759,(R Z7539 u44 44),(R Z326 u39 39)⟩,⟨(R u93 Z1292 93),Z4694,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2025 103),(R Z5479 u62 62),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2783,(R Z6188 u24 24),Z2783,Z2783⟩⟩,⟨⟨Z564,(R (R Z4023 u72 72) u106 106),(R Z7741 u44 44),Z564⟩,⟨(R u29 Z1468 29),(R Z4826 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,(R Z5596 u62 62),Z2273,Z2273⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z6485 u24 24),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u84 Z921 84),Z4353,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5114,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5708 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3246 128),Z6766,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R Z7156 u44 44),(R u65 Z128 65)⟩,⟨Z1140,Z4556,Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R Z5294 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2665 124),Z5960,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3813,(R Z7605 u44 44),(R (R Z378 u16 16) u24 24)⟩,⟨Z1342,(R Z4729 u62 62),Z1342,Z1342⟩,⟨(R Z2051 u39 39),Z5509,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2819 103),Z6256,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4131,(R Z7798 u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R Z4848 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z5621,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3021 u60 60),Z6540,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u84 Z967 84),Z4400,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1737,(R Z5147 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2507 113),(R (R Z5737 u96 96) u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,Z6831,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3337,(R Z6841 u44 44),(R u1 Z7 1)⟩,⟨Z979,Z4408,Z979,Z979⟩,⟨(R Z1759 u106 106),Z5159,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2513 113),(R Z5743 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3615,Z7209,(R u12 Z152 12)⟩,⟨Z1146,Z4570,Z1146,Z1146⟩,⟨Z1930,(R Z5308 u62 62),Z1930,Z1930⟩,⟨(R u124 (R u84 Z2672 84) 124),Z5988,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3828,(R Z7638 u24 24),(R u65 Z434 65)⟩,⟨Z1349,(R Z4754 u72 72),Z1349,Z1349⟩,⟨(R u103 Z2062 103),Z5517,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2829 103),Z6276,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z694 u16 16),Z4151,(R Z7820 u44 44),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z4854 u72 72) u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R Z5637 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3032 124),Z6548,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3397,Z6869,(R u65 Z30 65)⟩,⟨(R u84 Z1029 84),(R Z4463 u62 62),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1800,(R Z5211 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2532 49),Z5779,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z249,Z3656,(R Z7313 u44 44),Z249⟩,⟨Z1182,(R Z4614 u62 62),Z1182,Z1182⟩,⟨Z1957,(R Z5436 u106 106),Z1957,Z1957⟩,⟨Z2737,Z6016,Z2737,Z2737⟩⟩,⟨⟨Z502,Z3875,(R (R Z7667 u24 24) u44 44),Z502⟩,⟨Z1378,(R Z4775 u72 72),Z1378,Z1378⟩,⟨Z2161,(R Z5537 u96 96),Z2161,Z2161⟩,⟨Z2869,Z6388,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z758 80),Z4200,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1534 93),(R (R Z4883 u72 72) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),(R Z5659 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3086 124),Z6605,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R Z6979 u24 24),(R u65 Z63 65)⟩,⟨(R u29 Z1056 29),Z4512,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1837,Z5242,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z5810,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z293,Z3716,(R Z7504 u24 24),Z293⟩,⟨Z1231,(R Z4671 u106 106),Z1231,Z1231⟩,⟨(R u103 Z2008 103),(R Z5458 u96 96),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2772,Z6120,Z2772,Z2772⟩⟩,⟨⟨Z551,(R Z3998 u72 72),Z7706,Z551⟩,⟨Z1411,(R (R Z4811 u62 62) u72 72),Z1411,Z1411⟩,⟨Z2229,Z5576,Z2229,Z2229⟩,⟨(R u49 Z2908 49),(R Z6452 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4248 u62 62),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z5089,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5692 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6668,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,(R Z7107 u24 24),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),(R Z4539 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1866,(R Z5267 u96 96),Z1866,Z1866⟩,⟨Z2626,Z5856,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z344 103),Z3764,Z7544,(R u103 Z344 103)⟩,⟨Z1309,(R Z4703 u62 62),Z1309,Z1309⟩,⟨Z2030,(R Z5493 u106 106),Z2030,Z2030⟩,⟨Z2789,(R Z6208 u44 44),Z2789,Z2789⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4032 u72 72),(R Z7749 u44 44),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1473 29),(R Z4833 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),(R Z5602 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2985 124),(R Z6508 u44 44),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z926,Z4365,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5125 u62 62),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2479 80),(R Z5716 u96 96),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z6799 u44 44),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R Z6849 u44 44),(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),Z4418,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1763 u106 106),(R Z5172 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2517 113),(R Z5749 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3619,Z7240,(R u84 Z183 84)⟩,⟨Z1161,(R Z4583 u62 62),Z1161,Z1161⟩,⟨Z1937,Z5419,Z1937,Z1937⟩,⟨(R u49 Z2687 49),Z5993,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3842,(R Z7643 u24 24),(R u65 Z447 65)⟩,⟨Z1354,(R Z4758 u72 72),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z5522,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z6352,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z710 80),Z4156,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1498 93),(R Z4859 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z5642,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3037,Z6564,Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z6909,Z35⟩,⟨(R u84 Z1033 84),(R Z4470 u96 96),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1811,Z5221,Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z5785,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z3668,(R (R Z7336 u24 24) u44 44),Z261⟩,⟨Z1187,Z4620,Z1187,Z1187⟩,⟨Z1965,(R Z5441 u62 62),Z1965,Z1965⟩,⟨Z2747,Z6040,Z2747,Z2747⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3883,(R (R Z7671 u24 24) u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨Z1383,(R (R Z4782 u62 62) u72 72),Z1383,Z1383⟩,⟨Z2209,(R Z5544 u106 106),Z2209,Z2209⟩,⟨Z2876,Z6408,Z2876,Z2876⟩⟩,⟨⟨Z776,Z4215,Z776,Z776⟩,⟨Z1553,(R (R Z4888 u72 72) u106 106),Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z5667,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6620,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R Z6994 u44 44),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R Z4519 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5247 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2589 49),(R Z5838 u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3724,(R Z7509 u24 24),(R Z297 u72 72)⟩,⟨Z1254,Z4676,Z1254,Z1254⟩,⟨(R u103 Z2013 103),(R Z5463 u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2776,(R Z6144 u44 44),Z2776,Z2776⟩⟩,⟨⟨Z557,(R (R Z4006 u72 72) u96 96),(R Z7716 u44 44),Z557⟩,⟨(R u12 Z1416 12),(R (R Z4815 u72 72) u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2235,(R Z5582 u62 62),Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R (R Z6466 u24 24) u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z901,Z4332,Z901,Z901⟩,⟨(R u93 Z1595 93),Z5098,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5697,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3211,(R Z6719 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7120,(R u65 Z115 65)⟩,⟨Z1128,(R (R Z4547 u62 62) u96 96),Z1128,Z1128⟩,⟨Z1870,(R Z5275 u62 62),Z1870,Z1870⟩,⟨(R Z2651 u20 20),(R Z5864 u62 62),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z354,Z3774,(R (R Z7571 u24 24) u44 44),Z354⟩,⟨Z1327,Z4708,Z1327,Z1327⟩,⟨Z2044,Z5498,Z2044,Z2044⟩,⟨Z2796,Z6224,Z2796,Z2796⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4042 u62 62) u72 72),Z7770,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1477 29),(R (R Z4838 u72 72) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),(R Z5607 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3011,Z6524,Z3011,Z3011⟩⟩,⟨⟨Z934,Z4374,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5131 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),(R Z5721 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 Z3304 128),(R Z6819 u24 24),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z6858,(R u65 Z22 65)⟩,⟨(R u84 Z1021 84),Z4432,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1786 u39 39),(R Z5181 u62 62),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2523 49),Z5757,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3641,(R Z7258 u44 44),(R u1 Z201 1)⟩,⟨(R Z1171 u24 24),(R Z4596 u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1945,Z5425,Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6000,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3850,(R Z7652 u24 24),(R u12 Z462 12)⟩,⟨Z1358,(R Z4763 u72 72),Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z5527,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,Z6360,Z2846,Z2846⟩⟩,⟨⟨Z722,Z4172,Z722,Z722⟩,⟨(R u29 Z1502 29),(R (R Z4866 u62 62) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),(R Z5648 u62 62),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,(R Z6576 u44 44),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3436,Z6951,(R u1 Z39 1)⟩,⟨(R u84 Z1037 84),(R Z4488 u106 106),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1821,Z5225,Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R (R Z5800 u62 62) u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z268,Z3679,(R Z7363 u44 44),Z268⟩,⟨Z1193,(R Z4656 u106 106),Z1193,Z1193⟩,⟨Z1969,Z5448,Z1969,Z1969⟩,⟨(R Z2759 u62 62),Z6059,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u12 Z516 12),(R Z3946 u106 106),(R Z7679 u24 24),(R u12 Z516 12)⟩,⟨Z1400,(R Z4801 u72 72),Z1400,Z1400⟩,⟨(R Z2214 u44 44),(R Z5552 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u128 Z2881 128),(R Z6424 u44 44),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z4227 u106 106),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1557 29),(R Z4893 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),(R Z5673 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z6632 u44 44),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7011,(R u65 Z71 65)⟩,⟨Z1091,(R Z4531 u96 96),Z1091,Z1091⟩,⟨Z1853,(R Z5256 u62 62),Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z5843 u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z306,Z3741,Z7531,Z306⟩,⟨(R u93 Z1281 93),(R Z4688 u62 62),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2021 103),Z5472,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2780,Z6184,Z2780,Z2780⟩⟩,⟨⟨(R Z561 u76 76),(R Z4014 u72 72),Z7733,(R Z561 u76 76)⟩,⟨(R u124 Z1443 124),(R Z4822 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2239,Z5588,Z2239,Z2239⟩,⟨Z2956,(R Z6477 u24 24),Z2956,Z2956⟩⟩,⟨⟨(R Z907 u20 20),Z4350,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5104 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5703 u62 62),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3235 u64 64),(R Z6741 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7150,(R u65 Z125 65)⟩,⟨Z1135,(R Z4551 u96 96),Z1135,Z1135⟩,⟨(R Z1894 u39 39),Z5281,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z2659 124),Z5874,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3800,(R Z7590 u44 44),(R (R Z374 u16 16) u24 24)⟩,⟨Z1335,Z4718,Z1335,Z1335⟩,⟨Z2048,(R Z5504 u62 62),Z2048,Z2048⟩,⟨(R Z2813 u39 39),(R Z6248 u24 24),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4047 u72 72),(R Z7779 u44 44),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1486 93),(R Z4844 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z5616,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩,⟨⟨(R Z958 u20 20),Z4386,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1730,(R Z5142 u96 96),Z1730,Z1730⟩,⟨(R u49 Z2502 49),(R (R Z5733 u96 96) u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,(R Z6823 u24 24),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,(R Z6864 u44 44),(R u65 Z26 65)⟩,⟨(R u84 Z1025 84),Z4451,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1796 103),(R Z5192 u62 62),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),(R Z5770 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R Z7272 u44 44),(R u65 Z232 65)⟩,⟨Z1177,Z4603,Z1177,Z1177⟩,⟨Z1950,Z5431,Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z6004 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3857,(R (R Z7660 u24 24) u44 44),(R u12 Z475 12)⟩,⟨Z1369,(R Z4771 u72 72),Z1369,Z1369⟩,⟨(R Z2157 u44 44),(R Z5532 u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6372,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4183 u62 62),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),(R Z4871 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R Z5654 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3082 124),Z6588,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,(R Z6974 u24 24),(R u1 Z43 1)⟩,⟨(R u84 Z1041 84),Z4498,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1828,Z5234,Z1828,Z1828⟩,⟨Z2575,(R Z5805 u62 62),Z2575,Z2575⟩⟩,⟨⟨Z283,Z3707,(R Z7377 u44 44),Z283⟩,⟨Z1198,(R (R Z4666 u62 62) u106 106),Z1198,Z1198⟩,⟨Z1974,Z5453,Z1974,Z1974⟩,⟨Z2768,Z6068,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z522 12),(R Z3984 u72 72),Z7691,(R u12 Z522 12)⟩,⟨Z1407,(R (R Z4806 u72 72) u106 106),Z1407,Z1407⟩,⟨Z2222,(R Z5568 u106 106),Z2222,Z2222⟩,⟨(R u128 Z2886 128),Z6440,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4239,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z4899 u62 62) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),(R Z5678 u62 62),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6648 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,(R Z7020 u44 44),(R u1 Z90 1)⟩,⟨Z1114,(R Z4535 u96 96),Z1114,Z1114⟩,⟨Z1859,(R Z5262 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R Z5849 u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,Z3760,Z7540,Z340⟩,⟨(R u93 Z1293 93),Z4695,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2026 103),Z5480,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2784,Z6192,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4024 u72 72) u106 106),Z7742,(R u12 Z567 12)⟩,⟨(R u29 Z1469 29),(R (R Z4827 u72 72) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2274 124),Z5597,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z2970 u60 60),(R Z6488 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4356,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1659,Z5115,Z1659,Z1659⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5710 u96 96) u106 106),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3263,Z6770,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,Z7180,(R u65 Z129 65)⟩,⟨Z1142,(R Z4563 u106 106),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5296 u62 62) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2668 124),Z5968,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3818,(R Z7634 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1343,(R Z4730 u62 62),Z1343,Z1343⟩,⟨(R u103 Z2057 103),(R Z5510 u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2820,Z6260,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4132,(R Z7799 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z4849 u72 72) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R Z5623 u62 62),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3023 u60 60),(R Z6541 u44 44),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z968 84),Z4402,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1750,Z5152,Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z5738 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3326,(R Z6832 u44 44),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,Z6842,(R u1 Z8 1)⟩,⟨Z980,(R Z4414 u62 62),Z980,Z980⟩,⟨(R Z1760 u106 106),Z5161,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2514 113),(R (R Z5745 u62 62) u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3616,(R (R Z7231 u24 24) u44 44),(R u12 Z159 12)⟩,⟨Z1147,Z4571,Z1147,Z1147⟩,⟨Z1931,Z5309,Z1931,Z1931⟩,⟨(R u84 Z2673 84),Z5989,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R Z7639 u24 24),(R u65 Z440 65)⟩,⟨Z1350,(R Z4755 u72 72),Z1350,Z1350⟩,⟨Z2067,(R Z5519 u62 62),Z2067,Z2067⟩,⟨(R u103 Z2830 103),Z6280,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z695 u16 16),Z4152,(R Z7821 u44 44),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z4855 u72 72) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z5638,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3033 124),Z6552,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3399,(R Z6889 u24 24),(R u65 Z31 65)⟩,⟨(R u84 Z1030 84),Z4465,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z1808 103),Z5212,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),(R Z5781 u62 62),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z250,Z3660,Z7323,Z250⟩,⟨Z1183,(R Z4616 u62 62),Z1183,Z1183⟩,⟨Z1960,Z5437,Z1960,Z1960⟩,⟨Z2738,Z6020,Z2738,Z2738⟩⟩,⟨⟨(R Z506 u76 76),Z3880,(R (R Z7668 u24 24) u44 44),(R Z506 u76 76)⟩,⟨Z1380,(R (R Z4777 u72 72) u106 106),Z1380,Z1380⟩,⟨(R Z2162 u44 44),(R Z5538 u96 96),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u128 Z2871 128),Z6392,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4206,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1535 93),(R (R Z4884 u72 72) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),(R (R Z5661 u62 62) u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3088 124),Z6608,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z6984,(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),(R Z4515 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1840 u44 44),Z5243,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2586 49),(R Z5812 u62 62),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3718,(R (R Z7505 u24 24) u44 44),(R Z294 u72 72)⟩,⟨(R u84 Z1234 84),(R Z4672 u106 106),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2009 103),(R Z5459 u96 96),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2773,(R Z6124 u24 24),Z2773,Z2773⟩⟩,⟨⟨Z554,(R Z4000 u72 72),Z7707,Z554⟩,⟨Z1412,(R Z4812 u72 72),Z1412,Z1412⟩,⟨Z2230,Z5577,Z2230,Z2230⟩,⟨(R u113 Z2927 113),(R Z6456 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4252,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z5090,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z5693,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3195 128),Z6680,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,(R Z7110 u24 24),(R u1 Z102 1)⟩,⟨(R Z1121 u24 24),(R Z4540 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1867,Z5268,Z1867,Z1867⟩,⟨Z2628,(R Z5858 u62 62),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z345 103),Z3765,(R Z7550 u44 44),(R u103 Z345 103)⟩,⟨Z1321,(R Z4704 u62 62),Z1321,Z1321⟩,⟨Z2041,Z5494,Z2041,Z2041⟩,⟨Z2791,Z6212,Z2791,Z2791⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4034 u72 72),(R Z7751 u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1474 29),(R Z4834 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),(R Z5603 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2987 124),Z6512,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z927,Z4366,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5126,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z5718 u96 96) u106 106),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3298 128),Z6809,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z6850,(R u65 Z19 65)⟩,⟨(R u84 Z1018 84),Z4420,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1765,(R (R Z5176 u62 62) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2519 113),(R (R Z5752 u62 62) u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3620,(R Z7241 u44 44),(R (R Z189 u72 72) u76 76)⟩,⟨Z1167,(R Z4584 u62 62),Z1167,Z1167⟩,⟨Z1938,(R Z5420 u96 96),Z1938,Z1938⟩,⟨(R u49 Z2693 49),Z5994,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3843,(R Z7644 u24 24),(R u65 Z452 65)⟩,⟨Z1355,(R Z4759 u72 72),Z1355,Z1355⟩,⟨(R u45 Z2096 45),Z5523,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2840,(R Z6353 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z711 80),(R Z4163 u106 106),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1499 93),(R (R Z4861 u72 72) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z5643,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3038,Z6572,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3430,Z6921,(R u1 Z36 1)⟩,⟨(R u84 Z1034 84),Z4476,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1815,Z5222,Z1815,Z1815⟩,⟨(R u113 Z2553 113),(R Z5788 u62 62),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z262,Z3672,Z7345,Z262⟩,⟨Z1190,(R Z4651 u106 106),Z1190,Z1190⟩,⟨Z1966,Z5442,Z1966,Z1966⟩,⟨Z2750,(R Z6053 u24 24),Z2750,Z2750⟩⟩,⟨⟨(R Z510 u106 106),Z3884,(R Z7673 u24 24),(R Z510 u106 106)⟩,⟨Z1384,(R Z4783 u72 72),Z1384,Z1384⟩,⟨(R Z2210 u44 44),Z5546,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 Z2877 128),Z6412,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4216,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1554 29),(R Z4889 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),Z5668,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3094 124),Z6622,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7002 u44 44),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R Z4520 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5248,Z1848,Z1848⟩,⟨(R u49 Z2590 49),(R Z5839 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3733,Z7514,(R Z299 u72 72)⟩,⟨(R u29 Z1255 29),Z4680,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),(R Z5466 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2777,Z6148,Z2777,Z2777⟩⟩,⟨⟨Z558,(R (R Z4007 u72 72) u96 96),Z7718,Z558⟩,⟨(R u12 Z1419 12),(R (R Z4819 u72 72) u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2236,Z5583,Z2236,Z2236⟩,⟨(R u113 Z2939 113),(R (R Z6468 u24 24) u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z904 u20 20),Z4334,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1604 u96 96),(R Z5100 u62 62),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2424 109),Z5698,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3229,Z6723,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R Z7121 u44 44),(R u65 Z116 65)⟩,⟨Z1131,(R (R Z4548 u62 62) u96 96),Z1131,Z1131⟩,⟨Z1871,(R Z5278 u106 106),Z1871,Z1871⟩,⟨(R (R Z2652 u20 20) u60 60),Z5865,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z357,Z3793,Z7580,Z357⟩,⟨Z1329,(R Z4714 u62 62),Z1329,Z1329⟩,⟨Z2045,Z5499,Z2045,Z2045⟩,⟨Z2802,Z6228,Z2802,Z2802⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4043 u62 62) u72 72),Z7771,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R Z4839 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z5608,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,Z6528,Z3012,Z3012⟩⟩,⟨⟨Z936,(R Z4378 u96 96),Z936,Z936⟩,⟨Z1712,Z5134,Z1712,Z1712⟩,⟨(R u49 Z2495 49),(R (R Z5723 u62 62) u96 96),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z6820 u24 24),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z6860,(R u65 Z23 65)⟩,⟨(R u84 Z1022 84),(R Z4442 u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1788 u39 39),Z5182,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),(R Z5759 u62 62),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R Z7265 u44 44),(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),Z4599,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1946,Z5426,Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R Z6001 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3852,(R (R Z7653 u24 24) u44 44),(R u12 Z463 12)⟩,⟨Z1359,(R (R Z4766 u62 62) u72 72),Z1359,Z1359⟩,⟨(R Z2133 u106 106),Z5528,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2852,Z6366,Z2852,Z2852⟩⟩,⟨⟨Z724,Z4175,Z724,Z724⟩,⟨(R u29 Z1503 29),(R Z4867 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z5649,Z2329,Z2329⟩,⟨Z3051,Z6578,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,Z6953,(R u1 Z40 1)⟩,⟨(R u84 Z1038 84),Z4494,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1822,Z5226,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z5801 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z272,Z3689,(R Z7370 u44 44),Z272⟩,⟨Z1195,(R Z4658 u106 106),Z1195,Z1195⟩,⟨Z1971,Z5449,Z1971,Z1971⟩,⟨Z2762,Z6060,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z518 12),Z3950,Z7688,(R u12 Z518 12)⟩,⟨Z1402,(R (R Z4802 u72 72) u96 96),Z1402,Z1402⟩,⟨Z2217,Z5553,Z2217,Z2217⟩,⟨Z2882,Z6428,Z2882,Z2882⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4234,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1564 29),(R Z4894 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z5674,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3102 124),(R Z6636 u44 44),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z87,Z3496,Z7014,Z87⟩,⟨Z1095,(R Z4532 u96 96),Z1095,Z1095⟩,⟨Z1854,Z5257,Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R (R Z5845 u62 62) u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z3756,(R Z7532 u44 44),Z308⟩,⟨(R u93 Z1286 93),Z4692,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2022 103),Z5475,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2781,(R Z6185 u24 24),Z2781,Z2781⟩⟩,⟨⟨(R Z562 u76 76),(R Z4016 u72 72),(R Z7734 u44 44),(R Z562 u76 76)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z4824 u62 62) u72 72),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2240,Z5593,Z2240,Z2240⟩,⟨Z2966,(R Z6480 u24 24),Z2966,Z2966⟩⟩,⟨⟨Z908,Z4351,Z908,Z908⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5108 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5704,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3237,Z6756,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R Z7153 u44 44),(R u65 Z126 65)⟩,⟨Z1137,(R Z4552 u96 96),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5283 u62 62),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2662 124),Z5938,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z375 u16 16),Z3801,Z7597,(R Z375 u16 16)⟩,⟨Z1336,Z4719,Z1336,Z1336⟩,⟨Z2049,Z5505,Z2049,Z2049⟩,⟨(R u103 Z2816 103),Z6252,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4048 u72 72),(R Z7780 u44 44),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R Z4845 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2310 45),(R Z5618 u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3019,Z6537,Z3019,Z3019⟩⟩,⟨⟨(R Z959 u20 20),Z4388,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,(R Z5144 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2505 49),(R (R Z5734 u96 96) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z6829,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,(R Z6865 u44 44),(R u65 Z27 65)⟩,⟨(R u84 Z1026 84),Z4452,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 Z1797 103),Z5208,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2529 49),(R (R Z5772 u62 62) u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3652,(R Z7273 u44 44),(R u65 Z233 65)⟩,⟨Z1178,Z4604,Z1178,Z1178⟩,⟨Z1953,(R Z5432 u96 96),Z1953,Z1953⟩,⟨(R u113 Z2726 113),Z6006,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z478,Z3861,(R Z7661 u24 24),Z478⟩,⟨Z1370,(R Z4772 u72 72),Z1370,Z1370⟩,⟨(R Z2158 u44 44),(R Z5533 u96 96),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6376 u44 44),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4184 u62 62),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),(R Z4872 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),(R (R Z5656 u96 96) u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6596,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R (R Z6975 u24 24) u44 44),(R u1 Z44 1)⟩,⟨Z1042,(R Z4506 u62 62),Z1042,Z1042⟩,⟨Z1830,Z5235,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z5806,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z290,Z3708,Z7383,Z290⟩,⟨Z1199,(R (R Z4667 u62 62) u106 106),Z1199,Z1199⟩,⟨Z1975,(R Z5454 u96 96),Z1975,Z1975⟩,⟨Z2769,(R Z6073 u44 44),Z2769,Z2769⟩⟩,⟨⟨Z531,(R Z3992 u72 72),(R Z7698 u44 44),Z531⟩,⟨Z1408,(R Z4807 u72 72),Z1408,Z1408⟩,⟨Z2223,(R (R Z5570 u62 62) u106 106),Z2223,Z2223⟩,⟨Z2889,Z6444,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4240,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R Z4900 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z5679,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6656,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7060,(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),(R Z4536 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,(R Z5263 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R (R Z5852 u62 62) u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3761,Z7541,(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),Z4696,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2027 103),(R Z5488 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2785,Z6193,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z568 12),(R Z4028 u72 72),Z7743,(R u12 Z568 12)⟩,⟨(R u29 Z1470 29),(R Z4829 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2276 124),(R Z5598 u96 96),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z2973 124),Z6496,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4362 u62 62),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5117,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2470 80),(R Z5712 u96 96),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6771,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R Z7181 u44 44),(R u65 Z130 65)⟩,⟨Z1143,(R Z4564 u106 106),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5301 u62 62),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z5976,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z406,Z3823,(R Z7635 u24 24),Z406⟩,⟨Z1345,(R Z4731 u62 62),Z1345,Z1345⟩,⟨(R u103 Z2058 103),Z5512,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2821 103),Z6264,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z671,Z4136,(R Z7800 u44 44),Z671⟩,⟨(R u93 Z1491 93),(R (R Z4850 u72 72) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z5624,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3028 124),(R Z6542 u44 44),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u84 Z969 84),Z4403,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1751,(R Z5155 u62 62),Z1751,Z1751⟩,⟨(R u113 Z2510 113),(R Z5739 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,Z6833,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3341,Z6843,(R u1 Z11 1)⟩,⟨Z988,(R Z4415 u62 62),Z988,Z988⟩,⟨Z1761,(R Z5163 u62 62),Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R Z5746 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3617,(R Z7233 u24 24),(R Z164 u20 20)⟩,⟨Z1148,Z4575,Z1148,Z1148⟩,⟨Z1934,(R Z5312 u62 62),Z1934,Z1934⟩,⟨(R u124 (R u84 Z2674 84) 124),Z5990,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R Z7640 u24 24),(R u65 Z441 65)⟩,⟨Z1351,(R Z4756 u72 72),Z1351,Z1351⟩,⟨(R Z2082 u72 72),Z5520,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2832 103),Z6284,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z708 80),Z4154,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z4857 u62 62) u72 72) u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z5639,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3034 124),Z6556,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3403,Z6890,(R u65 Z32 65)⟩,⟨(R u84 Z1031 84),Z4466,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z1809 103),Z5218,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),Z5782,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z251,Z3661,(R Z7332 u24 24),Z251⟩,⟨Z1184,Z4618,Z1184,Z1184⟩,⟨Z1962,Z5438,Z1962,Z1962⟩,⟨Z2744,Z6022,Z2744,Z2744⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3881,(R (R Z7669 u24 24) u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨Z1381,(R Z4778 u72 72),Z1381,Z1381⟩,⟨Z2189,(R (R Z5540 u62 62) u96 96),Z2189,Z2189⟩,⟨(R u128 Z2874 128),Z6396,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4210 u96 96),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1536 93),(R (R Z4885 u72 72) u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),(R Z5662 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6612,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R Z6985 u44 44),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R Z4516 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R Z5245 u62 62),Z1845,Z1845⟩,⟨(R u49 Z2587 49),Z5813,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3719,(R Z7507 u24 24),(R Z295 u72 72)⟩,⟨(R u84 Z1240 84),Z4674,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2010 103),(R Z5460 u96 96),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2774,Z6128,Z2774,Z2774⟩⟩,⟨⟨Z555,(R Z4002 u72 72),Z7708,Z555⟩,⟨Z1413,(R Z4813 u72 72),Z1413,Z1413⟩,⟨Z2231,(R Z5579 u62 62),Z2231,Z2231⟩,⟨(R u113 Z2928 113),(R Z6460 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,Z4322,Z883,Z883⟩,⟨(R u93 Z1593 93),(R Z5091 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z5694,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3202,Z6692,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3533,(R (R Z7111 u24 24) u44 44),(R u1 Z103 1)⟩,⟨Z1122,(R (R Z4545 u62 62) u96 96),Z1122,Z1122⟩,⟨Z1868,(R Z5270 u106 106),Z1868,Z1868⟩,⟨(R Z2649 u60 60),Z5859,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3767,(R Z7567 u24 24),(R u103 Z346 103)⟩,⟨Z1322,Z4706,Z1322,Z1322⟩,⟨Z2042,Z5495,Z2042,Z2042⟩,⟨Z2792,Z6216,Z2792,Z2792⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4035 u72 72),(R Z7752 u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1475 29),(R (R Z4836 u62 62) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),(R Z5604 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2997 u106 106),Z6516,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z928,Z4367,Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5128,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5719 u96 96),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z6811 u44 44),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R Z6856 u44 44),(R u65 Z20 65)⟩,⟨(R u84 Z1019 84),Z4424,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1773,(R Z5177 u106 106),Z1773,Z1773⟩,⟨(R u113 Z2521 113),(R Z5754 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3633,Z7249,Z194⟩,⟨(R Z1169 u24 24),Z4588,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1940,Z5421,Z1940,Z1940⟩,⟨(R u49 Z2694 49),Z5996,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,Z3847,(R (R Z7645 u24 24) u44 44),Z455⟩,⟨Z1356,(R (R Z4761 u72 72) u106 106),Z1356,Z1356⟩,⟨(R u109 Z2121 109),(R Z5525 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R Z6355 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z712 80),(R Z4164 u106 106),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1500,(R Z4863 u72 72),Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R Z5645 u62 62),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,(R Z6573 u44 44),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R Z6925 u44 44),(R u1 Z37 1)⟩,⟨(R u84 Z1035 84),Z4478,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1818,Z5223,Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R Z5796 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,Z3675,(R Z7346 u44 44),Z263⟩,⟨Z1191,(R Z4652 u106 106),Z1191,Z1191⟩,⟨Z1967,(R Z5443 u96 96),Z1967,Z1967⟩,⟨Z2753,(R Z6056 u24 24),Z2753,Z2753⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3885,(R Z7674 u24 24),(R (R Z511 u76 76) u106 106)⟩,⟨Z1385,(R Z4799 u72 72),Z1385,Z1385⟩,⟨(R Z2211 u44 44),Z5547,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2878,Z6416,Z2878,Z2878⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4219,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1555 29),(R Z4890 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R Z5670 u62 62),Z2382,Z2382⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6624,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7003,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R (R Z4526 u96 96) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,Z5249,Z1849,Z1849⟩,⟨(R u49 Z2591 49),(R (R Z5841 u62 62) u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3735,Z7523,Z300⟩,⟨(R u29 Z1260 29),(R Z4686 u62 62),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2016 103),Z5468,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2778,Z6172,Z2778,Z2778⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4008 u72 72) u96 96),Z7719,(R Z559 u76 76)⟩,⟨(R u12 Z1425 12),(R Z4820 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2237,(R Z5586 u62 62),Z2237,Z2237⟩,⟨Z2942,(R Z6472 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R Z905 u20 20),(R Z4343 u106 106),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5101,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2435,(R Z5700 u62 62),Z2435,Z2435⟩,⟨(R Z3233 u64 64),(R Z6724 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R Z7138 u44 44),(R u65 Z117 65)⟩,⟨Z1133,(R Z4549 u96 96),Z1133,Z1133⟩,⟨(R u45 Z1879 45),Z5279,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z5868 u62 62),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z360,Z3794,(R Z7581 u44 44),Z360⟩,⟨Z1330,(R Z4715 u62 62),Z1330,Z1330⟩,⟨Z2046,(R Z5501 u62 62),Z2046,Z2046⟩,⟨Z2805,Z6240,Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4044 u62 62) u72 72),(R Z7776 u44 44),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R Z4840 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2304 45),Z5612,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3015,Z6533,Z3015,Z3015⟩⟩,⟨⟨Z953,(R Z4380 u96 96),Z953,Z953⟩,⟨Z1723,(R Z5136 u62 62),Z1723,Z1723⟩,⟨(R u49 Z2496 49),(R Z5724 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z6821 u24 24),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,Z6861,(R u65 Z24 65)⟩,⟨(R u84 Z1023 84),(R Z4443 u106 106),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1789,(R Z5188 u62 62),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z5760,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,Z7266,(R u65 Z226 65)⟩,⟨(R Z1173 u24 24),Z4600,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1947,(R Z5429 u62 62),Z1947,Z1947⟩,⟨(R u113 Z2714 113),(R Z6002 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3854,(R Z7654 u24 24),(R u12 Z471 12)⟩,⟨Z1360,(R Z4767 u72 72),Z1360,Z1360⟩,⟨Z2144,(R Z5530 u62 62),Z2144,Z2144⟩,⟨(R Z2861 u64 64),Z6368,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4176,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z4869 u72 72) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),(R Z5652 u62 62),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6580,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,Z6960,(R u1 Z41 1)⟩,⟨(R u84 Z1039 84),Z4495,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1824,Z5230,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z5802,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z3690,Z7371,Z281⟩,⟨Z1196,(R Z4659 u106 106),Z1196,Z1196⟩,⟨Z1972,Z5450,Z1972,Z1972⟩,⟨Z2763,Z6061,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z519 12),(R Z3979 u72 72),Z7689,(R u12 Z519 12)⟩,⟨Z1403,(R Z4803 u72 72),Z1403,Z1403⟩,⟨Z2219,Z5554,Z2219,Z2219⟩,⟨(R u128 Z2883 128),Z6432,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4235,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1565 29),(R (R Z4896 u62 62) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z5675,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3105,(R Z6640 u44 44),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,Z3498,(R Z7016 u44 44),Z88⟩,⟨Z1102,(R Z4533 u96 96),Z1102,Z1102⟩,⟨Z1855,(R Z5258 u96 96),Z1855,Z1855⟩,⟨(R u113 Z2612 113),(R Z5846 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3758,Z7533,(R Z322 u39 39)⟩,⟨(R u93 Z1287 93),Z4693,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2024 103),Z5477,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2782,(R Z6187 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4022 u72 72) u106 106),Z7735,(R Z563 u76 76)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z4825 u72 72),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2241,Z5594,Z2241,Z2241⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z6484 u24 24),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u84 Z920 84),Z4352,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5113 u62 62),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5707 u62 62),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3242 128),(R Z6757 u44 44),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R Z7155 u44 44),(R u65 Z127 65)⟩,⟨Z1139,Z4555,Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z5284,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z5956,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3810,(R Z7598 u44 44),(R (R Z377 u16 16) u24 24)⟩,⟨Z1341,Z4720,Z1341,Z1341⟩,⟨Z2050,(R Z5508 u62 62),Z2050,Z2050⟩,⟨Z2817,Z6253,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4130,(R Z7797 u44 44),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z4847 u62 62) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),Z5619,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3020 u60 60),Z6538,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4394 u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1736,(R (R Z5146 u62 62) u96 96),Z1736,Z1736⟩,⟨(R u113 Z2506 113),(R (R (R Z5736 u62 62) u96 96) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,Z6830,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3394,(R Z6866 u44 44),(R u65 Z28 65)⟩,⟨(R u84 Z1027 84),Z4456,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1798 103),Z5209,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2530 49),(R Z5773 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3653,Z7278,Z244⟩,⟨Z1180,Z4606,Z1180,Z1180⟩,⟨Z1954,Z5433,Z1954,Z1954⟩,⟨Z2731,Z6008,Z2731,Z2731⟩⟩,⟨⟨Z484,Z3866,(R Z7662 u24 24),Z484⟩,⟨Z1374,(R (R Z4773 u72 72) u96 96),Z1374,Z1374⟩,⟨(R Z2159 u44 44),(R (R Z5535 u96 96) u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2867,Z6377,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z756 80),Z4188,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1532 93),(R (R Z4874 u62 62) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),(R Z5657 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6602 u44 44),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R Z6977 u24 24),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),(R Z4507 u62 62),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5237,Z1831,Z1831⟩,⟨(R u49 Z2577 49),Z5807,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z291,Z3710,Z7493,Z291⟩,⟨Z1200,(R (R Z4668 u62 62) u106 106),Z1200,Z1200⟩,⟨Z1976,(R Z5455 u96 96),Z1976,Z1976⟩,⟨Z2770,Z6080,Z2770,Z2770⟩⟩,⟨⟨Z538,(R Z3994 u72 72),Z7699,Z538⟩,⟨Z1409,(R Z4808 u72 72),Z1409,Z1409⟩,⟨Z2224,Z5572,Z2224,Z2224⟩,⟨Z2893,(R Z6449 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4246 u62 62),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z4903 u62 62) u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5689 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6660,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R Z7061 u44 44),(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),(R Z4537 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1862,(R Z5264 u96 96),Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z5853,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3762,Z7542,(R u103 Z342 103)⟩,⟨Z1304,(R Z4701 u62 62),Z1304,Z1304⟩,⟨(R u103 Z2028 103),(R Z5490 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2786,Z6196,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z573 12),(R Z4030 u72 72),Z7745,(R u12 Z573 12)⟩,⟨(R u29 Z1471 29),(R (R Z4831 u72 72) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2285 124),(R Z5599 u96 96),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z2976 124),Z6500,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4363 u62 62),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5118,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2476 80),(R Z5713 u96 96),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3292 128),(R Z6772 u44 44),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨Z141,Z3613,(R Z7203 u24 24),Z141⟩,⟨Z1144,Z4567,Z1144,Z1144⟩,⟨(R u109 Z1917 109),Z5303,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2670 84),Z5980,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3826,(R (R Z7636 u24 24) u44 44),(R u1 Z408 1)⟩,⟨Z1347,(R Z4732 u62 62),Z1347,Z1347⟩,⟨(R u103 Z2059 103),(R Z5514 u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2823 103),(R Z6268 u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z692 u16 16),Z4139,(R Z7801 u44 44),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R Z5634 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3029 124),(R Z6544 u44 44),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u84 Z970 84),Z4404,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1754,Z5156,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R (R Z5741 u62 62) u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3333,Z6839,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38045 ok38045)
