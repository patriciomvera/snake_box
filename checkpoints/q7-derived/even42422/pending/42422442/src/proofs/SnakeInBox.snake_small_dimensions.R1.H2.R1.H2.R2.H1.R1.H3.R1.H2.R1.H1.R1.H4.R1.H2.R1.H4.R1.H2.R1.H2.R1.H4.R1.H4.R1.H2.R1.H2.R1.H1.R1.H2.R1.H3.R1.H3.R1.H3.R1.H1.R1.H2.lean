import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s30300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 8560117989505461846028) (lf 57349)) (node (lf 86441664369572614550798350) (lf 783709906502271000) (lf 1062963868517138480) (lf 86441664369572614550798350)) (node (lf 4362543153) (lf 7084369478396991160372) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 138002668584992) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3211625) (lf 9076734911060837531662) (lf 9597722763)) (node (lf 15637880969) (lf 7527055294175667142684) (lf 9076870070726705397868) (lf 15637880969)) (node (lf 130306155323595) (lf 105558351347776) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930637) (lf 1062957274601717828) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10035389090458612383752) (lf 89620801880094) (lf 1098960780235374614) (lf 10035389090458612383752)) (node (lf 12148170899) (lf 783713204902936606) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771155) (lf 1080981566769725526) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389566549) (lf 9002677715489687502856) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551422750854) (lf 116561319460936) (lf 1107999865461932064) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 7527136367765052981292) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 1130537656284774412) (lf 1827037) (lf 1827037)) (node (lf 1024113) (lf 9076842994153359736840) (lf 1024113) (lf 1024113)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 8781713105571002810380) (lf 7158066364012550996100)) (node (lf 35736342732825) (lf 864774699660869656) (lf 8560172056890246201400) (lf 35736342732825)) (node (lf 11953868503918762827780) (lf 963869282075787316) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7047258181) (lf 936838890701586468) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 3187075) (lf 8707538824106122330132) (lf 112710479093893)) (node (lf 59926672416811) (lf 7896026204447548293148) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 963875881695756352) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218401956012) (lf 1130534362850115672) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 86321931657363) (lf 94568939749420) (lf 8560226081394077073430) (lf 86321931657363)) (node (lf 134702591025301) (lf 864777995108745246) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986683991) (lf 738675560167014408) (lf 7986683991) (lf 7986683991)) (node (lf 69826975031351) (lf 1071931485487104008) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48929945329673) (lf 117658683949142) (lf 828752495148138532) (lf 48929945329673)) (node (lf 1548443) (lf 94566456344620) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1062934733740933134) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 8781289767206029213708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 78068547059726) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 8265096191712208519192) (lf 9002947964452679057476) (lf 10773348923200854310916)) (node (lf 5436416069) (lf 864791189248278582) (lf 5436416069) (lf 5436416069)) (node (lf 15369543845) (lf 1130534359494672422) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863536651) (lf 819744752580083736) (lf 828743699055116308) (lf 43433863536651)) (node (lf 1062952877763625100) (lf 85770363273244) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448841) (lf 117656200593480) (lf 5436448841) (lf 5436448841)) (node (lf 131407344877742) (lf 630578716770140168) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957683957892) (lf 864790095440904244) (lf 1107975676205760544) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 1080950779504345118) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621101206) (lf 1130533257969762312) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 7986815065) (lf 828737101985349640) (lf 7986815065) (lf 7986815065))) (node (node (lf 101715094446217) (lf 8264843990133075312664) (lf 9002947946860493013028) (lf 101715094446217)) (node (lf 4362575901) (lf 819750794927980590) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1130531059751780372) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 76969035431948) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 882783596853985294) (lf 9597689991)) (node (lf 11745419399) (lf 711654508266242076) (lf 9076843033735778336848) (lf 11745419399)) (node (lf 5302231115) (lf 963870381587415094) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 135250333057072) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435940873) (lf 918823944650850332) (lf 9002947938064399990804) (lf 5435940873)) (node (lf 1071952929991475342) (lf 1008892086894460956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 1080980466318344270) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 8707502788712033533960) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615985504407) (lf 107215269199936) (lf 936849882931986464) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 7822203208151649861676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 76974068727820) (lf 5973286937) (lf 5973286937)) (node (lf 1007723) (lf 7969876220142187741192) (lf 1007723) (lf 1007723))) (node (node (lf 18143888187405) (lf 7084324427007554584600) (lf 8707836071577133973542) (lf 18143888187405)) (node (lf 4362592287) (lf 95665967923246) (lf 4362592287) (lf 4362592287)) (node (lf 6510288977) (lf 972862741730230294) (lf 6510288977) (lf 6510288977)) (node (lf 3178789) (lf 9002749775282748817420) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 8560172032700990390284) (lf 1204357)) (node (lf 999886538786652302) (lf 8264952076524132401176) (lf 1062968266563715120) (lf 999886538786652302)) (node (lf 106115624304824) (lf 819754096684089396) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 129752774836256) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3178861) (lf 9076842997451894620174) (lf 13624270987)) (node (lf 127555698213000) (lf 6715425576528734748700) (lf 127555698213000) (lf 127555698213000)) (node (lf 130305886871693) (lf 105561572573248) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630988) (lf 1130537660042870852) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 9002758787979561713686) (lf 10134659219)) (node (lf 16308920467) (lf 8264952079822667284510) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237781) (lf 123153759043680) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706483601589) (lf 6789077433839769534472) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759301653) (lf 1080976073842098252) (lf 1108004263508508704) (lf 31337759301653)) (node (lf 12416622745) (lf 864785694777147436) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 85221680873486) (lf 1810587) (lf 1810587)) (node (lf 925761) (lf 9003083039456151584776) (lf 925761) (lf 925761)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 666610812324053006) (lf 2483101701)) (node (lf 4362346521) (lf 1008889885857742872) (lf 8560262128882793775160) (lf 4362346521)) (node (lf 117111747289221) (lf 8265096207105371308084) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 1130537657895387172) (lf 7852564549) (lf 7852564549))) (node (node (lf 918820095354028164) (lf 3506557) (lf 828743699054985236) (lf 918820095354028164)) (node (lf 59926672416781) (lf 864776895194464284) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214671) (lf 1080969472007602240) (lf 5302214671) (lf 5302214671)) (node (lf 69826572574799) (lf 1130533264412213352) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670547) (lf 864786796906020910) (lf 8707836062781040951318) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 864777998195752990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376054807) (lf 85221278351368) (lf 6376054807) (lf 6376054807)) (node (lf 135805928259766) (lf 738665108900970504) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48932092911641) (lf 123156242088032) (lf 1044925280483147812) (lf 48932092911641)) (node (lf 1564827) (lf 963864886713696300) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 698140415546802196) (lf 6241820749) (lf 6241820749)) (node (lf 3457291) (lf 666609713886167052) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 972855590743441422) (lf 13221666949)) (node (lf 15369347237) (lf 963853891597418520) (lf 9002983993249698086980) (lf 15369347237)) (node (lf 5973352521) (lf 864791192335286326) (lf 5973352521) (lf 5973352521)) (node (lf 860263) (lf 138001057775664) (lf 860263) (lf 860263))) (node (node (lf 783713206178758790) (lf 1008895936929988632) (lf 1062930883168043028) (lf 783713206178758790)) (node (lf 26941189316623) (lf 918820094212669468) (lf 26941189316623) (lf 26941189316623)) (node (lf 7584096337) (lf 131949851967560) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 7231754255613330292744) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 17044108140551) (lf 1008905283517022260) (lf 1062940778772611104) (lf 17044108140551)) (node (lf 101717107957927) (lf 954849990877544478) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 1130537656016338952) (lf 48934106603545) (lf 48934106603545)) (node (lf 958553) (lf 1044909887320358920) (lf 958553) (lf 958553))) (node (node (lf 972861642219094152) (lf 6346391613663047041048) (lf 8781623046772594769956) (lf 972861642219094152)) (node (lf 8389107765) (lf 819750798149206062) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 1098963531162615828) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 972854491231813644) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 1062927584633159694) (lf 11208351879)) (node (lf 127005875364007) (lf 711654511353249820) (lf 9076897076931306881104) (lf 127005875364007)) (node (lf 15772246155) (lf 100064014483510) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960349040712) (lf 1130517868027969592) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2214699017) (lf 89620667662364) (lf 8707908119275567382548) (lf 2214699017)) (node (lf 3288719405) (lf 6420241643651337650206) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158341) (lf 117656200593486) (lf 64327135158341) (lf 64327135158341)) (node (lf 1085498367919587536) (lf 5534689829625983565832) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782161559) (lf 954870336271843392) (lf 1098979471933243424) (lf 118209782161559)) (node (lf 31339772813337) (lf 783720901618548780) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622493337) (lf 882790748511567884) (lf 123709622493337) (lf 123709622493337)) (node (lf 8389566525) (lf 9076680864566774104072) (lf 8389566525) (lf 8389566525))) (node (node (lf 85837127663781805736280076) (lf 8264916047727113371672) (lf 9076897053841562697766) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 1008901980485697582) (lf 8523341879) (lf 8523341879)) (node (lf 123709890961617) (lf 1130534358420930582) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309861) (lf 7969741114352389636108) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 9002947933666353479692) (lf 1204359)) (node (lf 18144022470681) (lf 8264961083723387158552) (lf 1099005860212703280) (lf 18144022470681)) (node (lf 12953567416) (lf 864790092957876276) (lf 12953567416) (lf 12953567416)) (node (lf 1925315) (lf 135250333057056) (lf 1925315) (lf 1925315))) (node (node (lf 3020136461) (lf 3244399) (lf 9076897040647423164430) (lf 3020136461)) (node (lf 11745468587) (lf 7822230220953321111580) (lf 11745468587) (lf 11745468587)) (node (lf 130306960662733) (lf 918839885556187200) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057873069) (lf 1130531063778312272) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7748434236364146507923) (lf 94562832187427) (lf 1098960780235505686) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 7527091324072197799966) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 698134917183275016) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 747672307484590088) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48930482233367) (lf 10939760718) (lf 1099008059235991584) (lf 48930482233367)) (node (lf 499763) (lf 1080958476085690412) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 1130494775464869902) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 6124958620587021942796) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 675618012652552206) (lf 4630618117)) (node (lf 303139) (lf 918817892102406168) (lf 9076770962947600744504) (lf 303139)) (node (lf 1026937276495052932) (lf 963869284760207412) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 882796796832153638) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707908) (lf 3506559) (lf 1044916484389994516) (lf 918828892453707908)) (node (lf 103915460010125) (lf 8265006121918684200988) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 112158642372680) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834670) (lf 1071986464089030764) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 99516071190661) (lf 107214061289518) (lf 9076897045045469675542) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 86869874901022) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 882790748243132424) (lf 119311441748119) (lf 119311441748119)) (node (lf 1112522164304265398) (lf 8707601867903835865096) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84628054252200188107210760) (lf 131954482593904) (lf 7969822192339821985828) (lf 84628054252200188107210760)) (node (lf 2056371) (lf 1080958477025542188) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 85222083657748) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 675616912067182604) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3539277) (lf 1098956382188863502) (lf 1543577607)) (node (lf 125906229502117) (lf 1080947481775046680) (lf 9076843027138708570180) (lf 125906229502117)) (node (lf 5973286921) (lf 100063880216630) (lf 5973286921) (lf 5973286921)) (node (lf 974951) (lf 118757658394672) (lf 974951) (lf 974951))) (node (node (lf 95668115988614) (lf 774708756574732316) (lf 7674674278363839266836) (lf 95668115988614)) (node (lf 91276186993368266130636814) (lf 85770363322396) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16107962577) (lf 8855392030659290234956) (lf 16107962577) (lf 16107962577)) (node (lf 7584194665) (lf 8707493781512778776584) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832446984211) (lf 98966986276916) (lf 114354578391072) (lf 47832446984211)) (node (lf 135802102669479) (lf 1008893186271871006) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106505241) (lf 698139315498287116) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852466233) (lf 1107960283043069960) (lf 7852466233) (lf 7852466233))) (node (node (lf 237595) (lf 7526983234382605828120) (lf 1044926379994775590) (lf 237595)) (node (lf 12953559221) (lf 7822284274044454305838) (lf 12953559221) (lf 12953559221)) (node (lf 8523604047) (lf 137998775877654) (lf 8523604047) (lf 8523604047)) (node (lf 3522845) (lf 1107962482066194444) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4899151881) (lf 3318163) (lf 7674674275065304383502) (lf 4899151881)) (node (lf 11208532105) (lf 7084324429206577840156) (lf 9076843038133824847960) (lf 11208532105)) (node (lf 59928820162629) (lf 8855401025763917086774) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1130534360702631992) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436088333) (lf 774708756708950046) (lf 738672804677025814) (lf 5436088333)) (node (lf 4362477613) (lf 774706005648179230) (lf 4362477613) (lf 4362477613)) (node (lf 64327403610133) (lf 8456732750) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 666607514862911496) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488007) (lf 1080971125838446656) (lf 1044942872669356064) (lf 100615985488007)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 1130522263121756172) (lf 778333) (lf 778333)) (node (lf 1040509) (lf 8781587002582412951560) (lf 1040509) (lf 1040509))) (node (node (lf 990895282651873428) (lf 6715398552731947221016) (lf 1098979471933243440) (lf 990895282651873428)) (node (lf 12953575607) (lf 8855392014166615818286) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 90170355646496) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227943) (lf 882782497342357516) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 9002983962463372509196) (lf 1335435)) (node (lf 53328528793625) (lf 864774696171208728) (lf 1108016358136594480) (lf 53328528793625)) (node (lf 1728707) (lf 7822338320538517733428) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 90170355744804) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3539313) (lf 7231799298206673846292) (lf 95118293049483)) (node (lf 15772016811) (lf 7084369465202851627036) (lf 15772016811) (lf 15772016811)) (node (lf 121509793800333) (lf 105561572622400) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 1044953871208480856) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190542357) (lf 94568939372588) (lf 7674728322658879438870) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 819742001921966110) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 698140414741495816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 936823494652723208) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619751945) (lf 116561319805012) (lf 747687701318516772) (lf 18143619751945)) (node (lf 94905178124558540946620442) (lf 7822338316140471222316) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 882790748645785614) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 7674485122781442850828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9002686725987477143566) (lf 9463472261)) (node (lf 1400995) (lf 1008889885857792024) (lf 7969930296323065118788) (lf 1400995)) (node (lf 5839069191) (lf 1080962875072053300) (lf 5839069191) (lf 5839069191)) (node (lf 15906676933) (lf 1044926383417786406) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301854223) (lf 878288798956634136) (lf 738671705970737172) (lf 5301854223)) (node (lf 1062952877763674276) (lf 918820090991411228) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436465229) (lf 1008922871206674504) (lf 5436465229) (lf 5436465229)) (node (lf 131957436268774) (lf 1108019656671526939) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 6641530511650192507012) (lf 107214061666350) (lf 882795691481792544) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 918821193858514974) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568621101266) (lf 1130522262853320712) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7986913337) (lf 747672308155727880) (lf 7986913337) (lf 7986913337))) (node (node (lf 119307280507029) (lf 6346382606463792283672) (lf 8707745998485074772004) (lf 119307280507029)) (node (lf 9224227824150015983770) (lf 810743598760230958) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 1130511268542185492) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 8707538819708075819020) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3539279) (lf 747675606690611214) (lf 122887)) (node (lf 10847144907794593103878) (lf 6420178592157042720796) (lf 8707836094666878156880) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 7896125297933001785398) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 129752774836272) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288457229) (lf 810737553593761820) (lf 7674728321559367811092) (lf 3288457229)) (node (lf 131403384938639) (lf 954848891365916700) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 1008918475173527628) (lf 14430150867) (lf 14430150867)) (node (lf 7584161841) (lf 639585917098639368) (lf 7584161841) (lf 7584161841))) (node (node (lf 84023517546404981246148614) (lf 1080971125167358006) (lf 130849266073632) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 86869875327006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 747682759690207244) (lf 48933972287513) (lf 48933972287513)) (node (lf 7047159865) (lf 8781478916191355863048) (lf 7047159865) (lf 7047159865))) (node (node (lf 1302683) (lf 711652312329994264) (lf 7969876236634862157862) (lf 1302683)) (node (lf 12685058205) (lf 864786794422992942) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 137998776008726) (lf 15101321375) (lf 15101321375)) (node (lf 3473695) (lf 7231862344203410636812) (lf 3473695) (lf 3473695)))) (node (node (node (lf 83572078723204) (lf 3514795) (lf 9002893891570336563214) (lf 83572078723204)) (node (lf 15637733513) (lf 774704906136551452) (lf 9076870059731589120088) (lf 15637733513)) (node (lf 59928551661581) (lf 1008906380545622070) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 972885282054144068) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436219401) (lf 810737553727979550) (lf 936831191234117654) (lf 5436219401)) (node (lf 1466419) (lf 7822203200455068467230) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 116556689277012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 7969660047360073564168) (lf 16577880275) (lf 16577880275))) (node (node (lf 7895918115861830975622) (lf 107215269642304) (lf 972891874627551264) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 7896026213243641315372) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 1062934733606715404) (lf 778315) (lf 778315)) (node (lf 1040497) (lf 8707836055084459556872) (lf 1040497) (lf 1040497))) (node (node (lf 18144022421519) (lf 783709903281045528) (lf 1062957271447273520) (lf 18144022421519)) (node (lf 12819292319) (lf 1008901982364893230) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 101165472088096) (lf 876647) (lf 876647)) (node (lf 3375405) (lf 1062926485121531916) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3408175) (lf 8707691942095406694412) (lf 9518673074317735018500)) (node (lf 86441664369572064459407374) (lf 6715425574329711493144) (lf 1098992666072973360) (lf 86441664369572064459407374)) (node (lf 4362543137) (lf 7822239241346715402292) (lf 4362543137) (lf 4362543137)) (node (lf 1876163) (lf 138003205521440) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3228009) (lf 8560262105793049591822) (lf 11476770955)) (node (lf 101166211170440) (lf 783712102304301084) (lf 9076897092324469669996) (lf 101166211170440)) (node (lf 114912724082829) (lf 963875879145504832) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 1130533261996294212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090458612367368) (lf 89620801896478) (lf 1107967979624333334) (lf 10035389090458612367368)) (node (lf 16308936883) (lf 783713205037154334) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 117656200904790) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566517) (lf 9076464691784659927048) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 117660831105096) (lf 1044953867785797664) (lf 1253401)) (node (lf 12416639129) (lf 864785691690139692) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 1130538755796418572) (lf 1810643) (lf 1810643)) (node (lf 1024097) (lf 8781713103371979554824) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1089541) (lf 3473723) (lf 9003074034455920082956) (lf 1089541)) (node (lf 53328528777241) (lf 864774699795087384) (lf 9002893914660080746552) (lf 53328528777241)) (node (lf 11953940561512800755716) (lf 1008905279020580916) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3219847) (lf 738671705165398036) (lf 112711552835717)) (node (lf 33538393350181) (lf 8264961085922410414108) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 963875881829974080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 1130537661385048152) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190675) (lf 107213927448620) (lf 8781587010278994346006) (lf 99516071190675)) (node (lf 103915996881045) (lf 7822284265248361283614) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401623) (lf 1130493675550572552) (lf 5973401623) (lf 5973401623)) (node (lf 135805995245751) (lf 1098953083653980168) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48932092846101) (lf 117660831432790) (lf 882795691481890852) (lf 48932092846101)) (node (lf 2056381) (lf 8855392013067104190508) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1071941932995690510) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 9002650696090946486284) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 828740400520101902) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 954846692208443416) (lf 8560262135479863541828) (lf 10773348927598900822020)) (node (lf 5973286981) (lf 7822284278442500816950) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041038983332) (lf 1130537658029604902) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863667727) (lf 864780748853870616) (lf 882786895388868628) (lf 43433863667727)) (node (lf 1433647) (lf 918820091125661724) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 123153624596552) (lf 6510223437) (lf 6510223437)) (node (lf 1974385) (lf 6124949611188743929864) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309060) (lf 107214463893556) (lf 91262686642208) (lf 7822230220957885309060)) (node (lf 65424633159703) (lf 86869740732446) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 1071941932593037320) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986815033) (lf 882780298319101960) (lf 7986815033) (lf 7986815033))) (node (node (lf 119307280490633) (lf 8855139800492854706200) (lf 9076734923155465437220) (lf 119307280490633)) (node (lf 8389140541) (lf 7896026214343152943150) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 1062934734143586324) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 828739301008474124) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 936826793187737614) (lf 10134560903)) (node (lf 15503581351) (lf 7822131141761518780444) (lf 8781713142954398154832) (lf 15503581351)) (node (lf 7181295691) (lf 1008906378532208694) (lf 7181295691) (lf 7181295691)) (node (lf 1108016365787996326) (lf 138005219033136) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 3288604687) (lf 918841536836894748) (lf 8560262109091584475156) (lf 3288604687)) (node (lf 1071961176664260750) (lf 1080949680798302236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 116556554731598) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074449) (lf 8781289765007005958152) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118208171548823) (lf 918841539252813888) (lf 972878680487821344) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 7895990184446622285868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103971162662587912732344344) (lf 137998104920076) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056435) (lf 8560172030501967134728) (lf 2056435) (lf 2056435))) (node (node (lf 85835946946058649289785356) (lf 774702703623634968) (lf 8781623047872106397734) (lf 85835946946058649289785356)) (node (lf 8523358271) (lf 918829986730311726) (lf 8523358271) (lf 8523358271)) (node (lf 6510223393) (lf 1130531059885998102) (lf 6510223393) (lf 6510223393)) (node (lf 3195173) (lf 747674507178983436) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 8707745985290935238668) (lf 1335429)) (node (lf 999903581552459926) (lf 810731504132325400) (lf 1071975465952673840) (lf 999903581552459926)) (node (lf 106115624304824) (lf 7822284277342989189172) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 130852286480416) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 8781713106670514438158) (lf 7453250302387237781643)) (node (lf 127555698196616) (lf 7084360458003596869660) (lf 127555698196616) (lf 127555698196616)) (node (lf 121510062301381) (lf 918839882334961728) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 1130538759554515012) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 882787994900496406) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 810734802667208734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 131949852065904) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706416615636) (lf 7969669054559328321544) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 48929945346069) (lf 112163273277516) (lf 1062977062656868384) (lf 48929945346069)) (node (lf 12953526425) (lf 864785694911365164) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 137998239006734) (lf 1827027) (lf 1827027)) (node (lf 794689) (lf 9076897037348888281096) (lf 794689) (lf 794689)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 666610813397794830) (lf 4630585349)) (node (lf 6509830169) (lf 1080947480969412632) (lf 8707836081472738623544) (lf 6509830169)) (node (lf 1026937276964839618) (lf 954862085371232308) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7852564517) (lf 91269867372582) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3539325) (lf 882786895388737556) (lf 918828891447050372)) (node (lf 59926403915789) (lf 7527136358968959959068) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 1080969472141819968) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574767) (lf 1130534363923857512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321931657349) (lf 878307492130979886) (lf 9002983967960930648086) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 864777998329970718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667543) (lf 137997836484616) (lf 7986667543) (lf 7986667543)) (node (lf 135805928128694) (lf 6789140484234552836104) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 48932092846089) (lf 123158389571680) (lf 1098968476816900132) (lf 48932092846089)) (node (lf 2056383) (lf 1008900882853265452) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 1130485979774369812) (lf 8389369941) (lf 8389369941)) (node (lf 3375377) (lf 8559955859918876213260) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 1044913185855111182) (lf 13221798021)) (node (lf 12148056197) (lf 8855446045267516456984) (lf 9076770969544670511172) (lf 12148056197)) (node (lf 7047094345) (lf 864791192469504054) (lf 7047094345) (lf 7047094345)) (node (lf 7047274535) (lf 107762541953072) (lf 7047274535) (lf 7047274535))) (node (node (lf 86871016292486) (lf 89620399226904) (lf 1071938082557001748) (lf 86871016292486)) (node (lf 61026184060967) (lf 918820094346887196) (lf 61026184060967) (lf 61026184060967)) (node (lf 132506252353741) (lf 8456732744) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211049) (lf 7674476113383164837896) (lf 7584211049) (lf 7584211049))) (node (node (lf 30238650343447) (lf 1080962877555081268) (lf 1071947978161569824) (lf 30238650343447)) (node (lf 105015777091751) (lf 8855401012569777553438) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 1107970729612066824) (lf 53332287348809) (lf 53332287348809)) (node (lf 958521) (lf 1062924286098276360) (lf 958521) (lf 958521))) (node (node (lf 972878684850667656) (lf 6420178589958019465240) (lf 9002983975657512042532) (lf 972878684850667656)) (node (lf 4094009373) (lf 864786790799114286) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1130537656821645332) (lf 6376054863) (lf 6376054863)) (node (lf 3440925) (lf 1044912086343483404) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 1071934784022118414) (lf 11208417415)) (node (lf 127005338427527) (lf 711654511487467548) (lf 8707908156658962727000) (lf 127005338427527)) (node (lf 1053954476615417994) (lf 8855392018564662329398) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145191) (lf 1130522266074546232) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288440841) (lf 107212853706780) (lf 9076843000750429503508) (lf 3288440841)) (node (lf 62125695688749) (lf 7084324430306089467934) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 123153758814286) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507124990160) (lf 666607513789169672) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 100615985488019) (lf 963877535526600768) (lf 1107986671322202144) (lf 100615985488019)) (node (lf 3825655861) (lf 7527082324569524437036) (lf 3825655861) (lf 3825655861)) (node (lf 119311374647448) (lf 1130511268005314572) (lf 119311374647448) (lf 119311374647448)) (node (lf 114852565098911132447113276) (lf 7969930263337716285448) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 8855211858086892765208) (lf 882806686598234160) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 1080959575597367342) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714764496) (lf 1130537656955863062) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326245) (lf 8560036924712169029644) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 9076734909961325903884) (lf 1335431)) (node (lf 2214846493) (lf 8855256894083166552088) (lf 1108013059601662000) (lf 2214846493)) (node (lf 12953551032) (lf 954862082686779444) (lf 12953551032) (lf 12953551032)) (node (lf 1925283) (lf 135248185573408) (lf 1925283) (lf 1925283))) (node (node (lf 5167620109) (lf 3285391) (lf 675621310113693716) (lf 5167620109)) (node (lf 11611234443) (lf 8264952078723155656732) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 954868679756595264) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307900154029) (lf 1062963871671484496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 107213927022636) (lf 1107967979624464406) (lf 1220629)) (node (lf 64325255864341) (lf 819741998834958366) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 698136016694919176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 74770012176392) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301641) (lf 13087244366) (lf 1108015258624950304) (lf 31337759301641)) (node (lf 516147) (lf 94566322077740) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 85221681004558) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 639588116121894924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 7674521152677973508110) (lf 2483200005)) (node (lf 319523) (lf 8855355973274968883224) (lf 9003056044246666379320) (lf 319523)) (node (lf 8412670172895966150788) (lf 1008905280899776564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1130511269750145062) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3539327) (lf 1062930883167911956) (lf 1171471)) (node (lf 130304812884133) (lf 8855301932278463594524) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 131948912164936) (lf 44535523156041) (lf 44535523156041)) (node (lf 110620845065368920025317422) (lf 1130534364192292972) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626117) (lf 1008901984982138926) (lf 747687700647411744) (lf 99516339626117)) (node (lf 1499191) (lf 7896125284738862252062) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1130511267736879112) (lf 122610110881943) (lf 122610110881943)) (node (lf 974965) (lf 8781388844198808289288) (lf 974965) (lf 974965))) (node (node (lf 84628054252200188107194376) (lf 10939777148) (lf 8707691955289546227748) (lf 84628054252200188107194376)) (node (lf 1400987) (lf 94566456721452) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 137998641790996) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 675616913140924428) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 1107963581577822222) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 1080947481909264408) (lf 9076861041537218084932) (lf 8412526040113556504708)) (node (lf 7047028745) (lf 100064014434358) (lf 7047028745) (lf 7047028745)) (node (lf 7986798631) (lf 138003205521456) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 878296495806578716) (lf 7969822183543728963604) (lf 783713206178758790)) (node (lf 91277957943850287122169894) (lf 8265096193911231774748) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131956429430988) (lf 954875279510765644) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722695729) (lf 9002641686692668473352) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447049751) (lf 864791194952532022) (lf 118753161773088) (lf 47832447049751)) (node (lf 135802102669463) (lf 1008893186406088734) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 85221546655756) (lf 5973401625) (lf 5973401625)) (node (lf 860249) (lf 7674674271766769500168) (lf 860249) (lf 860249))) (node (node (lf 253979) (lf 711652309242986520) (lf 1098969576328527910) (lf 253979)) (node (lf 12953559213) (lf 7896071250339426730030) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 747682760361295894) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 6125057699778824273932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 7674728318260832927758) (lf 9740205143286557491204)) (node (lf 15637733541) (lf 774704902646890524) (lf 8781713147352444665944) (lf 15637733541)) (node (lf 44535388872717) (lf 963870384137617462) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1130537659237564472) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219405) (lf 878296495940796446) (lf 747680004065984534) (lf 5436219405)) (node (lf 7583703085) (lf 774706005782396958) (lf 7583703085) (lf 7583703085)) (node (lf 51132995510293) (lf 1008922873085821012) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395719213236274) (lf 6789068426640514777096) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118208171532423) (lf 105564056027200) (lf 1062957271447273504) (lf 118208171532423)) (node (lf 3825639449) (lf 8855247897879028072492) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 1044920335097200652) (lf 761939) (lf 761939)) (node (lf 8523849841) (lf 9002947931467330224136) (lf 8523849841) (lf 8523849841))) (node (node (lf 990895282651873420) (lf 7084333434206809341976) (lf 936856480001851440) (lf 990895282651873420)) (node (lf 12953575599) (lf 954858786970566702) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062288) (lf 137999849668640) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260711) (lf 936825693676109836) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597579) (lf 3178809) (lf 9076770938758344933388) (lf 1597579)) (node (lf 4362346527) (lf 7822284261949826400280) (lf 1108019656671526960) (lf 4362346527)) (node (lf 1613893) (lf 8265060178308352278580) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130504672546062372) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 3473779) (lf 7674521155976508391444) (lf 112710479093899)) (node (lf 15771984011) (lf 7527091322972686172188) (lf 15771984011) (lf 15771984011)) (node (lf 130305886822541) (lf 8855392024062220468288) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152652) (lf 1130531064315183192) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46732801155093) (lf 107213927071788) (lf 7969876227838769135638) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 819742002056183838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1130485978969063432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 972852292208558088) (lf 8523800631) (lf 8523800631))) (node (node (lf 31338296188949) (lf 1080981571400237142) (lf 7231871364596804927524) (lf 31338296188949)) (node (lf 1564861) (lf 918828890305691692) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 936833944174329870) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 7969633027961332547596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 9076473702282449567758) (lf 10000343173)) (node (lf 1466531) (lf 1080947480969461784) (lf 8560226106682844512324) (lf 1466531)) (node (lf 1468229558850879494) (lf 98964503232564) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 15906676901) (lf 1130531060959739942) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301985295) (lf 774708756306296856) (lf 7674584206371291693076) (lf 5301985295)) (node (lf 1062944631225090188) (lf 85767142047772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465225) (lf 116556554731592) (lf 5436465225) (lf 5436465225)) (node (lf 1080995317913796782) (lf 1108019657007087732) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822122132367603810436) (lf 95668451393582) (lf 936838887815544864) (lf 7822122132367603810436)) (node (lf 65424767508503) (lf 954849988058923038) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917878962176150) (lf 1044920334828765192) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 974953) (lf 7674593206973476683784) (lf 974953) (lf 974953))) (node (node (lf 101715094462601) (lf 7084252369413516525592) (lf 7969930278730879074340) (lf 101715094462601)) (node (lf 1548349) (lf 810743598894448686) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 936833944576983060) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 9076473701182937939980) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 7969741115451901263886) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 6641539521041959993372) (lf 9002983999846767853648) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 918834387863830582) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 130852286480432) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940877) (lf 864780749122306076) (lf 7969876226739257507860) (lf 5435940877)) (node (lf 131404458745999) (lf 963856090486456348) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309199059) (lf 1080976069077368908) (lf 16309199059) (lf 16309199059)) (node (lf 62129454063665) (lf 7231763262812585050120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87421443301523) (lf 100066497888310) (lf 134148203610144) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 7084333445201925619756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 1130494775330652172) (lf 5973385241) (lf 5973385241)) (node (lf 1024123) (lf 9002839845076273135624) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 711652312464211992) (lf 8707745999584586399782) (lf 1269907)) (node (lf 12684992669) (lf 95662746697774) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1130504671606538262) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 7969732107153134878732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1138699) (lf 3162467) (lf 9076680867865308987406) (lf 1138699)) (node (lf 12416491657) (lf 774704906270769180) (lf 9076897081329353392216) (lf 12416491657)) (node (lf 100344237589254090412032012) (lf 1080963974449463350) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 1130522266879852612) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436219425) (lf 864780749256523806) (lf 972859988789952534) (lf 5436219425)) (node (lf 3691421747) (lf 7895990176750040891422) (lf 3691421747) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 1008923972597448790) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 8559955857719852957704) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551489900690) (lf 112163272884296) (lf 1044949469739221024) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 8264961094718503436332) (lf 12416639157) (lf 12416639157)) (node (lf 1007711) (lf 1130533258238197772) (lf 1007711) (lf 1007711)) (node (lf 1040481) (lf 9002983960264349253640) (lf 1040481) (lf 1040481))) (node (node (lf 86440483642843358226989070) (lf 8264925054926368129048) (lf 1098986069003108400) (lf 86440483642843358226989070)) (node (lf 12819226783) (lf 1008901982499110958) (lf 12819226783) (lf 12819226783)) (node (lf 13060808272824844976162) (lf 107762541953056) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3391789) (lf 1098955282677366796) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1106053) (lf 3457327) (lf 9076626823570268815372) (lf 1106053)) (node (lf 105014031999119) (lf 7084360455804573614104) (lf 1107999865461932080) (lf 105014031999119)) (node (lf 4362477601) (lf 8264961099116549947444) (lf 4362477601) (lf 4362477601)) (node (lf 1876131) (lf 127553751547936) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3309929) (lf 8781623034677966864398) (lf 13624254603)) (node (lf 127555698213028) (lf 8855220867485170778140) (lf 127555698213028) (lf 127555698213028)) (node (lf 130305886871749) (lf 1080969471201968192) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 1071964473856475204) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1543675923) (lf 107212987940894) (lf 738672805482364950) (lf 1543675923)) (node (lf 12282388627) (lf 7084360459103108497438) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1080987064193646688) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 675614713043927048) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143619768341) (lf 13087244360) (lf 1062968266563715104) (lf 18143619768341)) (node (lf 12953526453) (lf 7822284272944942678060) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 698139315632504846) (lf 1810635) (lf 1810635)) (node (lf 1024065) (lf 9003074032256896827400) (lf 1024065) (lf 1024065)))) (node (node (node (lf 872488965) (lf 3506491) (lf 9076861010750892507148) (lf 872488965)) (node (lf 4362346525) (lf 83568118792216) (lf 7969930289725995352120) (lf 4362346525)) (node (lf 11953940565910847266820) (lf 98964368638004) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 3416479) (lf 747678904554356756) (lf 112711552966797)) (node (lf 26941055082509) (lf 819740902410338332) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1008911877969543232) (lf 7449747535) (lf 7449747535)) (node (lf 1080994217999302828) (lf 1130538760896692312) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117108257235091) (lf 94568939765804) (lf 9076734915458884042774) (lf 117108257235091)) (node (lf 134702322458773) (lf 8265006123018195828766) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151127) (lf 747682759421771784) (lf 5839151127) (lf 5839151127)) (node (lf 135805189939383) (lf 1107960283042938888) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31338296188937) (lf 123156242071648) (lf 936838887815643172) (lf 31338296188937)) (node (lf 1564851) (lf 954857687324721196) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1130534357884059662) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 5534689831825006821388) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3539273) (lf 882783596853854222) (lf 13221601413)) (node (lf 12148121765) (lf 954846692342661144) (lf 8707836088069808390212) (lf 12148121765)) (node (lf 7047028805) (lf 7896071254737473241142) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 1130538757541249062) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 878307490654584856) (lf 972858889278455828) (lf 96217938911371)) (node (lf 26941189349415) (lf 7822338307344378200092) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223433) (lf 123153758814280) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946281) (lf 630578717843881992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 918833290969448500) (lf 828753594659684384) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 86869874950174) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 1130534357481406472) (lf 1777753) (lf 1777753)) (node (lf 7986683961) (lf 936823494652854280) (lf 7986683961) (lf 7986683961))) (node (node (lf 119309428007061) (lf 702645113075236888) (lf 8560262117887677497380) (lf 119309428007061)) (node (lf 4094074925) (lf 8855256906177794457646) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 1071941933398343700) (lf 6510338127) (lf 6510338127)) (node (lf 3490073) (lf 882782497342226444) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 972855590743572494) (lf 11208302727)) (node (lf 12282290311) (lf 8264852999531353325596) (lf 9076861048134287851600) (lf 12282290311)) (node (lf 5302214667) (lf 1080963973643878454) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 882806692436803640) (lf 1908841) (lf 1908841))) (node (node (lf 5436088335) (lf 963877533110681628) (lf 8707836061681529323540) (lf 5436088335)) (node (lf 1071961176664227982) (lf 1080949680932519964) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 116556688949326) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 9002650693891923230728) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615582834823) (lf 107215269249088) (lf 1044936275599491104) (lf 100615582834823)) (node (lf 1515577) (lf 8855220876281263800364) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 828747552983023628) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056427) (lf 8707745983091911983112) (lf 2056427) (lf 2056427))) (node (node (lf 85837127537679366701088780) (lf 7527046284777389129752) (lf 9002983976757023670310) (lf 85837127537679366701088780)) (node (lf 4228309039) (lf 954858784151945262) (lf 4228309039) (lf 4228309039)) (node (lf 106389051217826615441096736) (lf 1062934734277804054) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3227941) (lf 6789149493632830849036) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 9076680866765797359628) (lf 1597573)) (node (lf 999903581552459918) (lf 810731504266543128) (lf 1098997064119550000) (lf 999903581552459918)) (node (lf 106115624304824) (lf 8265006135112823734324) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 138005084799008) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3244397) (lf 9076861011850404134926) (lf 1155085)) (node (lf 1400875) (lf 810733699665920028) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 7822338327135587500096) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630434348) (lf 1130522267685158992) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 1044917583901753366) (lf 12013723795)) (node (lf 1482805) (lf 810734802801426462) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 10402881584) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706416615604) (lf 8707538817509052563464) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 18143619768329) (lf 112163273293900) (lf 1099005860212703264) (lf 18143619768329)) (node (lf 864792845495992472) (lf 918828887084433452) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 738675560569667598) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 639588115048153100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 8707529813608332689422) (lf 1409392645)) (node (lf 6510092321) (lf 83571205799960) (lf 8781623057767711047736) (lf 6510092321)) (node (lf 954875284410613892) (lf 954862085505450036) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778560549) (lf 137999849750566) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828892453707914) (lf 3383707) (lf 936830091722489876) (lf 918828892453707914)) (node (lf 90673421238059478307651596) (lf 864776895597117468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731087) (lf 105561572999232) (lf 7449731087) (lf 7449731087)) (node (lf 62129856700463) (lf 1130537662458789992) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339658901) (lf 107214061240366) (lf 9076843001849941131286) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 86866653675550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 828747552714588168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 7231862342004387381256) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84626873552489231146975240) (lf 131952335093872) (lf 1107975676205858852) (lf 84626873552489231146975240)) (node (lf 1466539) (lf 1008900882987483180) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 85222083526676) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 8707529812508821061644) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 1062927584633028622) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 1008889887736987672) (lf 8707908145663846449220) (lf 15369281669)) (node (lf 5436416009) (lf 963870381587365942) (lf 5436416009) (lf 5436416009)) (node (lf 909415) (lf 138001863180336) (lf 909415) (lf 909415))) (node (node (lf 95667109314694) (lf 89620399243288) (lf 1098959680723877908) (lf 95667109314694)) (node (lf 61026184060943) (lf 1080949679992717340) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034097868) (lf 112158508171340) (lf 15034097868) (lf 15034097868)) (node (lf 62129856913457) (lf 7969624018563054534664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47830836387863) (lf 1080971125033140276) (lf 1107976775717404704) (lf 47830836387863)) (node (lf 105015777091735) (lf 963857189998084126) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 1130538755527983112) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852597337) (lf 1071931485487235080) (lf 7852597337) (lf 7852597337))) (node (node (lf 972878684850651272) (lf 7084261376612771282968) (lf 9076861023945032040484) (lf 972878684850651272)) (node (lf 8389107757) (lf 7527136368864564609070) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 1130538756333289492) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 1062926485121400844) (lf 3473693) (lf 3473693)))) (node (node (node (lf 747680011046158471) (lf 3490139) (lf 1098956382188994574) (lf 747680011046158471)) (node (lf 8486322024707295297670) (lf 6420241642551826022428) (lf 8781695132953935151192) (lf 8486322024707295297670)) (node (lf 1679437) (lf 954863184882860086) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 1130531062167699512) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435924489) (lf 89620667678748) (lf 9076861015148939018260) (lf 5435924489)) (node (lf 4362477615) (lf 7527046288075924013086) (lf 4362477615) (lf 4362477615)) (node (lf 64327403610181) (lf 131949717749838) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124957392) (lf 6051198663690790535176) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118208171532435) (lf 1008911880586788928) (lf 936856480001851424) (lf 118208171532435)) (node (lf 4362543159) (lf 7822230229749414133804) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687640) (lf 936833944040112140) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523800687) (lf 8560226073697495678984) (lf 8523800687) (lf 8523800687))) (node (node (lf 846763051944411276) (lf 774702707113295896) (lf 972878680487821360) (lf 846763051944411276)) (node (lf 8523341871) (lf 95665833754670) (lf 8523341871) (lf 8523341871)) (node (lf 1013431976714764496) (lf 1107970730551590934) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 8707610877302113878028) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 8560262104693537964044) (lf 1597575)) (node (lf 35736342749213) (lf 819738703387082776) (lf 1099008059235991600) (lf 35736342749213)) (node (lf 1614019) (lf 98964368588852) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 138005219033120) (lf 1990851) (lf 1990851))) (node (node (lf 5167751181) (lf 3342703) (lf 675621311187435540) (lf 5167751181)) (node (lf 15772000427) (lf 810733703155580956) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 1080969471202017344) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 1071971070926241872) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944596496403) (lf 918828892922937388) (lf 7969822184643240591382) (lf 15944596496403)) (node (lf 64324987297813) (lf 7896026205547059920926) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 1130481580922486792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705476960436) (lf 828737101985218568) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 48929945346057) (lf 13087260750) (lf 1108016358136594464) (lf 48929945346057)) (node (lf 516139) (lf 94566456295468) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 828747553117241358) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 6789041407241773760524) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 8707538820807587446798) (lf 4630683653)) (node (lf 1351843) (lf 918817895189413912) (lf 9076861034940148318264) (lf 1351843)) (node (lf 5839118409) (lf 1008905281033994292) (lf 5839118409) (lf 5839118409)) (node (lf 15638241445) (lf 936839992360697894) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154239499) (lf 734172511369134104) (lf 1098959680723746836) (lf 3154239499)) (node (lf 130303739076749) (lf 864776898684125212) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 8322138184) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090799) (lf 1099008061853302892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670533) (lf 1080971124630487086) (lf 90163174998048) (lf 117108525670533)) (node (lf 31339772796967) (lf 8855355976573503766558) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 936833943771676680) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913385) (lf 9002749773083725561864) (lf 7986913385) (lf 7986913385))) (node (node (lf 84122774184073) (lf 13087260796) (lf 7674728330355460833316) (lf 84122774184073)) (node (lf 2056363) (lf 7084360467899201519662) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130504671472320532) (lf 15101305045) (lf 15101305045)) (node (lf 3522835) (lf 7231799293808627335180) (lf 3522835) (lf 3522835)))) (node (node (node (lf 73735) (lf 3408207) (lf 738668407435853838) (lf 73735)) (node (lf 1368103) (lf 83571340443672) (lf 9003083072441500418116) (lf 1368103)) (node (lf 57729796874309) (lf 918834384776822838) (lf 57729796874309) (lf 57729796874309)) (node (lf 843815) (lf 127553751547952) (lf 843815) (lf 843815))) (node (node (lf 1006739465) (lf 783715955829489692) (lf 8707691946493453205524) (lf 1006739465)) (node (lf 91277957943850287122169870) (lf 8855392004271011168284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 963882478765523020) (lf 5839167571) (lf 5839167571)) (node (lf 7584194641) (lf 9076428662987640897544) (lf 7584194641) (lf 7584194641))) (node (node (lf 84022336846697872777953286) (lf 107214598111286) (lf 127550328537120) (lf 84022336846697872777953286)) (node (lf 135801968418967) (lf 1080950780309930014) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288981) (lf 137998104789004) (lf 6510288981) (lf 6510288981)) (node (lf 860217) (lf 7969822176946659196936) (lf 860217) (lf 860217))) (node (node (lf 221203) (lf 8264852997332330070040) (lf 7969822193439333613606) (lf 221203)) (node (lf 12953559197) (lf 8855301942174068244526) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 1130494776001740822) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 738667307924226060) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10268778631) (lf 3408225) (lf 7969876223440722624526) (lf 10268778631)) (node (lf 12416508041) (lf 7527046286976412385308) (lf 9003074076237361938520) (lf 12416508041)) (node (lf 59928820162573) (lf 963870384271835190) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1130538758749208632) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288604681) (lf 783715955963707422) (lf 828744798566613014) (lf 3288604681)) (node (lf 7583834161) (lf 7084333437505344225310) (lf 7583834161) (lf 7583834161)) (node (lf 64327135043605) (lf 1080980467123880020) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 7231790284410349322248) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 107215269625920) (lf 1098986069003108384) (lf 118209782210711)) (node (lf 4362543129) (lf 810742499248603180) (lf 4362543129) (lf 4362543129)) (node (lf 761931) (lf 1130531059214909452) (lf 761931) (lf 761931)) (node (lf 8523849825) (lf 9076734907762302648328) (lf 8523849825) (lf 8523849825))) (node (node (lf 8117414155484147122316) (lf 783709902878392344) (lf 972885277557686320) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 963865986091106350) (lf 12953575583) (lf 12953575583)) (node (lf 123709823844560) (lf 10402267168) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309863) (lf 972854491231944716) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335443) (lf 3277113) (lf 8707908114877520871436) (lf 1335443)) (node (lf 6509830175) (lf 8265006119719660945432) (lf 7674728341350577111096) (lf 6509830175)) (node (lf 46734412161093) (lf 8855355988668131672116) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 882795697320525860) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835723) (lf 3252619) (lf 7969669061156398088212) (lf 112711552835723)) (node (lf 1417261) (lf 819740899323330588) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 954868682440998976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152620) (lf 1062968269717995608) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46732801187861) (lf 1008900885470511148) (lf 8560172038198548529174) (lf 46732801187861)) (node (lf 99517816152213) (lf 864777994706092062) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 85221278220296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 1044909887320227848) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233365) (lf 117658683932758) (lf 7674593222366639472676) (lf 48930482233365)) (node (lf 1548467) (lf 918828890439909420) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1044920335231418382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 8559928838321111941132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 738668406630514702) (lf 11074084997)) (node (lf 1351717) (lf 83571205849112) (lf 8707800059272789360708) (lf 1351717)) (node (lf 1468229559387750406) (lf 864791188845625398) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16443547845) (lf 1062940781927301158) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750411) (lf 783715955561054232) (lf 8707601874500905631764) (lf 25840603750411)) (node (lf 1062952877763674252) (lf 954848888547246108) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223439) (lf 116556688949320) (lf 6510223439) (lf 6510223439)) (node (lf 131957436268718) (lf 1130538762775740532) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7822230220957885309074) (lf 107214061682734) (lf 1062939679260966944) (lf 7822230220957885309074)) (node (lf 30239992635415) (lf 963857187447881758) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1130531058946473992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974937) (lf 8707610875103090622472) (lf 974937) (lf 974937))) (node (node (lf 119307280507017) (lf 702645109585575960) (lf 8560226089090658467876) (lf 119307280507017)) (node (lf 4362575925) (lf 7084369475098456277038) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1130522263658627092) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 738667307118886924) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3424597) (lf 9076545759876487626766) (lf 188423)) (node (lf 88859811120685952352403462) (lf 7084261378811794538524) (lf 8707908152260916215888) (lf 88859811120685952352403462)) (node (lf 99135754527527676485861384) (lf 918834387998048310) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 134150821412912) (lf 16577847527) (lf 16577847527))) (node (node (lf 2214715401) (lf 878307490923020316) (lf 8560172037099036901396) (lf 2214715401)) (node (lf 855780147877691534) (lf 963856090620674076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 1080976069211586636) (lf 14295916691) (lf 14295916691)) (node (lf 111225344864161882050265136) (lf 7674485120582419595272) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 100615582834835) (lf 100066497904694) (lf 135247849455648) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 7527055302971760164908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 76969035390988) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 9076626821371245559816) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 6420241640352802766872) (lf 9002893904764476096550) (lf 1269899)) (node (lf 1564735) (lf 1080959575597318190) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 8560027917512914272268) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006739467) (lf 3195235) (lf 8781587005880947834894) (lf 1006739467)) (node (lf 15637880997) (lf 6715398554930970476572) (lf 9076861061328427384936) (lf 15637880997)) (node (lf 100344827939109294114947084) (lf 1080963974583681078) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1044942876092203076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389081661311385608) (lf 107212987547678) (lf 1044917583901622294) (lf 10035389081661311385608)) (node (lf 7717969971) (lf 8264925058224903012382) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400518164) (lf 1008923972731666518) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 8707529810309797806088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026202252887867526) (lf 10939383880) (lf 1071971067906097184) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 819749698637578284) (lf 101717107974297) (lf 101717107974297)) (node (lf 680011) (lf 1071941932861472780) (lf 680011) (lf 680011)) (node (lf 1040449) (lf 9076770936559321677832) (lf 1040449) (lf 1040449))) (node (node (lf 86441664234464075638292494) (lf 8855220865286147522584) (lf 1107993268392067120) (lf 86441664234464075638292494)) (node (lf 1581121) (lf 1080959576537169966) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 138001863180320) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 1107962482066325516) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1138821) (lf 3506479) (lf 7969876222341210996748) (lf 1138821)) (node (lf 855771350710796430) (lf 810731500642664472) (lf 1044953867785797680) (lf 855771350710796430)) (node (lf 96716463925156082222497824) (lf 819754096549871668) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925351) (lf 138004279394336) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3342697) (lf 9076770939857856561166) (lf 11476787339)) (node (lf 127554490237064) (lf 783712105525526556) (lf 127554490237064) (lf 127554490237064)) (node (lf 112713566560397) (lf 105561438355520) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 1098986071620747332) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82814444134824463330082835) (lf 783720904101576748) (lf 7674584207470803320854) (lf 82814444134824463330082835)) (node (lf 16308953267) (lf 7822230222052832739358) (lf 16308953267) (lf 16308953267)) (node (lf 134705007239381) (lf 1080987064327864416) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329169461) (lf 6124994647185017716744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 13087260744) (lf 1098997064119549984) (lf 13745439023113)) (node (lf 106115288703129) (lf 8855301941074556616748) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 698140415144149006) (lf 2056413) (lf 2056413)) (node (lf 8389533793) (lf 9076861008551869251592) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 9076897039547911536652) (lf 1409359877)) (node (lf 6509830173) (lf 954846689523990552) (lf 8560226100085774745656) (lf 6509830173)) (node (lf 11953940565911115702276) (lf 98964502855732) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605))) (node (node (lf 774704907278172292) (lf 3441021) (lf 81367081943060) (lf 774704907278172292)) (node (lf 59926672416805) (lf 819740902544556060) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465167) (lf 1008911878103760960) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 1062977065811017832) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 107213927465004) (lf 8560262110191096102934) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 8855301933377975222302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 1130494775062216712) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928259798) (lf 6125057697579801018376) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48930482233353) (lf 123158389555296) (lf 972867685371478052) (lf 48930482233353)) (node (lf 1564843) (lf 963864886579478572) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 1130538755930636302) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 666609712812425228) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 936826793187606542) (lf 11074183301)) (node (lf 11611185285) (lf 963853891463200792) (lf 8781623064364780814404) (lf 11611185285)) (node (lf 4899512329) (lf 8265006136212335362102) (lf 4899512329) (lf 4899512329)) (node (lf 7449944167) (lf 101165472088112) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 107212584845336) (lf 1044916484390125588) (lf 96217938911367)) (node (lf 26941189349391) (lf 8855355975473992138780) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965257) (lf 131949717749832) (lf 7583965257) (lf 7583965257)) (node (lf 7584211053) (lf 6789032397843495747592) (lf 7584211053) (lf 7584211053))) (node (node (lf 47830433718291) (lf 954862087988478004) (lf 882796790993436704) (lf 47830433718291)) (node (lf 93696104730989123407855638) (lf 954849990743326750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 1098963530357309448) (lf 5973401685) (lf 5973401685)) (node (lf 958569) (lf 972852292208689160) (lf 958569) (lf 958569))) (node (node (lf 119309428007049) (lf 702645113209454616) (lf 8707836070477622345764) (lf 119309428007049)) (node (lf 4094074909) (lf 819750798014988334) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 1130534358286712852) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 936825693675978764) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 1044913185855242254) (lf 10134610055)) (node (lf 100617059360903) (lf 8855148809891132719132) (lf 9076870055333542608976) (lf 100617059360903)) (node (lf 13758980235) (lf 100063880265782) (lf 13758980235) (lf 13758980235)) (node (lf 7584161865) (lf 1130511270958104632) (lf 7584161865) (lf 7584161865))) (node (node (lf 5436219407) (lf 1008895937198424092) (lf 9002983966861419020308) (lf 5436219407)) (node (lf 8781505959233624260750) (lf 85770363699228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 117656066375758) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 9076437670186895654920) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118207768879239) (lf 954868685058244672) (lf 1062950674377408544) (lf 118207768879239)) (node (lf 35737953558581) (lf 783720901484331052) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509721) (lf 1130504670935449612) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566573) (lf 9002893888271801679880) (lf 8389566573) (lf 8389566573))) (node (node (lf 85837127663781805736280084) (lf 774702704026288152) (lf 9076861025044543668262) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 963865983540903982) (lf 4228309023) (lf 4228309023)) (node (lf 123710025179345) (lf 1071941933532561430) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260709) (lf 7231871351402665394188) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 8707800028486463782924) (lf 1138823)) (node (lf 8191210140077751713934) (lf 7084369463003828371480) (lf 1108004263508508720) (lf 8191210140077751713934)) (node (lf 12953567420) (lf 864790092823658548) (lf 12953567420) (lf 12953567420)) (node (lf 1990891) (lf 135247849324571) (lf 1990891) (lf 1990891))) (node (node (lf 1946263563) (lf 3211631) (lf 9076870019049658892302) (lf 1946263563)) (node (lf 3154485291) (lf 7527082315773431414812) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 918839885421969472) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623227781164) (lf 1044949473161969744) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14161207443) (lf 878307491996762156) (lf 1062931982679670806) (lf 14161207443)) (node (lf 31339638464533) (lf 7084369466302363254814) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 129752774959212) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706416484532) (lf 9076473698983914684424) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 31338296188951) (lf 131954482479182) (lf 1108013059601661984) (lf 31338296188951)) (node (lf 516157) (lf 94563235069996) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 747682759824424974) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 6051171644292049518604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 675618011578810382) (lf 2483134469)) (node (lf 87046201075363972919820312) (lf 83571340017688) (lf 9002983986652628320312) (lf 87046201075363972919820312)) (node (lf 1026932878448541828) (lf 963869284625989684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 1130504672680280102) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3473791) (lf 972858889278324756) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 7822284264148849655836) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 112158508154952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 1130538761970434152) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108525703317) (lf 918841538044854318) (lf 9076861016248450646038) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 86869740683294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 1130504670667014152) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805122822326) (lf 7674584199774221926408) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 84628054252200188107210772) (lf 131954482577520) (lf 7674674287159932289060) (lf 84628054252200188107210772)) (node (lf 1466523) (lf 1080958476891324460) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 1130493676355878932) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 9002677717688710758412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3490125) (lf 1071934784021987342) (lf 1105927)) (node (lf 99517413499013) (lf 1008889887871205400) (lf 9003056050843736145988) (lf 99517413499013)) (node (lf 7047159881) (lf 1080963973643829302) (lf 7047159881) (lf 7047159881)) (node (lf 7449927719) (lf 114359611818032) (lf 7449927719) (lf 7449927719))) (node (node (lf 95668115988618) (lf 878288799225069596) (lf 7231952420594004721684) (lf 95668115988618)) (node (lf 61026049777679) (lf 85770229104668) (lf 61026049777679) (lf 61026049777679)) (node (lf 16107839692) (lf 112158642389068) (lf 16107839692) (lf 16107839692)) (node (lf 7584210993) (lf 8559919828922833928200) (lf 7584210993) (lf 7584210993))) (node (node (lf 47832447000599) (lf 98966986260532) (lf 107756703318048) (lf 47832447000599)) (node (lf 101717107859607) (lf 963857190132301854) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 698136016963354636) (lf 5973401673) (lf 5973401673)) (node (lf 7852597305) (lf 1098953083654111240) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269787) (lf 711652308840333336) (lf 972868784883105830) (lf 1269787)) (node (lf 8389107741) (lf 864786791201767470) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 85222217744406) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 1098955282677235724) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3539291) (lf 1107963581577953294) (lf 1122313)) (node (lf 12416508069) (lf 6715389547731715719196) (lf 9003056061838852423768) (lf 12416508069)) (node (lf 42336231399437) (lf 8265105215404137693238) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957033582820) (lf 1130533261190987832) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3288604685) (lf 107212853723164) (lf 9076897043945958047764) (lf 3288604685)) (node (lf 7583703087) (lf 8855211861385427648542) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 131949851967566) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506990739664) (lf 6124985639985762959368) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 118209782145171) (lf 1008913531800387648) (lf 972885277557686304) (lf 118209782145171)) (node (lf 3825655833) (lf 7896017206044386557996) (lf 3825655833) (lf 3825655833)) (node (lf 123159866671256) (lf 972862741059141644) (lf 123159866671256) (lf 123159866671256)) (node (lf 115457101795695841518534718) (lf 8707800026287440527368) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990878240020267148) (lf 774702707247513624) (lf 1062950674377408560) (lf 990878240020267148)) (node (lf 8523341855) (lf 95665967972398) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095064) (lf 1130538756467507222) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211559) (lf 828739301008605196) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 8707836057283482812428) (lf 1204363)) (node (lf 2214846489) (lf 819738703521300504) (lf 1108015258624950320) (lf 2214846489)) (node (lf 1663171) (lf 98964502806580) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 747687708499165220) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3482023) (lf 6789077440436839301140) (lf 42334217805837)) (node (lf 11745452171) (lf 810733703289798684) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 105561438404672) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 1130537660848177232) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 29139004497941) (lf 918841537910636588) (lf 9076626829067826954262) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 8855256897381701435422) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 698139315229851656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 882780298318970888) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846103) (lf 116559172304980) (lf 1108019656671526944) (lf 48932092846103)) (node (lf 417835) (lf 918828887218683948) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1130504671069667342) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 7231763265011608305676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 8781325797102559870990) (lf 4630814725)) (node (lf 1368227) (lf 918817895323631640) (lf 9076897063737167347768) (lf 1368227)) (node (lf 5302198279) (lf 1080962874937835572) (lf 5302198279) (lf 5302198279)) (node (lf 16443613413) (lf 1130522264866586662) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154370575) (lf 878287699444989976) (lf 1107966880112705556) (lf 3154370575)) (node (lf 846771849111306380) (lf 864776898818342940) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434573) (lf 8456355912) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058031) (lf 1130538762373087342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136348821) (lf 95668451377198) (lf 828752495148040224) (lf 117110136348821)) (node (lf 31339772698647) (lf 918821193724297246) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 972862740790706184) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913369) (lf 9076536749378697986056) (lf 7986913369) (lf 7986913369))) (node (node (lf 101715094462613) (lf 5829873772398985314328) (lf 7969876235535350530084) (lf 101715094462613)) (node (lf 2056347) (lf 7896017207143898185774) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 882790749048438804) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 8559964867118130970636) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 7674584203072756809742) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 6346391615862070296604) (lf 8560262142076933308496) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 7822338321638029361206) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 138004279394352) (lf 16040927463) (lf 16040927463))) (node (node (lf 2214715405) (lf 878297595318222876) (lf 9002839851673342902292) (lf 2214715405)) (node (lf 131403384971407) (lf 954848891231698972) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933395) (lf 963882478899740748) (lf 5704933395) (lf 5704933395)) (node (lf 7584194609) (lf 639585916024897544) (lf 7584194609) (lf 7584194609))) (node (node (lf 84023517438318590189256710) (lf 963877534855512118) (lf 129749620228128) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 1080950780444147742) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 738675560435449868) (lf 5973385289) (lf 5973385289)) (node (lf 729145) (lf 8707691939896383438856) (lf 729145) (lf 729145))) (node (node (lf 1286299) (lf 8855148807692109463576) (lf 7674728331454972461094) (lf 1286299)) (node (lf 12685058221) (lf 864786794288775214) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 85222217875478) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 6789140486433576091660) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10268778629) (lf 3490145) (lf 8560172033800502018062) (lf 10268778629)) (node (lf 15637880999) (lf 8855211860285916020764) (lf 9076861052532334362712) (lf 15637880999)) (node (lf 51132458639373) (lf 1008906380411404342) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 936856485035114564) (lf 16040943819) (lf 16040943819))) (node (node (lf 5436088329) (lf 878297595452440606) (lf 882787994900365334) (lf 5436088329)) (node (lf 11216124835161333678124) (lf 783713201815928862) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762089264516544363790356) (lf 1080980467258097748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 7674512142180183867400) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715326495144419672198) (lf 105564056043584) (lf 1107993268392067104) (lf 6715326495144419672198)) (node (lf 11511056563710617616408) (lf 7527091331768779194412) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778323) (lf 1062926485121359884) (lf 778323) (lf 778323)) (node (lf 8523849793) (lf 8560262102494514708488) (lf 8523849793) (lf 8523849793))) (node (node (lf 1302559) (lf 7527055291976643887128) (lf 1044942872669356080) (lf 1302559)) (node (lf 12819292335) (lf 963865986225324078) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 8254783520) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 1044912086343614476) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 9076842996352382992396) (lf 1597587)) (node (lf 2214830105) (lf 8855301930079440338968) (lf 7969876246530466807864) (lf 2214830105)) (node (lf 55531042086981) (lf 918833288352202804) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 936838887815544859) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3449251) (lf 8559964871516177481748) (lf 95118293049477)) (node (lf 26941055131685) (lf 7822239228152575868956) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 954868682575216704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 1130533263338471512) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83418980840614172431630340) (lf 1080971124496269356) (lf 9076680872263355498518) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 7527136360068471586846) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 137997836353544) (lf 1761367) (lf 1761367)) (node (lf 65428660084791) (lf 1062924286098145288) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 31337759285257) (lf 117660831416406) (lf 7969741127546529169444) (lf 31337759285257)) (node (lf 1548459) (lf 1008900880974069804) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1130531059349127182) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 8707502790911056789516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 747675606019473422) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 83571340066840) (lf 8781587035567761784900) (lf 10773348927599370608674)) (node (lf 1468229559387799558) (lf 7527136373262611120182) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 16443547813) (lf 1071947981182058534) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794827) (lf 810737553325326360) (lf 8707610881700160389140) (lf 43432789794827)) (node (lf 8707709974640019669132) (lf 85770229055516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965263) (lf 117656066375752) (lf 7583965263) (lf 7583965263)) (node (lf 131957436235950) (lf 5239505895649074839560) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822230218758660702340) (lf 819754099167117364) (lf 1098968476816801824) (lf 7822230218758660702340)) (node (lf 65424633258007) (lf 1008893184392675358) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108004270019068054) (lf 1062934733338279944) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 974905) (lf 9002758780282980319240) (lf 974905) (lf 974905))) (node (node (lf 119309428007063) (lf 7526974227183351070744) (lf 8781587017975575740452) (lf 119309428007063)) (node (lf 4362575917) (lf 7527091332868290822190) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1044920335634071572) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 747674506507845644) (lf 3375385) (lf 3375385)))) (node (node (node (lf 319495) (lf 3539285) (lf 828740400520232974) (lf 319495)) (node (lf 12282355879) (lf 7526983236581629083676) (lf 9003056057440805912656) (lf 12282355879)) (node (lf 1663051) (lf 954863182198456374) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 138005084799024) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288457225) (lf 107212853280796) (lf 8560226080294565445652) (lf 3288457225)) (node (lf 1071961176664260774) (lf 1008892086760243228) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 112158642765900) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 7969633025762309292040) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421443301511) (lf 107214598553654) (lf 882806686598234144) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 783720898397323308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 85221546786828) (lf 6510288921) (lf 6510288921)) (node (lf 1007731) (lf 7674728314962298044424) (lf 1007731) (lf 1007731))) (node (node (lf 1286173) (lf 6715389545532692463640) (lf 8560262118987189125158) (lf 1286173)) (node (lf 4362592303) (lf 95665833705518) (lf 4362592303) (lf 4362592303)) (node (lf 6510321745) (lf 936833944711200790) (lf 6510321745) (lf 6510321745)) (node (lf 3244321) (lf 8707601870102859120652) (lf 3244321) (lf 3244321)))) (node (node (node (lf 80396297311661228071944203) (lf 3178857) (lf 9002947934765865107470) (lf 80396297311661228071944203)) (node (lf 15637717129) (lf 7084333436405832597532) (lf 9076897090125446414440) (lf 15637717129)) (node (lf 114912724082885) (lf 100064014860342) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1130531062973005892) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090458612383756) (lf 1080971123556745246) (lf 1062931982679539734) (lf 10035389090458612383756)) (node (lf 12282405043) (lf 8855220868584682405918) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 1080981566635507798) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 8781316786604770230280) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900678) (lf 13086867528) (lf 1098992666072973344) (lf 7896026205551489900678)) (node (lf 12953526455) (lf 864785691287486508) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 1098963530625744908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523751521) (lf 8707908112678497615880) (lf 8523751521) (lf 8523751521))) (node (node (lf 86441664369572614550798358) (lf 783709906368053272) (lf 972891874627551280) (lf 86441664369572614550798358)) (node (lf 35737953509409) (lf 95665968349230) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925349) (lf 114359611818016) (lf 1925349) (lf 1925349)) (node (lf 3506477) (lf 7231952416195958210572) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p30300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f8c1bb53e9809210c29f3c73f23854f96119865504b54f8e1ff913a817f055400181f700f602fc0699056a7c310543198430a7bf0b2412c53dd8586034a9edc83f279609629ecc6510a4210f29ccc3f927314f5e00280150c7a142c21853d59072064c45087a100e54f4e430883aa7a31d1c8e053cf8a1e0c8409f53cd8e76470a9e5c8710fe94f262f8858d09394f1e32e8731278b183c36045338a6614c42ce53c3a2764f0607a91a4a77f0b2c12c45418c1e1c2a29fc53f0b1615029dec4ef08494eee31e850b26a121ee20a887aa7730d0c449483d8eb21d348d783212381055e21e8157066220f29dbc6510a5610f29dac8850f4b01cc1b0c8710f490d7e1af83a506c14ece01c872e912708cc44953b1801200140bb53af800a05e2449c64b00b6096a3dec233020a062419b825b02b305643f9833191261ef2196c331073a0cb22f6c5b50bae17b29d6c12f0b7a145a9d5c6330cdd4ea60bf90a90342458a0bfc19f035642ba0bdc17f002205ea38ac10902711c3e38a86010e1d1a9600b809b25611a8635285ff0d411ff644b87fca74f1c0c3828c9ca74b07bc08492b0a7470a3c16a53a18c82094a9cfc081014d4e7637a870ca7371bd431e870c841b0e841cd85d904194e66197838c84db0fe41fd826ca72f0fdc1ac5395821205e29c9c849114a21524fdc9fb042e08ac57e49fb93f608744e5539187ea1032120c231005e0aac120537d821204fa9b9d37326fa3e640779062a71f0204066538d81020322397c08101551cae39586090e5d4e2e1fa840ea5870764961859c9497292c10f89c30426275a9c4c3f326014e1e13d8410a70b28843b88a228beb0e7c1d3840e8be717d42c085f2a70722cc413c399105e209a40cc89f10314e0638e8719142d4dfe394872706ae14ea4e6c3530a7507ce0eb81f28287050c116822b044e26ea4dbc9cd0452086c11289b6939b4dfc4dd821313994dfe10b821f14b94df607180d71fe54dee04080a8a6f307740eb80a8a6ef136c37e53758102032a9b9c0e501e203ec7c9537184720a4c010536fa5320e2c09c536d8672096a9b5c3f308114da60098618a6cf195421d536580be10f29b1c2ff07714d86024813aa6bf043c29884e48fc71f8c45187a2901b2274406535d8cd209649adc6bf10fd202e450880aa02303bc808535981e63f3a9abc83911421e829aac011002e032a9a9ce73061e372a42ec89f10b94d4620a803f08614d3e4508838a69b08c4120534b80c601e29a4c0e901ee03d47f95347833206340d29096a68b0b7435d4da99b5234640c28d169b5306640c68da8a687195c33746f78ec61bda9a0c62108aa108a37bc6f70b394cfe3f688a110354cf699e80f301b2411a99ecf8d01ce3f1a058c109027502b6056800701614cee261821d01fd4ab61fc92aca673074c1f3814b03fd4cde0e983eb01860802105c1d904154cd62968d078f321f5a525c9c3042e299a50ec7810ee2341a209ca4b149a1dcc5274143828627041128a1c8287087c1148ab0827b04f400481428823104c1cd8410a6670124216479380061e4c3c853318cee11aa997c085090602aa3e1c89f0f854cb6319842aa657188c120532986ae4c62993c30707714c9617f835aa64704240be481d91262072990c415046a012c010531f91461eda6d2cda51b46167298ec641009610ba41ac87110694c6e45187e2a6331bd4396531782121fae0238325027d1e5e3cb87ea8117077404553158112032a983c24700411f4e98387d2a6271e6c3ec53118ce61ae2987c23704d94c360868176a61704240bb52918b724a42984c3db03e14c1e4568872a60b04d40948020a607183c386530185220b8a0f8c5bd03e14be60eb92f8a5ff0f5420752f783ae4bda429c8ad10a51ee644987b8911b227444652fd8dea1c2a97dc5b7093d2186451883290af22b4430479b8f36215a3fdc8a50ff51e663cc8862a5f316fc97bc3d503e54bd641a88710fd14bce1e992cc90cb20cc4518864a52716fc94952f19022227c3e552ef82c6072a976c83311462202975c1d903ba032a453c811113e229a974c29105bd4b9e32c866ea5cb17f439452e3a5c61d343a79162a5c745943a89182a5c345a48c3875923194b7e304860f0d714b762fe85ff0d714b6e94788a8a5b3197439452d787a6102296ac38b08114b4e1c39296a5a302840f952cf847208ec1dc52cd85220af2965c7ed114220c2964c39f05bd1cde39b873523054b1e03380ca8f931e6c3d780fe8f6322943e4479d8f3a1ec2962c24507ae0ada961c10f0415203e452880ea583105c20c859ca57f0bec18d52bd8dea1c3a95dc4d50a59028e051824f057d4ae617f92b785220f5c1dc52b583a216cc0f352b387b204b494352b183e607bc1ec813ea55f0bec1a352ad83b2058410552ab87121c32954c6310cdd21ee31e843090131f8435fc8a10fd91af635e86070d7d034605b9040819f033c00780d08f3f1e7c404478f8f1e21ec2fd52a785aa22bc402c897100920064568800a54b042401052a383b20832950c061019520ae415929f915a1f4a94ec8b10fb721e43ed529b88120e741ad5299870a4a5e1e88408a52b0f5c15c529383ae0294948c3db03e54a3e3ce87cea51b074404881e9251703fc944c7c9114a1eb20f8c1d7025e07c2943c1d703e14a1633e83b30b39) (ReplayFast.packedGroup 6 0x5fe0d2817e83cf07440f341fb83a607ea100c1d3040120be2df92d08ed71d6c3b5423f846208fa121c231048507a60e881e883d707440f541e383a2078a0f2c1d103c9080e0e9820283ff074c0ff41fd83a607f212bc23304ad096611982588edf1d743b747b788b21eda083c82f020d1f7641787dc8fa320bc3e847b3905e1eca426c87910ed20a643c884e8f8b21e43e247a790521e9a3cac8710f2920fe438883e80ff225c03f4849912e21323d7c8970f5d204644f88108f5322943d4478d914a1e32411c8a51091205645688148fbf22743ef40039142000a379c89b0de515fe437857e904321a42bf47b590d615fa3d4c8670afd0e6641183988f1b20841cc41078f6a041a03fc7a900fd000e3c680028f2b1e5400152b98caa017c253843aa523075ca0851c380b2507a2f6c5650bd9470602f93e4a37f11449fc426d846e09b28dec235274146ee3b193768483189c12051b588324d7a8d7c05f26cd469620b9330a33b174c99b5107882a4cca85dc3f325ad415e20a932c910f075c948411183b6044237ec7630df911ae20b846a83db075c0f641ef83ae07ba0fac1d703e9094e11a8252885b10542164433882a10ca33ec7650cf90c2e11d830a89cb1064272420983b20822107c1d9041d081e0ec8206885f1054217442b882a10aa436c415263920f6247842e90670eb41d3835a817b02f402f88332339209626c85388fef056c01042c18d861ae215dc2bb073e0b023f6c57f0732209443647b7806a50d2396c139002e029a05ec7b7110e4fb48d780bd0f6e4f3429a9430817f19cc34d40bd817a441c05f941289d70e941cd9398817f46949e087b709d6113c22280bf237513ae88387b7106646749ff91c309d6186c30f86210fda47048da91bb0a221bd441e871089d71edc05e86490e5a20a43fb93e5029e13aa24cc639093138861fb92b88f9f1f3c1cc882590f2209270fc30d027d02f63db80bd110f1d4c8dd40bd817a1edc9f691af2786470c44393d0914720a43fb48878a1e0c8495e48638b0614e241cc34907711fb69e087b70c3618849fd40bd8f6e1d4c9e087b7237602f422280bfa36a4eec9e840bda85a46ec419919d217602fc88387b7234a02f49e8472d8f6e192444393fc817b4ffc8e181050f6e19249e093bb0dea46d43108035017a0ccc3dd91bf0cba1cb428f84ea8f7708cc3dd40bd8f6e188432480bd04b902fe85d8145237608cc3db8649234a02fc8e0861f0e6a470c1a98535237a46fc3ddc2cb0d9a4d723c8d35b0cd102fe9e091a523761edc32493bb236a188405f84eb887a20fc438888504bb1b6433440bfa34a08cc3db86490a3e02fc9f2825906661c741659437238502fe9e091bb277646d43db86210c92388470f873b09d502f611987b70c924f04440887f114622843c887bb0fda20e4001815504ba10ec05e82c3017e018482b4833a85a09d49e044eb806a1fbc3fb88a3105220cc42084ea89e700d4440887f11462284419883909d7108c212843d087613cc27585cb08c215fc431852ca877001c06653fda7fa19a2a1cc33b0a563132352c5bf0d4950de8de91be90b7229442d54358c424ef2a19c6f70b3a043c272425b8466096aa05c2330c96502aa18c3530e554f6e119941f059e4f6a8dec7b70cba46f2a17c65d27e950b63db8755235d50ae01381a100e550a6291843ca77f08cc9df54278afe218e431889f10d1508e31086470d9a19a29fec6d90f6d4fb63aa87b6a7871cec3db51bda6324f42797c6d30cd1206e281859c8f7b016c3de47b7a34a1edc9e18f2f00c2206a445c8a311151ede8de87b69123227444851bda84e46f29f4c2a90c4a11e4a0253e780aa061c0828158a7c7005c0694159868614ac0ac93e48f6f1edc9f648958d661fdc4148894a27718cc9f447b7a7fa50a4797941927fa50a479787b7037a46bc8de913b27ce06f432c85350ad615b42da87270dea1be428d513b807e01e23dbd3fd233a017c8d7910728523cbc32a87b7238614ac3de94192175206e82b80e322751ede9fe919d00be46bc8d2910728361fb4450881b066e50a47979419217606243db91b52776470418993e28f6f4ff4a148f2f283246f432c93fd233a017c8d7910728361fbc45187b70caa42ec0c487bd006a041428f942b283a508aa15d107020a46bc0c484e7023e0c4ca1291c0a85301bc14153e98a1a4fa240fc8ad103e0e629fed1a5237a09e49fe8f2ea84f0a049e053fba7f64d448da53df84664f7a9e0d13b27823cbaa12c6f50e4d508e8e09421862613d408f541f8c9a12b421d541d8c624bf2a0dc33727c950660e1851d807601e2117c1df045d146628c85830a39501e02f9406a82f0f4c15b54158bb217c2a09d0bb030a44ea218c415086150462de81eea81f17fc35d480b90161fb2a06c39f05b9502e19b825a893310540228498a7f7143428793fb23695026190850f0e21501e9ec93cb26db08cc9b654058ce21a2aa01c60b0c1a0082a00c2c301994ffe1a193b727ca4f2e9e5883e8933126c21744878932121c2ce53fd81ea44ea9fdc62923814fe602a93d890fb16342f845fb914621f42fd53eda7da46ba9b6c65326d94fde0158424a7eb19cc35d5323836e4c8a9f9c6df0cae1aea9f8c6df26214fa620a93e88a83150434d53ef8f621f529f6c75723754fae1ff8376a7c7)) (q (ReplayFast.packedGroup 6 0xb8aa34c5010b3933763b88cdca8cf16e49d054658b1617baa31c14f068d516e2eb945aa8c30f142d4809703d704740f5545f8b6a17baa2ed45903d5516e2b285ee8f3f1e7c42c545990921f32a2bcb5528ab1dc45ab545388d61672a26c7b10f814a5e1f88379252d511e287870ea887097c16e52f78b724bda9fec5b903e54d5e1f893fca677025405b82e904024cec783c7af0fb1119602a805f00ba3c1a1a0c05308a21954039935708790a8e316944a82a306d49ca407f84621e8c3d0931b0d7e4d3c9a691c1087610f4151829f06820cf40a883990f26119403f542980d250a2952c067254950c632a8258a81701a4a0547eb8a1e1faa9f1c06727c60602a14c2d901994f4602a8072a7570104055533f8a3e0ccc9e847b58f361ed293ec641107944be320912ea4cb1b8c9d54e1f8c5a387a929c5db254548d6022842ca42f1b6499651e78c46512a219c641009610ca8e6c02b00e5464e30785ff0e2144be025843081cb039412150258c4240927c3c50d220d00be0178f87242e03d48c950ed8c5a108c9a6846d053a1cba846c6331079119e0248466907b011441e5025884a108c641c5a909aa1ee623e88490f69047e188811e892718b4211411f8c56090a072c7b9023d00be0729235005e1924249402f81ca48d40178493850249f2017c02f0072320c0729235242e510c249800f00ca01848f3908d26661fbc35f931b10fe4a04932827b239a40942229253091e10b4055850d053a43b4019884ea04b485ca21849300ca479c030908d26661afc12ec87f04b9124e01780391906039491a81c700f100be072923504ea479c90b8493225e016c140927d0c9609ec8e69025005e0a9442787e10d7e4f7c846806104b20b0c64181c7250750ec03c52818db6112c3344493a04a039491a921704f60a0413a91cd24fa479c311864b28961f8435f9333288e42321bbc1bd269508be22092b881cb08bc932837701ca42321bbcc832852513490b8061092600e413c80792832464c13f91e7030606f487683ff239a44bc1878337288a4cfc1bb4493a42e08bc93280f3204908be6419429289a485ca2991e7045e4a0494194550d861004a18908d099a017c12c87f1101a0bdc14e8493204a0a9413f91cc89270184a0c8039092602049ba939f019a4a1c1fd92c8a8ab08bc2685283845e4a0ca145281a42e0b2c94092838dc61342117d45323ce50a490b874b250618c411782cb250250fe32b87df8dc619ba117d2172852320c3a592830c6250fca2991e70bce0d94208945500be464c1ff85dd289a09643f887df101a0bdc07780e3053a5064812908d21da00e49ba819b273e07dc117543f8d861b3ca1f866ea8ab485c8c983ff23ce0d940318061225e0d7c104908d066e07e4587545384f250a2a28c5070a654bb621192ed0cd1513e030808128215136a26864924f9513632a827923cd512e01782a52699512601a830f0485511e02f8063190606f490b8079000e008c01e8039239a4094152934d280350043f0544580b60cdc12d54439906188430f925327764a0aa20c4f910ba2082a1fc6572501507e98d88810cd149de01b862d277a0c3c41b87970485320e93b9217283e47346418023007e00ec01c925321da409422184ef054a50d2641d27719064d2c0dd8757246950ce02f93bf8caa4efa175c0370c4650cc212883110c21afc440825905d619a2a0fd41f24ed50ce22c94349907320ca18908c990749dc8979433204a018401c807903061d5c91a827505020e2c0e091e724fa464c876864b020a14fc22785231906086c0ab543d8a46112421e541f84f609fca0f5437807a0aeaa1ac62d269a4bd42125433a42e03bc8c95431a42e038c8c9542d874e0af2a14c75524f9055619b8154a83f507c93e47e788da133a3dcc7b90fcd04b609683d90b7e4a1aa0fc7592469387e01b84250486139c70f40e581ca464a9e9c6bf2822470400b93d2a837195402f82330d7e4d3ca0891c1087a01ec0a88002a827195402f82cb094a4a32a08c65500be500635f940104b1502e16c865f261d4d769ae847290371924440887f10c24d3c9a084b908751426284881a82ab04140c48154a7ff0174a1453298cc24ca29fec38108114fee17f8326a7f30a6430c52e18cba4b829f6c65727e94fa62df93a0a7cb016ca0553db8b6a145295cc05725714f4e199817c88e700c423953d184b64f2c21e53cf829e10f29e6c39b06c54f0e01f93a58c6610ba797d3a51e5e40f29d2c0bd01ca039c89a53a187aa4a1a995c33726554e6604280a8a6ff0c140885377a7a610f29b3c5d9041100b6082802d00fa1e4a233c51110f5022e233808aa6bf0eb41b1535da5da4cb29add32d0c4200d4440886108494cde324843aa667015c16493318c960962996c6210cd14cae8d7931da7964702239c47326814a3694691aea5c718e421752b9a5721954164928ca5c34b7c39352d7a5ba4d0a797cf2f01794b461fc92bd8bb24a8a958c5b903dd4a3642088a304b14a162da851a9e5f039407d9054915b4b04a1948a58cc24dfa0abc05d02ad22860eb93a4913f075c958489d87964a323ddc64b0f75226e30e8f2e912f19349ed415980be056243cc765250921de97192e0907b105441e4871838a4f3a437c6c927d121ae02993de90d3017c9ff486780be506a427c2312655) (ReplayFast.packedGroup 6 0x249c3b88922920f245c0ee81d9120e246475882cd0192368248cc90703ba076406981db03ba245411b8021082a246a48bc9172a2e35e23efc8f108e60e841d982bd0b36076c1d4858903ba128c20a8021046e0b7c4848915120e245c3ef8d78922f0a941548e24922b245416682c91c7d24562cd85910b12165c6c782cb1b4924260ee81d901a523c623983a107660af42cd81db075216240ee81d91cb2357c72d8e1912120aac2518415004208dc16f8e2b120e0b3c0698d9288e70e841d982bd0b36076c2c481dd03b211cc72c8d5f11c63864155890909461054010823711e238ac12087e10caa017c35f82590586034c48c80c31b25242670c82ab03b6077448a84791c9610540108605085d238e6af8e5907420ecc15e859b03b6075c2c481dd046a4c8401084a31c9611e448b809111c51f7e6ac8d4f1aae0b24153890688e711cc1d083b3057a547c0ed81dd0fbe0a9c1548d57046a008415481dd03b60a9c6ab93210b12166c2518d5907660ea497582dd1a9e24241648687125d24266ac83b307520b746a782c912711f7e1d083b3057a547c23987df0b12166c25192eb121124560ed81dd122a245c0104471923a11d42388d68923b35b423c8e7692130ecc0ed83a903ba076416e89071236008448c88f11212245248dc1d91236245c47989098186366423c8d4e8fbf0e841d982bd03ba076c20a80210c0a11cca8f859b0752162421784a1123a1f7c6ac92eb2a1224246a7491d83ba076c9908e1725d607740ed841500424c841d495091b1a242616489068fbf07740ed841500421814217846d0c2618341d4862704821f9444692eb2a121aec36184cb0d1e1e0c48e447387420ecc15e951f0b36076c2c481dd1af238f42398021046a18143068e251a1e3a0421784a112121fbc98d91e70fbe3a9a687c3a107660af411a8e251af20a940eb88d10b36162420d84a301262452484c1dd03b2195402f890888e70e841d982bd2a3e38f46bc86a703ba076420a8e810062195402f84731c4a0a94316934d1a1e1f82239c4731d4e09fca914d0f8d7e24269ef93dc88e738f402f8655082a3a040188d0f0766073c0eb83a9088a1884a908835107e10942118473087610f42d4846f09aa172c3d48855095e02cc16482dd11ae025c484552180be19540ee81d90fea4ccc9eec25927ba3682a8fc59b03b616240ee823700421054251951f1af25484712952784e2548e0758d3eaa43075c1529520aa3f16242cd8415094654741538627122e547c6b480372a4635cca92c6d30c921114a0f884eaa4716242cd841509460a9c48b951f1ad211c4a918d6caa3f075c153951eaa471b8c36b891eaa3b10540eb951d0552548648b951f8126234aa8ec1db03ae35a46ab862504de09c41398d651a2235cc015845b00aa1b4c3248669110222144308361084a01cc2738183033e04ec6a8551b9afa35e430e83a107660af46af81db075207746ac82df0596241c1538d57264235a4a8cc05f088a1eea483c1db03ba24244838020aa2f0a9c6ab5515807a3444a89c1dd03b2037c0658d4e94bb05340fe422d845a2972a88c09703d1543e12f8383051154361318662aa171d9433b859caa1308e411b82dcaa0f16f404480810b3a0e8c0f955058b4e51e2a81c16d02e60082a80c415082e1272a7fc3f90bb605d410554fd8b4e089ca7b54fb87f2058410354f98bb6058c10554f7879602440f44a5d844e087452e54f5844e236a7b6d23b088e3db2a79c25f05c153c633a846a85cb0e0c132828285c30b941d382e0a9d704bc94854c7a98e53aca4a54ef84be0d7aa76c5b90be153ae10d94a8a9d31e14665483384be20cc16f54b38e3252caa73c5b92565539606194e38d5e0b52a70c1532261531ea4194c6a9bf1c0c3828cbaa54f1abc953876ea9bb0fcc16f54db87021042661d4d919861dc466254d98ef61e0c66554d787e64b52a6ac7792999534e1ea9356a53b17541f787212539534614780c305a91e7e16a879f095d52de1e594610e0e1f4445594b6a99f1be427254cd8f02332a14fc29f062d532e1a7806b26154a760a9876f253a080aa63d4c7145e53263b88a2ca98f085ca5454c5a9820b52a61c78d102e0d12a60c7db100d52fe357908aa95352a4597545b8b6a516aa5ec25f05bd52ee17d836b063152e625894b0a96f1a1c2d7876a872f0e5c14f8318a96b118423e54b389aa151c29654b18bae17c2a57c6950d221862a56c37f081152ae1228301064d52a63b88b30a94f196c33754a58b1a1282a51c639086152862dc8887250e010404c81210041527e1f385cf02a61c741018347293b20643eb549b8ace17caa4cc63d085d525e2dc9286a92b32243b88c86a923033c8364c85a9223212a49c4dd022152463bc8c8890bf1f4442f548f8ba6030c10141cb871601d40e5548d848a0ca2a45c3d328d9522626c853a989b1c6c62654878bae159c2f7548588c212baa41c38b0821520626785f2a8ff1c043818c12a8fb35240c68deaa6274c4c257547b87e2103a1ccc5d925590b4e1cc880505a54e0e3ae872105f64e0a3eec65d0e4d149e06185d30eba1abc257885510b21e6c3d487dd115e080c293876ea8f3045c0f348a7914e0c6aa3bc3ad057151d61d382b8a8e704dc94354718d0e2b8aa37c771198d4e0e9c1876ea8db0fcc207546b87e6))) (q (q (ReplayFast.packedGroup 6 0x4f729f3ce591d26114c2228d3f1d0200e49eec48f26f14c861d983a103ae077405480ad00860ae2478ce591d2607649908d3f27ba4c8469f8d7925d623c29eed08d1d02111c48b535d8946133a990c3b30742075c0ee827f011e0ae401c80a6a60700e40544e599cb24c0c6bc84b107660e8415c859b03ae16240ee80ad014e011424e4e59a60635e4258859b03b616240ee804326424d746d080e71cb14d7672c806101f234fa990d321093a4de2981d30301da34fa981c0db1ca2368222ac45526b949962ea82009d3318743344e5180c24baa6face4f1d2a4efc71a4d69889636726a7c4ad17cd34460ca8523068111ce239808f1a22357c07480d71a5201846c94d1181ea03bc0718d1100c2353a239c08f1bea354c06c80eb1b12018468e408f88e6023c0778473011e036448442a3806e18b493282a292134bac6c4408f9aa611cc0ec94c7011e2424981408f811e191c728887907660ea497582dd04f235a26b9c1d703b226da6b4cd69088a35ca73cce79088a3a6273cce7d089e39e243cc639007e21e2981c0e31a9d3a662218e98a4cb4bd42114eb1a3ce188ca0f4df9880a10046fc4e658ce64fca728ce6508e64bac72880e71a9d39467288e649d0f110473e4e3d87660ea471e4e659ada11cc0778dfe9cbb0e241414e5181e611ca6fdd4c71bf538f616f89089c2f00940158d689c17111c6fd4dc9a6061a726e2c451088e39e26abc029004a355a6dfd4c71c0936de37093f49afb1d5c6964d5983b224b2687c4451a6124e6285842a925f183c35146478c8e4bac23980df01d6353a496d4c71a39191e23986471a211eee02f87ba924f012438a492380aa10f248cce4b11ae393a239cd5f1bea4bac23949078c42188c725804b1c31235e31c8879891a10ba3cac1ab00e512860ed81dd280511d630386a288e7035c6c944718c5e1b94337411583b2531c6fa408f87420ecc15e847308e239646af89191c96248c02580491b6200fc01184751caa386412087e9055608c469481d700aa114c4838a73022a023c3ca44758096386472c8d5f04821f8435f80491b6200fc694800b001a076423a88790cb6196402a8e2b1cc247049f3936d0666375c72381bf276111d66af8e591c320aac6d883a107660af42cd8589075e1284727905708ea142c72e832f062a2daa43cc6331c32396412087e10c4e08c49328e590b3616442c4859710f2396c30c86710c9a235a491c03f1a523944228803f1a5201246d88e510342012c70c8023120f241c120491988e2357c72c847312320aac70c803d124524662c4859b0836128c2388d5f1cb211e423983a107660af448c89239a5203a46fa491983ae29d401d8db103c237d2238c4711af2036448c491d94e6024c5c6491b83b2245a48cd2eb1b41245ea638e0891e303546d048d38dc6133a323d2eb01b2344a238c3a107660af423986471232234c23880ef1a39234e238803f11a603bc6fd48d38b12166c01f84a3007600f4154847911a623c40798dba91e311e42c4859b09460e841d78b8d088a36fc32b86e325520cbc14088f091a7075c53a81e1171a234c2228e0491a7075c53a803b007a0e841d7807705022794193811716d511c6011859b074216241d78d11007e00f401d84a31ad2245c6ab891b1ae6234c48e847100ee0a044f28d65064e0dcc5b5491d8cae1b8c95448d39aa2355c6b483a10b120ebc2cb8d7f065e146c469491b8c4a549248cc0eb2a25243e9758d9c920f1fa41b093d091e7195c93248f18b12166c25181d70b2e146c4788b6b14ea2e6c5cc8707023a3722478c47908e239947438db70dc60c4c5b9868116e9235e378878e91a713d418a8b6c8c8f0ecc1d4864725d60b8a3efc34f2761191e32388d703ba076406c87df01a6344a3efc0eb0c8f235c1d083b3057a11cc3ef88d3122e16242c8859b0b2e21e40118d571a22189c9a687e10d7e191c6ac88e380a64efa323c6710d92355c3138023269a4c6c44087e10462002c00683a1075e191c6b9865b04ee3594326878f0de21864318866d1afe0ca41888b728c8f191c229866891af0e841d982bd08e61f7c469891711ae075c0ec89091a9e0b345368ae90426354a46bc5890b3611cc01f84a307420ecc15e87df11a6245c0ee81d911ae09043f2888d10de03640648d9891af00fc0ee81d91c3a11e45ae82cd01923632469c9171c4e189c6be82410fd220d4469803f1a86166c2c885890b2e07740ec80df01a63692469cd7d0046166c0eb858909463a1423c8a75084e03ac6a1803b00ee371408c89e48fbf11cc1d083b3057a166c0ed81d70b120774990804709461f7c7428d7d1b8a11e41548a7503c2382a3efc5890b3607740ed9321094611cc01e83a107660af4a8a82a90fbe11e45ae8b9d0d5e2e5a3efc0eb1a6111ce1d083b3057a166c0ed83a90b12077423987df046a08f499088e30042128c46988d7055254746be8d691ab2546c16f82cb1ae609fc68884471259235e2c4859b09460ecc0eb83a91af23ac4a9382df1c7a0b2c497809711ad234e1d083b3057a1f7c0ee81db046a0084301825303ae0ea40ec88f311a623c47049299042a243a478c3a107660af42c4859b03ba076c3ef9321094608d401088e3047a11cc1d4951d05be24623efc47307420ecc15e81db0752077447887df122e241c16f82370042) (ReplayFast.packedGroup 6 0x76c0ee897d12fe00822cdc44b088a39da016c471087601840ec802d1b36112c2cd402d88e210ec596806500c6013c68683af03ae0774016847301ce126405380a91ba639dc14e846d017a188448a402d875e11142258e771c6a377c31c9351093208cc999850d1ada1fbc0168dba965b0ea403283b300c20b740ec8e4f1b26112c2538bdb016e2cb221dcd0d0875166ea638d8888e3166c08a83af1a763434238859b022a34ec72a83af1d1e353c0308d5101ce35a26a7c1d9011e12646a78dbe9aa301940308e3925723672686c0050072023a640ce771c624ae46cc492983ae0774054846d014e0a744948621122a4bac6404929a5d6354248cc05f1bd9245601b8918920f386472580371a19193e02f88968b370ebc3178915294e24541d7862f268611cc494800503ae07742cd829d014d166e1d78929000a045431789150c9e013c4838d3f09320184117c22f075e075c0ee80a7056a355a117c59b0b2216242cb8e3f1d0a3a541178da49aaf32046a8892b0fc21afc9df8df501ce363a6a8ce7701ce3662640c0bd01ce3632483c115075e075c0ee84731a86349424c93bf1a62241c3f78495263602bc14e82b51a4224ae01b862d269924a608a83af0c5e2454327808f093224a401c8d79120d24a61d789150c5e24a2327c3b307520b7c6948e2b1b2a193c047803912531284337464f80be396c0ec806100c6364c3278dd7095a0b3c3fa8af7107e01d421f814d13f124561d786df0dca04546a8808f0932245440d80391901245671e89151c9e396c7158e4b1b26017c2208896922b38f41d983a905be023c0ed83a103ba241c48a8039081e0a046fc892912560082640cd2907420ea469a8d431a62129422082771a5a102c2008c809aa30ebc002881b08e5241e69a8d431a62349422094129037075c0ee80a70f4b1a5c0544115875e04543d28d87093211ca21dc90708e5073e1d983a92689045621d81cf03b6075c40d8025004e045470b8d571aa244ec13e8d6f1aca36c40a083251b4536c60e78115103600940138d511c2e44ec6b78d5704fa35942888da38ea235fa08ac3af0876206c6d88029022a368c1d7843b1ba7075c0ee82b5014d36c6014802b03ae077446b8e171c3a12546f0481b88760ebc2398d3f1b6211cc08a8dd3103607646f2c06926e9374e1d983a903b20b7c067881a9b6311cc08a83af039e18bc33986df0d361a7424a82b51b460ebc24a86570dbe19cc35d82c31b620b6440dc0f9103536c61d7849508da015407c8e351bce50c496584929b4701bc07c93c09b4300549b44d958c9a195471f4115822a0eba686c3af03ae077405480a708da0a7415a8e190c5a246621192f526991e961d7843b08e334fc239411588760454223844d123110ee002808f008a10ec7258447000a023c020843b1b62010c70c80451c96008c1d781cf00aa1e9472382771be238ac72d8e3d112e364a21dc005011e010c0228023039e0ebc6d18de508e2374c13b80551b2a10ec0cf8d0d00e61e943d0934f1b4110ee002808f008210ea6cac0df1b291e96487819f0f4a1fa2238c65b000a023c02284711b0d37960e78da30cb64fc41d74da39b460ebc0e78df1000a38f406f8d8e9b470ebc0e78de51af2368c6f8c6df0cae4c426f6c6552519368e12a80051c7a037c6cd94131b4535e60028d79011d3796002808f008a35e46c3c447089a39da6bcc6e5092a133a487c62d2891073e0e78453039e11cc1d784991af239f422b8e8f1a7e00144874d85846a010c01041cf839e361472a490f81be243a6c2c0f51c09343606f8d98920f34fc1d7481b81be366a21dcdb101be36120e7c473075e07640e7843b004600ac014881b093637ea40dc1d703ba02bc15a84991c3910ee03783af03ae077440d80f9015234fc0538907053a0ad441b843b2781241e2368dc31bcd206e1d780050082343440d846d120e21846e180f91bcd34360218041000a0a74483931b109e03d46f8490780aa076c0ec87a3107601cc06f81830c9210f428f92eb02f236140c38d869037075c05641cf80aa0ebc0eb81dd1bca0ebc0eb81dd039e02a469f80a708da126c727829d056a392c9a08e19106e10ee3cb884e839f1924686808d039e075c0228043120e392c70c881b015a0a7442787e10fd24d3c41a843b087a108c23085cb0972409240dc0451c96241c32483af08da12542118e4f1062206c9a7932d097e10ea6f3c495093639da6f2c023005600a47258e190936378615a80ae9ba700149754dc38c42108a435c65510d536866c691c31c4d35e672a845b1c95193e32793bf04b20b3c6c94d4f9d0e3a3a69fc49526f1246e2c883b307520b9c2cb853b1bc2361c6e98de71bda14841678d4e922f16440a285970a860ea41d982dd1c9e364c7158e5b1cc2129c167852b17cd23c610f82170f0229a21d7ce591d2623c400289171d02246c7048da100c2019c69f8de508a611447538e9d211a18cc89d93d71af210c46e18eb5075e00942738105030e3894072c62b062a03921d7d13b211a0ecc1d083af04fa0af419591bc9c13245c7408e591d264f747048d78922f076448b93e7088e34fa9f3c8f1000a01846d084451d4e09fc1d983a103ae07747048d790572029a478c8f11af24bac6d08e0981ae382249cc63d127123c64788ea703b24f9c48b53dd808a)) (q (ReplayFast.packedGroup 6 0x4ef638e84d517b7173c5ed41b3a89a06ca9dbc5ad0232079a9bbc06100ca0b7235cc60b0c221ae29b4c09303c94cd61e788a2a56b4cd43eb4ca7879e4ad2347c68f194e4d161c28410a68713545ed53418e3231ba99ec2ff06b14cee3eb80710ac24cd63e181b0915722ac3b54bfb8ee22fea998cf4f0ece3d2a3d2c7a5056d4ca610580672545450e8a19041059e4562076ced91f2603b483140db9db23b1406d8f44a633018c0bb5311875a0ada97ac03900f14b2e05b8ed6a587196439452bb80c24e3a946cee50ece3b82653d28d0ee2329a95bc06302f94a363478ca5070a4a32682c039056d242668287791a1109461288908a51b1a3c2088ca4a5030fd494c4d938d2a364a8dec09f056d40962a492ba9d6b1df46844ea782960d1a6fac5bd1be93a762ea93389d0b12ec080468f8efa3a12346c0b90ba62cb22fbc68f0bee1a3274cc26305bd3a5638b86a70edd3a4e3d587ad10a61ec4257857503d115ee25f8df901721f2219ec33d0af60802747d3ef11453a1e25f80fe9d0b1e146844e818d2e0ae273ec1bf041539de2c094a49cc30e941934e5b8d2e4dea704c765052a0ee219ec1d3253e200419e881e8fff175470447f782be1fda3e4c7c90fb11e7607f879d0ffd38f61f582008603076c18092b6818f031c71e4de1816e0fac6f04e598ffa1f32127c24f26f5395695180811055049e09381330041393e4248dec9be316bc3438df09c97006c0654e478bfa503a71fc08d120d38961d6839f0766389271ec0c5004138e610592c302f938d68ce83eb29890cf6168833d03f538c62df81f49c57098406382e09c4f4a1c9d581f29c4b4b3c9fc83b89c47010c9cf4e1f83e64a1c020872e9c3b09141434e19a67a3f048a880db2081385e0768fc09c1302dc1004d9d9b3a0cba702c88d0fc920ae10592a300ce0332203c82b080d37ee00b817c9bf302e42e982009beb04dc0fa4d258b7a34926f8c0951bdb12e4a5a4d9b8d0e366a6f3c785181937862e78200814b0f6c05282bc9bbf02dc6ebc14b03f524561228915064d374e14a867c9b7f1e146534d5187b235426ddc1530b9e07fa24ec593093936de2d994f69b6336343734da385224a526cec3ad057d366e04a82ac905320a43ff4d9987b24a1a6cac2450515364e1eb82511b1f0a4415c4d8d8d6a1adc30c4d8787d64cea40dc445103536163258e989afb075ca83479580a61e521cbc3c5072d35e632492808d4b001c35241cf8c56073a172c07505c935be111950494bb173c52e4d6d878e51e2012c02527a135a61eb948c9acb00dca1a475f806a4ef20eac05727bd041e0ea81068de71d7c3794d31879634c2483c3cf120d124e01b84929ab3017ca184d57836e532a0a8c06302a135462de94729a9f14d49944d4780ba4eda6a1c3f5257920be0eb882e9a7f0f540f844978c76125a69dc04b237934d61fa94f89a6316c4a884d2d8bb215a42f74d2990da126415b4d25a50e07cc04093049a43099403082869a3316ac08c83cf03cd345e12f93969a2716dc26585ea877f0efc1788406914716c44514d0f87b65282686cc810c321d8c18192b69903098c35b92e897b74cd40ff4b2d84023c1c080497f8b9e05340ff497d85e62272496d2c9081524a61fb94428aff11842d4857e923705841fc8358922f4a8ca634915875a0e7412282b892130f5ca3b8328920f16cc0f448c9874e0e6c34b82bc9147024c0f448978d4e1baa24bc043056a094a242c485092e167240dc02b0c42192440d80730f461e84430934f084a151c491481b8c9200ac310855b0aa64ddc21246b18ce21ac23c8c26d04151d863af87610f1d1a6602993308d27218498d8e1e8b3700dc31684248b23018c08481b502f915060ed81dd1b09128631b8540839f0c5412141158f220962016c115039e00b469a8d290942039c689402d822a073c2c88d3b005a34dc2278d588b2312841d983a90b220b7408a81cf005a34dc13b8d7c8b231644250802d022a073c1d7859b0d261b9432d827327ea09dc6968473211a34c469082371a2634dc69481db03ba350c16684ad088624c493b80210082345a349c115039e1284689802d1a6e34a469d86931a860b3422784ad17b51a4e2cd83af0cbe36da2cdc115039e1284689802d1a6e34a41d78d250592015ca1887f5107e166c69d844f112e4f646a18d4b0dc250ba2cdc115039e0ebc0168d370942344c692805708e61b948468d310886225c9f68d428b2311cc1d780051a7d128623983af25d6001469f8115039e4bac0168d3700ce34640348d250caa16442cb853b009e34a469a8449282650f44348d431082352c451865d23820ccc98c87491a8d11c61c58282845f0e2c46441cf88e6343401683af03ae077469f80a71ba6126414e81cf0942013c032806100c63cbc2388e790cae19641178917123511c60ee81d7014e0a749bc846d075e374c483859b1901073e1d78d0d093234fc23881cf26f20ebc0ee81d7014e0a742368dd3005a39e448389291c4639f42cdc62d1229073e6869379075e07740eb80a70d260a746e9881b1a7e00b4027806500c239e40e7822f120d11c61d78d0d10364de40ee81d7014e1a64337443b80f2071c142402d822a0ebc0ec8471005a11cc24c8d0f125900b623883af03b2343421d802d011e12642cd94c71bfe25f4253890892fb) (ReplayFast.packedGroup 6 0x149e1f78526977b0fa45de51e387ce0fbc5e442518c620942842c2cf20b642141659064859f478c16791ceab730f2c0f4435d87360d726fac3cb1be9171e2e385c90b862d3a71ec0b71c7956de06d80df01b2039c765558f81f203cc75f40d581aa563c76b80eb1f19565e022842ea2a34544acb8ed701f2411a14dc29b0cf956d622391f695d72bac21655b3ab4a3d842228f76ab633d242228f42ab5f0ba45c54b6985da0bc45b455ad874a0e6c19455ab821604eaad1c2352b45093e1eb82b9049e0af2ad4c087077137d61e78b888e130f646fa430386061c22093c127250d569e15c80430151569622984472485568e11c82b8ab43114c2228f60ab3f0bb45ae4a71ab3e29c41768a6cab3f0bc41748a7eab1321b421591070c7a0cb20f6c1ed085955ee55b809319212bae0258aea95431c6c55041ed87b204cc02281ec9c2f385c9a4d57b269203c407d8ec49c2f562470b492f8c0224ba52bc09314ad0136125804cab3b10bc0058618ab37181430986a288eb17f423a5599807e10baacbd15101be039c78c5469a2f645fc3a791608e131c248dd45078a0e51a2acac6390855564e1d2839b065d564601d832eab1f037c06c8ec0ab1b4c8404755178fa607fa8a8d0412a2e4542ac5c0950122297a6cec1b504152bae1eb804500923672574cae915d55626ac48fc701d63c62ac4c0f301f23b02789c3ad073e0cba70bd1511c2e3c4a905c06700d24cf28a5c2cd0592452a575caeb05d22bd28f1c2cd0592478a167c2cf2415561e30485fd0e15561622694129cbb091472e4ae985e20bb457455839fea0aac8d34dfba3da4754165922c8f7f003c6fd42038b9e054c10147118c2a180c3884347835e1efc3e088150f620d1c1c893b6ab031c14947557f8aa60534a1e897eaafb086c584434987720d2416e5571829a4ad2a56c3d5295955961b781b0aab718fc3865555aab65554619555b8e0655c23f1c0730fc64d32185d55b061618628ded56517f50d5612391bc8257027c09581ec821b0d54086557ba6923b2c0778f44aaf31c1c08e8f0081ab3f0478980d5208155de01c937a9b7f001c6df55758376082aab6c007000a032aab2c01700220322185cda100360322086c10d0df60c2aa4ec3e7293954be2e880bb2ac907ae1e385ad03d529960e881d314c916fe2df812b2ad951e60ae952e95632ac4112821b14c92ac65588213164906b60d6947903f5306e9498c1aaae702dc59647ff87da1ffa569c11715a555c63808c28aadf0fa42ea814b285f50bc0ff556d814207baa92d5390dea5492453c8a72ac50d16a8492f4858b0b141a24ea79d3a1f5c40c871b1d4d55ae1f383ef18f155a614783c50f19559e1ea938a814b1a5c0524ea785f60da475355658d5e550aab1c3c90ed5558630493c4aabf001c00b813ea5bb4b7405f4e8f9d1e37e248dc25f0706246aaaec249057519ce15b86730c761a6a947c3c7251e079aaadc01900260322aacc01700220332aabc369068d55563828cf2a5e34bc46b64e9585f61f3a606d5551d2a3032aaac37106d6311aaa9c30706b55546373827305c1553e12f954d87ee4ba2aa5c4e30df94d0638d9340aa93005c00480a8aa8f005c0544ad382362b4aaa2c235046e0a12aa1c461097212ba947c11d251d55061e9947aaa7f0fd496a53d187ea28761e9840e921328744844e998a8a4f424bec6f50e524b6474c43958af625f407f83950aea1eac3d688530ff612bc36382acaa7b02e452e553b87e652b2a9cc6f50e5154de2d88decaa6b1ab42574e9586da30120bac3f902e922c61f785d507e6097c1bf95350fb622c4205839d073e0d6c74a82deaa6b0dfc1f785d524ca07fc05981452a6354c4494553385be0e0ca98c3ad1a2d50d6a1a87ca8e5b0104396552f860a345aa96c37f08214a6e12f83f5253554ae3b88c349b9318dc6e4552984ce0b72a93c63505750b461f582d083cf0f1c2d6811d03cd36ee1f38dbaaa4b17f4386549d82a6173c1a3949d03fd548e318870ca51f4bc418d48a991524a3c6b648ab8b660f3c4558906aa43010c0208326aa3f54749a08c78aa3b1c6c38e8cfcaa374fbc698551781c23c4aa8ac7531f91544e08c8eeaaa23001409d4de585c6379416f5509801e001405555078036003405355058baa0fbc0ff526587de4992a71c3d128d9532e1bc840c9973532c2b0855b1971532e5208557145153161e8936aa96b0fcc96954a5852e026c04554a184fe0cb2a46c6370d4551e63e187d6a8ef01ac1705473a3de46841558feea8c701849ba417184c60b820b5c17102d600829a1c3e71bf136fe00280cc81db36fc9a140db81b603b406a80e11fe536fe3b88dbea89b1bd4972870aa8931c74a31544389c21672168d29f100207ec168814504aa0d62a1ec7d7286b1f0c0d746f7865650d437b870aa86b0c9c31f832aa8630fb405d86af0ba212e4230879ea6873ad465245498b9e15249a152a78ba24a9aa17c7d70f8606b2a07c8b10edd083e1078a4ca80700ec09d53f9815a3f3272cce5905592fee033817697f32fec5fc53f595621df457053f3a71a00149cf53f187da02eca7153ed8b5a04642ad84fc841f1dc452741758bb605d410753e787ca0fb463c53df8e3a13542a381530a594f76330872891571f4445553d787d60fb45a953d1828a06ba9e0c85b09f1)))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc1bb9001066205547db41579fee3f2c202806128323eac7f5865502ae0a9c7ee803d04f601e41bb9001082215a47db87bd086a324c20e8c8a82af3fdc7e5840500c250647d58feb00be195408a803d04f60ddc80084111f6e1ef421a8b82822b3fac0308fdd0876001ca00892a80470b5426580ad00460454222844f1d923b3449c87471da5045616a84cb015a008c08a94c71d81045601182d51431008e26580ad05aa055c37186e10d8609b42548e5100c20bf401184ab1fda402c02f8621022a0b0c06785d90bf617a437b44ab8c3a02b401184ab0bf61d4c7f445fb815a192c334887f0e3e4d3c35f864b00c250446ac800700f206ec1c585fb1f924ffc7d8471f8d7e02b42088d592a2a17ee20285fa8957187405680231ca212c42f385e909561bde03094190c92017c334811510fe0b0c9a79411019e4d9400380170112147c03c843b06ee09ec2b4820b074a0e6c1d586f70b3a094c30084e4895702b438f8fd304f61d547f2402380c20bf42558023088a3f9a011c02309e51e461bb803d0509008e30e8061088a1e443f7931b0eaa3ffc0e3827b00f23f6401187a9854e4d323c8c64b00c2356416180cd000e01e41bb81c71f6a51147ff44f3888a113c80342fd90da00fc217842d05fa01e431e85b5050a0704a32851689571114227900b05fa405a254c26d099602b416a81570dc212a427984aa8ec31d1c81144f3888a113c27980e31f8913ce01f842f0c7a13cc01f842d0b6a10bc31e85e705fa13fc00791a50e8e35fc6c0859c895711142278f971f3624e43a38fa28953132c05684b10d8612ac311871f0c9612a43348f9f11020a9c98d86f28e3f188c7f682a70c92507c37944ab89961b0c2558fed1f3e3f7c254886d0c42402a254c057095112ae30e86c309563e4402f81151f1a1014a638d430bf70ba45bf44ab8c3a1b0c02c84a901c63efa254c2c9022909b626580ad05aa055c37086c305b609c42fd826d1f1e038c7de426d8c9202b425882310c4619a4440887f10c24c6c9a787610de60a9c6bb8f9f00b24cdc21e84a9095609b401b84251906124a136c26d0ea6405a379cb8d14e62e3c11f934d125611842d883c70066517423d45fb8ea611141369007007e10bc31e84f38e8e4062231c2a71fb509b6231803f04d9118e03280790ad210b4136cfc501c63e5a0abc6e30dc2132c3618ec51ff218740ab8fe300ca09b4222844f1fe23fd417ec03f00f215a4216426d8d86132c37186e11ff218740ab8fe305b6197c03287531fea179c7e094c704da245a16dc06528160b6406783992505055e12a864b08c60bf43a98ff50bce50647e08fa9298e07dc2798fb31d8657540c2810505b60fe40ab851f0a564f1c7fe44f39fea50647d4805f0c9635846ae814506ee00fc7f8932d0e7613ca17ec06300c23b0c17e44639abe358c222844f1fe23fd4436803f0bce17a421d842d001e13fc8d2859c85ab132c05686e30dc21b0c3c888551fee3f8c7fc84530d4e0b5217ec7531fe90b5632580531b0a21fc35f825b269e220430e8115046612c48d793651222172c1f2888b0c3a02ec3d4828f05aa1e7c402857d08c2118c34485fb0ece0bf438f86f28f5329cc3d48225043e2dfc1c589e290ab1e4426580ad0dc61b8425886a70d86015442a8bcb0c92037c07a8fcd1f7e18746c2811510fe0ba49a78b8f0f524d925e5c4cb0dc602b4aed485588a6576a3c8c4cb0dc21b8c05686c32bba192422988551ff21874334887f110a4d3c1b0891117961e447fa4bcb9246147c02a93d927fe50ac7fe8fb31f520d4403593228f23197c2f38fc1298e03743c88f9292231d547f7485589961b8437180ad0d865774229864900aa12c435380df01ea21547e6861d0cd221fc9a7933712461ea417882e91f1a0b642088bca90ab03d47e680f501be114c32480550d4e1874334887f269e4cdc49187a904de577a3d4c5cb0cd221fc4888b8d14e61d8423085b12a86074442a87b110461ea49b4847b09aa4d6aaefc2f1054e0ba47c7940b05b20dfc5e555dd9fee576e07a8fca9d87179c10494c71f81286626580ad1d82132c0568ec50dc61b0c2ec80e31d7e2864aed828b050e1e46a058069069e1e4250cc0ad1d9e3b140718ebf0c9210144368ec9088a4cb443f86bf269e5774761940b05b209bc1cc84111432087c53855dd8bb209546ac91c126ca0a2416182e90666147c5bf83f52ba60e2c3df882aabb7195c32f8286a81f1b0c23687710d11017602e852b087d045632581148fb717541f6919d0d5e1f6ca0755d9823250d49db55d78d2e1baaaeac20b298d574e2ec83f504155746015862508494fae0c793ea8fc70a9c3f153b5805619249da932cab9f0ccc8e055cd80be0b2c9df880b90160bdaae5c06100f14d9632a9364ab9300dc08f478f8c9a1e3aae3cf5503223c22668c7671e692e8e5d1868719a157162eb9488ab8716ec289551180225442ae0c5b903e956fe65393ef03fd56d60619312a7bf114cada529b86fe4a6a9b9c5cf27bd4da62d893689c334dcc70c481b80aa206a352c1d70d4937d61e08df484070f9c1015479870651e2adec3d5272134b62da8d2c839f00cc0e74d6f878e35baaa5c3092a950ece1d9802d0cfe0e8415e55bb805202f203fc05f00fd0bae32582eaa7a7019c9e950ed806e43b29c1c3e92705) (ReplayFast.packedGroup 6 0x398c6f78eb7066e0b2c5e387711791017623283b507560b7c1d883590952017417e833b2872375219dc33910d2314c62784ab0d5637a202ec3b507560b7c02e8dd51c820cec29584ab18ea1aac638405da6da0ce43fa883f00ba37a425582cb1bb112ae5e187191791017619c852b00ba31d463887bd0e8a1aa46e3913b1d4112a61da83ab05be0ec41ac8e491c5e376c73883430a5612a217ec73f1a5e111c73342d5846a0ec41d5835900020a2431a805b0eca1d8c33186190b1e16542a183b107560d6416a82fd095618766a684471d1512ae16d83390686376a17ecd27088e38ca16dc95f0e32255a16ac58f0b2a150c1d883ab06b225544c189870e4239d472283371bdd055e0ab8d39088e39ea0abc44308a234ca02dc76325850006138827b0002016c16a82db02ae0ec41d583590b1e165429d872a82af00f41d183b10956190489793bb0a1a0cac12984ab0a1a4eec32483b107560d641da83a308961cac28f861d05fa39a433f81568c3b1d3c7218dcb0f7a37aa2fdce2f1ce224449df44ab8c920ec41d58359088a37747198e670ec61d3c394872b1d1217f428f870b0f7a143c6dc44a985962f0a116c22d15610b6e13d805b0eaa1cec73a42d584e209ec000805b007a0b541bb844f095239aa16ac2d50812198c16d844f1ca51026222844f1cf50b6e2fe865d076a0eac16f83a3088a113c2258e371cd63a347508e7b059621e441e82db0812380c15e8d7107fe0aa45ad42d5807a0dda0abc83d0579016e000827b04e209fc7368e3b1cae017c32a805b05aa0ccc19c8eaf02ae17f432e8eab277e1fd441f872b1cae147c29a843f1d3612942218e911cfe20f442a41578ec6198c0ab873085ab395c73683a307560b542048e0707fe1096624877118950b5671d803d076a0eac1d8835b05aa1c9432e82df1d56395c1658e6d07460eac2048e0707fe2f4c2a783771d350b563b186630e4e055e73f853508863a6a02dc27f04e238ec13d8e6d07560ec41ac8de310ce0cdc3f9881d1cae39b43b183a30756102470383ff27d6312418687032ab63ab2000c00104fe109435f827b1cda09c471d8e5700b6378c9a7805f0caa35648e09365277e0754161833305aa147c9e38eaa80b71d9402d9445066e4efc32282570c3a3aaa000c425269e1afc13d827107560ec4327800106b2055c2558ddb0bf637bc19c91c08bf7017c6ac9365277e0b0c28f93c71bd112ae325876500b651149dc8259277e39c473a82c30de510f610580ce82af0004138858f075657546f940018c9209c413d84250c9e1afc00081572666096412d82c305aa4d3c35f825b06661cac28f843c85ab0ccc212934f04f60b5473a8d9726ca4f6428f8e6b037a4f4a16ac4250d7e4d3c13d83a30b1e0eac2c3936d1b4e102470a83ff26ca147c2c893e31b9a4a1c5548e5503c2360a160d3650a3e4f4a0abc00104e209ec212864f269e10f428f81570fba0b020abc3b50b1e0eac16f81571b2237cc48c80ce858309c413d85fa8003017c138827b122212ac000827f084a193c16a8883101a22044308765076a0eac02c8d9113c60b0c16f865d0cc638cc6e1846d122e0ffc16082f701de0a749d98d5a93c7245c02c8d91019e163c1d5891981de39546ad44ab84e209ec488805f0955245e02f8df29223017c71746f78e861d04735464f8d7e38b472493e51bb21d0c73187591ca614d4ae7872a884b09ec13f88310c9e395c724874f1cbe18fc3a18e630eb2394c9dd8e4d25fa188427384250a1e00d46d9464f90fe09ec138827f07560ec416a8e6d1c76017c3278717280e21a419c936d06b63a6c6f187f5037a20fc9b2851f0b22370473683a30756102470383ff0336283a327c27f04e209ec43f82d51c76195402f8eaf0dee09643fa883f26ca147c32787dd8cba1f72327ce3b076a0eac16f8eab0c9e367c03080cd010221566ba80ef1c0d1f763b187268e3f17f439346f784fe3abc1388e3b0eca0b0c1658eab0de7197436046638eca1d8c11a84150c82186230ec2c30d810cc63a18e8a85ab00f43b2823505aa0cc4324861d0586198c3798e3309564cb432e82c08de71d8c6ac87f5107e4d9428f92170e861f7474546638c92485c733461d8c921d54733932d0d861af2198c7650ec608d420a86410c32197419845fb9c5e12ae3a18e4486630cc43ac87411ce90cc61988e6b1cea4eec39a8e7286631d3c19884a98e863a92198d3bb0e863af216ac3b507560b7c16a87551ce10b5632486cd284619a430d861d0c3e0b543aa8e6685ab1b343b2876307560ec420a86190cc60b5402f941305964efc3fa883f26ca147c395835905fa1d6416d93bb037a10bc5ee8e97099615b217ece6f10f239a216dce9f10f23a3216ace2f1c861d649dd8e3684db0b2c48c4157a69e1afc99991c31c81055673f84471a79045632a81d5101224aa011c4cb0dc602b40118ff7022a3e740718fca822b1b8c01184cb015a0b547678ff70dc24074258806105b60bf48048625022a40540aa82a71fba09ec3ab900082ab110c0568feb00c205547ee80370de635943f0828509ce13bca0d94111f563edc00381c1016105567fb827b200210042088b7e822b3fac02f86550996018417e90091fee40747e5840502ae531c0fb815516fe4e1c08a415580c250647d582a705d23f7412c803d04f6)) (q (ReplayFast.packedGroup 6 0x134c35991df111e09c444588692809134e3268738892313cc006801502ae01e430186150036133406580cd07f617646969575122e11143858650859b055c00a800d0036124424a8079114a134c05586c30dc20a7415a84f3059924464b1841d12d116462c0928689e7055c00d9303002a164426642cd82ae1054166844512210b36921920724da4714841892b059a04543f291df101a09d417b84012451124627984910dca245a248c4171232124420c867f005a255c2ce895509a1255e308860307460ed400082b70d39255600a801b0bb2032c4aa8ff522a6035c8324955803600542ec80cb12aa3f240718f9a92ab006c00a85d9019603640779048923322942798917a40e4054077918289e7105422284f323ea03bc8b749118c06185420a87550e8e487c9559248881310542048e9a914b1b94269d48109a5226e1f992c8912b10444b84883a3fe11048fa4869a38a0a9c9354855854a405a41cc8392472111492b48398896110492147a9803e003420a84190f5204fa40ec4512b491fce221844f1ec5055e0ab87e38ea21f764d3877113551ef621a89648f53144c2de81388ea31e0c3bd89b48d3f266c21a898e82af055c2218451082a113c7b186030c1619bc20a815708a2110c34f8f430996105478b8015001a038c0778edb1d9216449bd4157882a055c3a887bd0f521054006801b088e1f742db85b9015203a480347dd882e10642ce85d9088e005420a801b0196037483a47bd882a45bc2238f1a8f531054ad08f770f52182c301866f002a003400d84cb1e8e13b40778ecd0b2202a23d4c4150f523d842208f6a8f53113420a844724711d4620a8dc51a6d1d0e2db95008e73017c1658895277d1a7e22884150d3d1cc670294048d3f110c2248f5e8cc702e4932466187f6082a32fcd552581194620a921f0e964922327c6270fc50d2e1a588388c8b17f4303869e8bf701442fd463f8d7e4d3c9e7825a8c3b188c33445fb8052064c03945f787aa51b22c8c5b926ea13c62ec85ee89db13b42788f1b01be4122278c0f501c63b7a276d0651e8e03748a94497a7be56c20aac62502a9119623290ab09da42d2232c4f109de45d2210c5152932145a19dc6270f510cc62c785870be10c964ba877112f10c7e32f86c084db264c3b8899480b30164253933682ab00c4232405b8666147c2c8404b80aa009c0cf8072804b347c2238dfc80030094000805b04e634f413787551a5d009602d826f04e600041d183b1004a09b4228844d02aa44bc74d8e910a161434195804a84db016c13980250eca1d8c13686450ca219347578eab0e52097c360426d80b609cc13780251cda0154136863f0c823ab473f87390ea200ac7578e9b063e147c29a892327aa378a136c05b04e609bc0128e6d00aa1d8c2c7859504da39fc01583251d5a1ce4757831f0a3e248c42087a700e6229429a81931bc50c96015805b04e609bc73687650ec6556c3858245064a139c6e0819f00e61e8c43095d108423aa423686a284db016c139826f1cda1d8c331866106763aba012c05b004a198c330826d0e9e1d643a18ea50c9e3af2136c05b004a198c330826f0bf639d2012c4530c92016c1378747004a39247338e7304da092c1229217005622044308dc308da03ac06f8d670e5e365a012c74700b6009440d83311d46125c0c98deb0e863af429a831e892f397c22980550db24ed2198c05500b61d8c31f826d064a0cc416a87a310c21c2c273843e8663206c0cf81931b7a36ac6a787431b9909b63b1955a804b1d1c7448025030606ac0cf81931cf636e46ee850f262d00963a38e891c9a114c3248055004a09b44914025908220fc3d3888500e6009444d80271ad63a0c6dc8325092d09b628f805b08a609b46ee83310ec619841ab873084db147c3b18d4704da3a2a18fc76304db1984393405b80020c7c136805b09531d1c6a4405b8bee016a21fc62108b64fda025cd3b00960ed41d1843e863f016c3b1831f00b609b4254861d01ea383230ec74704d917de3b1831e89531d8c3a38e5f063f0c7caad426d80b609f40008d3d04da395a21fd27d11ae0af2136c0f51c0d016e02d80010511016e21f826d00020eac1d8805b0cd619641ad84a907460eac20585f718a61de462745f786da3212254c4a9225e11442fb850b0e7e1d2c75e45f78e7e3a92254c73f0c39016e11a8635087e09b402d80010eca1d8c33186190952111c2fb4745a63a4d92254c7631c66195439f8e8b0e4e1ca428f85350666055c8e093cb124510fe254826d00b6000469e843f0cc61d1221fcd270caa017c69583b507560ec433586590cae0d6c6a682df1a8a4db419c82cb0fea2f142558bc9107e147c354843e8e8b349c3b1873f1a9a1d140ab85350e4d1d1632a805f0ec61c9c99f87288def04240dc817c8c9f19043b182fc8bf71cd437b8e730a16561a136c26d1cce198c0008d2f095239b432c86571c9239d489785fb0fea20fc8df8e6b0a161ccc739426d80020a240008d2f088e38bc1da83ab046a18d4724864f0cd6195c16f8e71059609b45f086a917b9193e3b287630c3217de4c28771130d12a600086650511119623c842286771ce43a28ead1d360bf6285870a85ab116c8e6405d8ece17da02dc3b107560d6400083b50b1e1654144805b05aa1914335865705be150c02e8e751c8a) (ReplayFast.packedGroup 6 0x127e05786bb0d521abc49a40d383ae127c96085d902ae179c2eb85f707aa02bc30580150c2a1bb4208840f05020fc4393930f05b6005400d80d3015e1ae490c908f01ce499a35cc0150036034c35c906f21023b9cac2905c8d7312b444888fc893f4bdc006801b0756163c50e85f1099602aa057c6110c1602bc48f83258e620c92057c7510fba02bc35c84cb0e861a5c20a84170b6e541c24f40af8e2602bc3a887dd02ae17a42f3871112234b04477c3ab118b0e8c20740af8e26184430588c50e261844301800d003602bc35186b908221bbc1408e1691d7032c70c48dd91de1dc447548c5a9161b02389c7510fba003400d871312c6237405480931222231432f84c112c124464bc81570c16185420a85670ad225ac39389110e3240324a6d4272049250e00a808f25820e8c1da8001056d1c4e3a887dd001a006c054877d0e26253432f8785128525363be898d097226524a1c98b012623aa32fc1571f8e17a42f38d530cbd24464888960923f17dc3604919816e0ba481848c5843e231216dc2db0e361c744d148cf882a233a48bc001076a0e8c15c49138f92080247fc19f213923962298f5e91bf4edc08c81b2919f382c68e489d8b4e089c44e48c78176550a3e9c7d30bc922de1a98410914b045c0d7489587d655ca205ce610815224605b893089f3079c42f84f8911f0a3c0618e349117119485748838a5645da437c4471e3921a617d836b0e3a527241cc36b246d2036295912a8fe3237c4bd809712251ef645b88e5029a233a3d4c32f038a0ca239fd54310a61f1a39cc0b901f91cc63be878513691c4e11288ee8e2300540069379011d149e23084b90a4d1b1636280e901ea3fe2362cf4b01de3b4217bc6c505ee26ba362c77905ee26d235dd263094e422a359c6110c061d0c358d2930d390b362eb853882af0b340ab896102ae26140ab8777130d0b3616684108ca323fc05b89348813241405b893c85ef1e043b889b0859f175c29d42cd8716180c30a8385059a16e41ea92870e1a1ea2166c15711be231c00f800d070a250c09c811708121c444c0855b0e0a439a0abc015001a055c03c82cf059a194420842cd859a0b3c1c5875705ed15761fa9252859f0b3c166855d059e0b3435885b50aae25a2358c2cf0bde175c3de896a8d3f0054725455d8aba25ba328c28102ad18ae3158403080a47aa315d15f0802453a167c2cd02ae0b3c1408443082a113c8fb840522e113ce2ec84d38b7217ba204c41508324f6a167c2cd059e105422191eb080a457a17bc4150886113c91042cf8802100c20a8443229d0b360ab8415059a20e41408883059e10041928157082a0b3441c82d785021042167d21f08824892166c157082a0b3416b827f04f20a0426982cf243e475491591b10922017c3f086bf277e102491642cf89a6055c16b828104fe0b34006841500360b3c02f865505ee471c8db86d70c4a100444a86e323920b2c9df86712b9a1fbc3f8829d0552222c4488fdb0d62503c05544098dc61ae217bc4d308020b3c02f840905ae0b3430586030c2a105439f866f0dc60bdc92292730c5a00dc9df87ef2636090c186952285ef0b5c301860b0cde1b8c36182cf09a6055c13f82cd0c2a105415395cd24f21acc3f086bf0ca10b3e269815705ae09e413f82cd0c16180c00a8415003647648cf91e1054e124436b84010fca203417b82c30cde1b8c16780cd20b510260ab82d7050209e420491d50e964792204c4d302ae0b5c1408279059a017c32a84f30fde4efc34f84090dc649e49b6922c89e70a0413f8415263613cc8d8874b239513ce27986bb0c560a9c248823f0622487a35dd2452b9248aa359d24723921244939469f8c161854328d1c10c9b0ccc39444f3a492124493a44d382ae0b5c140827923da473c02f84d30fc21afc8e0936d0666483c279874b241913ce305953889a710540ab82d723ea09fc8d38037059a4824312828123da180c00a800d0c2a24ac4878241023e090c14e90c51fea483418680792a0e04bc3894491854e24aa204c6110c164efc12c82c308124db435d8dfa8813184430586bb24f10d9e153811485af102416b908306ce481a204c415088a0b5c83a841523ea038c8b7436781c6460a16bc2d706ce102435c926c88130d9c166926b0d8e005400d80cb001a00540ab807905ae10244b88d350d3d102616b83670812105473c84170832124426784d10b6e17642ce449191fe086c8c14367802a006c066844505ae10541b386b9248d0d9e16182cd082a1114922864905ae003400a815700f2006c362867106ce476402f82590fe2224435984350196266c21bc3fb29f10d9e20a924504ea09c412f921f23ea46dc4ac82a7123e363c1e983d712e20d9c4a642d7801a00540ab8079059a105400d80cb019a0fec21b84450dce0b5c3aa87470e76487c924924b070625f221bc01b002a033421b864d0caa49b416c91de886f0b34935801b002a055c24880cd240e105492182c301961b0c0068079086e0b648ef805f04b21fbc3f8931b101a134c8e288691255134e301800d04f648a420082f7053a0aa41299015025a541a21bc415248649ac312920705860fec236800d002a055c03c860324da134c21b84f304e2477c974825904a61fbc096888b273e21bc80a44f3a4d618948e288690e6224aa269d26b0ce2))) (q (q (ReplayFast.packedGroup 6 0x551430b82351f9a459c89e88fd2a46242c1889190845f0f541e8800b003a08d41c5936f1f9a42cc47e88d0844f184c302800b00261a7437285e281af184c302800b0026455c34e80d70dca178c11b8235050d035e1ea800b0032029c70b83d10c0a185c208828122aa1c343a3915a802b00b496783d50016006405383d10026236411380150ec21b1200ad2cf07aa002c00c80a70c261814009869d2b3608bc06b801526921d8616b85e391aa551200ac46d0d8608dc11c8013046a006437286e1091a0b7c066906120aa416400a9066845f11b43618237046a3f547f1822f0dca12347fb8ff1002b188c3258037002908be96783d51fe610442f188e7043e08ba113c02d259e0f441ea88d90016006405386130c0a004c07780e3044e1a74acd87612692104446ac38b00f11d8611b8239002608d400c86e50dc2123416f80cd1f223e747c78f971f42188ca8c422781f603bc80782270ec21342113c23701de3fb411c82df20420b2c499822711a91d86371901d0c0a185c386876091b3002c00c80a70c0a08dc11c80130c2e1c3446c88eb11c203bc07d80e32046403c7cf894b00460b7c06648eb8c26181400980190d3a566c2db84cb282a23aa470c8d90c0a185c386800b0032029c7fc921501e2252c4939201012a024426588e091b3181430b870d0016006405386130d861a744b28ff9242a249c04888d912d31c0c47449658c261814361869d0c2e1c3407782f3124e408a4b1c00b002600640eb80a7011d252e4a58703135925264a48703134925860cd8ee882ff05fc0ce81a703523bca0bfc17f1eaa066c77c417f82fe0664869495f92be25840c68199213925864af8ef9030a3c2a4afc19d034e06447744959834a063488a47a587a6002c11c823500321e94ad1495787464a1a4aac5d9002600649b3820b07f6033245ac947116a230a4a3c229043e236a45ac2251169250e05c8e86927b24f4223844d21b124f677a84411ded24d610d821311b51ee62d484610f7124c64b9877d1365249e4858703124122fe45f87031195234648588bb022e234248fc9410f0a253a068c2e901a124462e485d50ba633aa482c1971e3523f647b913d054a455a47bc2ab055244d2477c94f0e0a265a46ec701128d233e17d9556896f12dca4248b984be4c9206dc0db2b6e563c76e80eb1f31224604a809314f51fde007800501511fc6a1a8ca68fc7054c1b5871d07ce4aba2bec547277913de23d857d09ed1f761fd92bc8e7f1cfc45147bd82124a1a3b9c3fb0da91d4603c8f148e871d0c63d452783a6149a3a1c77118f91c4e1ea85b927fa1c4c9434731a56e00241bb4713aba61acc6a145178a2e249c2894711842e1ffa36ac5d9257a003410546bba87a07fa35cd5b5233913e62d6811d09f115260a68548855f0abc15983b88d670204020800c8d634a8c1cd81f28d470a44974839b05711a7e10993348d37175c41246938b92545c2f246758cea0214235400d801a4a9232fc00d2b39049e006812682d700340b54651801a1fda063c00d018d191e0068e248c3300346924615801a3432308c00d1a1d182e00694ae8c0700346c64541801a36c2256c00d2a05129e0069304894b00349b8449f801a1862010c00d0041102e1e8840a883300fc2164417821206d401d8692882b1c3c9cd85148813102420a8b6b0d022dca20ac6870d063072204cc1f16ea1a1461b43138002102470d8e29062636ba204d35306220c546da41f580f200ec0fa42fd8ec618f417e43258c921872180c0011a460a9c6a042ff8ec6196439342f78076018c0da807885b7537ca3f8c1484db0e6c94341f989b2159428941dd801a0af415c8081260d060600683f705220bfc710830103ba0ecca908021241654a20abc15721ea3c540c390a882af4d1c77981851e11034e0068541011d02be00493ae801b0034192401f8166007a012c3f325d1007e8a59142801b00343f1401b87de25fa00ac44525d9003600a85b70b72006c00680a90c06055c2f480af0c22104400f83d30bea0af415b869b04fa1bb200fc0af0c22180c35186eb05ed0056012801502ae071c208401585ee055c00f80d30036003426580a90bce005447786472581009617b8157003e179c069801b001a132c05489430962005403c802511ba10240ec8910804b197c01287f0803f09b42f885d7282a055c3058603003e005430a81f90ad21c9c38594db03020b6c20a89b5120a268c4cc895f0e02538220ac771133e10d44c241f98be2175ca0a80d303f2505434f41f9803e00540bc80af03f2129c2529037082a413a0fcc01f002a05e40fc9033208e10563de8409843e084c45c41f9803e00540bc80af095a448c8be87bd03f2087c45c4025882a009446792c081a7184430180d308121ac434d440987aa51b424f80d3015e055c00a84170832006c0668d43081226c44c789350ca21abc6d285e70d6641f425c89888813006c00a80cd1a861ae449e899508121ab435d46b9802a006c0668d430e221ae435d80bb017223da35dc157015e105c20c8da50bce1b5483e46b98ee6264a24fc0d303ae005400d86b90bee03346a186bb093e1c4635586a91261127e0ab80af1d661dcc96089930bce127a35dc01b002a0334057898f126a1944a5f46b987aa034c4d8946d127a02bc00a801b132a033435680bb2115) (ReplayFast.packedGroup 6 0x423412e40e580b601fc32a805f01ca45dc01b862d0882110c8c09189050245ac0ea87ef2636512c19d892b023e3f44017829d232e1b9424a86452551075612c81d5288a0b0c829910300c250ec1bb40e580fe18cc02d803f0862139c11f9181089246241bb8281277644ec881916b232e42dc01981050312039211fc07f0c66017c43c908d005e3f4412087e10d7e4efca1f919480b701fc32a805f047a0954792823f2302016c8bb8879211a00bc15d8fd10afa09043f086bf277e09648ca82ef0dc62e4202dc07f04aa3c94292805b050245aa12ac0f92302095412ec0eb1fa10956014807f211a45dc31682550fc220c419d934d092600bc14e846d11f1095632a805f0d7e4efc12c919505861b8c35e407fa31e095412e8f2501d601fa12ed18f0c4609543dd86551c1e384c11f918104ba479c75887e10fd21b4c35f934f106a00bc99991af26ca21e42e591770546166c23b846f096e13543da4255a31e195411e825508a6112c222844f1e4a46048bb918904ba00fc21d91e700c21f8482986bf03a909768c7823d04aa3f4403f8453088a113c7929177231200e4247843b0fee542491a85bd07b61434943407f9fa2188c32a805f1c1e384c12e8f250052105c35f886b0d32414c1618081019a019c881863f00fe01ca20bc0290c461f8443f934d05e619a212ec6230caa0974188c6bf289e4ccc829423f8caa4ae4829823f231e188c6bc841710fe513c7e8423fa572414c0798fd10072513c3f0883121da45dc24c802f0502189c19d82a722d600cc11f90b70622119c8cb44178db63ac202dc05b216e243c93b87e10fd246249a7883526ca166c28f84e7037a15aa02dc65500be105c3f7883b04b6016c9b245258502440c3168e0f1c2645ac433932b066e1fbc3a2886126361494294859b09261244a2584b90f7123e637286a091ef1d3c8b547598eb245aa47ac08509064692477c42f0862122e245847f09fe1672475c009000a05f2465d0d3030e3d5244ec4bd11390abe00082ae890b0f9c242469b8b92232a33ac5650d35016622580588c8f0e9c3234489891219d2474d3291c7118566c9861486930fdc1a448e78b9a4e0a470d59515d5049e1ec812691bb0f9c75348d986de512246ac3cd1b3523361f692a6919708746c341ed9aa207b2128c62f04a123161f894ac8c8f0ed432348c1852202923f1c2e90fc522f645e82172ace23d245dc9350dfe23ea45cc5d10e7d007e00f9143209e0b2c81f489d85d202ec44e48b3878e228a44bc4ff23690d8e1fb8362904f1b8417047e3854a02dc3e447cf86f622e237fc77d0f0a26ca2f1c8fd1f9a15f647b8fbd054e3f02242c1530af90ce62ad95d8861f02440f142278c1a181411b800b002608d403c866f050d07e629a856c802b4d1400a40198ee2256a00ac01507e207e400c895c83f307e400cc771003107e60fc801507e62494174893a83f307e400a83f107ea032630686050c2e1ca4386921b046e474c009801d06860ce488891f1071605da00cc01507ea240400a83f307e20fd411b8013046a00642428951124a257449d85e3044e0e2c06480b705d2415482c905f066e40c418781b52055178e00a83f3124a0fc44ae83f5002600740bb88cd029624ec009801901922462242c01507e624dca41801d002a0fc400983f502ee0fcc00c80c907ba183430b8729090a243446082e9016e085c8204485846e02dc24282e9121622ec10b8ea6890b41648378343206111c635780c325390a962e4821d1c7908be3e7946083f31bfc00a83f307e20fd41ee8927054a11c4acd822f1366253c480895b126e1d7417d81d32ad2205c3bd87e3129207e44ce422f8e0608ba0fcc5bb07560ea426c81f90bae1212238c61707e2183439484711296178c34188268bc71de44d9447187ea0fc41f983dd0bc611c444b89490ef61c0c4a848978c26183426586c10dd5197e38188f888e326cc23884cb0ef625222f1c8b3054a1bfc309860d0c0a185c32f8897129207e42f189b3129e24044ad8937133a0f140e985d5051e4e0c357899091670a942dd85b51292225e44b85e38c2e183439485e2912f1dec4d945e38bc61a1c413c02f0ec31c0c4a8871b127d178e381894488e326cc4a7890112b624dc3ae83c503a6175417d871b051e209c45988970edd08ee3b889a884471c6c4ad4015918a181430b801504461044465823b07a20f54a41870d001608d400c85e30ec222fc3b38235129e23a408b821f08e1178e05385e2847708e411d89630771232e465892091a3087c85a48cb8ee224923b0c00b003a070409c45e38bc60aac15491aa8bc73f841538ffa84470054207841107aa0f44302800b003a185c113837f26de1c3411a82230bc623443b0915b054e44fa3b0c23511961d8479a48cb854e3d3c3b0c1990d3b232c3b888cc8bc742d486680f51e01088e009801d046a249c45f8767129e23a43828117132e11c41118211134a2404a2d817d2ba511c685382a721450a96477870311b9088e45f822312d108be3b8895081af46cc8f782a52005005601692cf002a035c1ea800b0032029c3098605046e08d41418287045e385c372869c844f08dc11a847081af035c1ea800b0032029c1e886050c2e089c16b870d0bc63f3c3a38fca8bc703cc8bd874722fd089e1ea800b0032029c1e88227045e)) (q (ReplayFast.packedGroup 6 0x5ae005816a836f002c32840c78016031a0aac00b0c31041e005861481cb002c30540c98016180a060c00b0a8101ce00584ac80b7002c25340218016184200ec00b093d00660058020802b1abc44740138bb253b2005c0e500b61834005801d0c2e0054208838b06fe0e143949567291600640098073001a0304a33813f28b60552009c013003a05dc30b86050c261834185870d046e22f408380c904461a740db814b03a9088e81c82c9221107563b88900836f085c4814107820e22fa00cc01912b9041e10b865f12010396083805b002a0f4cad1867f01ca0234306861728f610441c280730e5200340db8761115506de3b888ec82ab1c7438d89a082831c7400641078dfe041c00a87a502820e2c11341418dfe1044083c947020e53d445d88c312a625b40aa8237046a0a0c2ec897311b6181430b8d2d12ce1c2c3808141123e56b46ce832c8283002c00e830d06d604740a090d682ab53d44b68947118622ec4b988db0c0a002c00e861707122504386870302aa0a046968967028255e408e80f52199055611b8235050e06ec4aa411f8b6a15aa083c93529ea23ec4b683991169039611c8235282e0052060c783047502c638d800c80ff0bec3c640739366183430b87290446003202dc05b126101ae26585f080b71bfc3b8897680b30fec2ec8e7d09e501561bf9322806309246c74027832e064c78d400d801a463c0139177088a00c2029c591041500c68ae800d231e1924013917700623c940298861087e139c40d9189242e192402a887f110a4d3c1b0892305aa147c0c1856a80a74574440802722ee00348c78649242d00c6018914d001a463c13a805a8063014c017800d231e009c8bb862122ba1eec8ca805923021b8432584cf08da12547e880310db24bb202cc00d231e192c01391770c4235e436d887f08aa0c447e84053847e450401e8235001a463c325802722ee18840298669110221fc43086bf02aa3f4413d915d22d64ccc9f2905322061acc1bb90b70f6e4622029c00d231e1b4c8ae4051837a1cc2006c00d1e4a0144072914c8097205c467400d80a2453402c800d04fa45aa006c051229a014c01391770056383c709806b2282012c00687ef0fea21841b0883f0f2a01cc8c48183033e064c85b910302121fac8cb9365235e18a42e5842327ee11842d484e91299012e013844722ed0036028914d00a6009c8bb802b001a20c441b934f0f4e01cc0c1819300fe0b04881400d80d64504028914d00a6009c8bb802b1c2238544338d592382440c1618333001a21043d38795009601cc8c490b70306011c08487eb232e18a49fb84e7027e0c7419180b100ff01fc82940b180ce09548de400d80a245348e083351ab20b0c433806b22824d948d7800d005e39948ca88e322b900362e58053004e45dc01582331c1e384c31295d1084613542d48461001a20843d187990f2a14b2006c4610b96440c11a802722ee383c70984d5083e16a441087990a5a1d7c85b80b1008e1e4c03d80c1001a414a058c4d7020e15fa035c1d500a3009c8bb82791e4a111c05890b704e6450413c8f2504ee45ac8ae823701d63f4402887a32636047c035405181be17ec028411f804e45dc139914122ba09e479280eb1fa200ac19d892b005e0a7424a88f88163009c8bb82791e4a09dc8b582732282243c3f483610097111c025406ba30201ac792402781623c94013918f023e09e48a6411f804e463c0588f2501cb09fc02c40b1804e047c8c7407f81be4572035c0f922b9016611f914080a3440c3599052804f009c23391970e9e009c233919700a24504897850d00b101468b5802708ce465c30f804901ca08fc8a6827522ba3c9401480510a1a441ca51846d005e0cec36982a70fca4c6c44688810d1617e4334405184ea3c94014915d01ca009c8c4806b220601440ca80eb0c9e01fa035c237009204246ab81b700d60d3c0be80210bb602c428285388163012488386a50161039607281d5847e4532072c27508a63c9202cc74d2311009e8ae8027231e03940ea93bb232e01648a0827b11ed095606682052b51075601380e500b2450413d825d231d03967928059228203e4075918124fa3f4202dc75522d5016602c9053004e463c85b803301ca0954017805b11024c6c8f3884f1fa20a74022849b0e5d016e792805b229a463c0ea80eb0d9a3f448ca808128510956792918f00661b4c19d931b11020756229832481cb016c8a6918f03aa4c6c4408255005e1b4c072827522d5095631188791af246020ead1e7109e0cec7e8829d005e126c9d940e58c92187422781d480b309648a08027231e42dc019825501b23f4402d914d093200bc19d87e1269e01648c0883d04ea18f4072425981be3c941388641004e463c8a693330fea20fc02c9181107a096212ec7592311095606f8f24804f4574013905304aa4604846825981b23f4212ac02720a6039c8ae411fa2ba03e408f9180804f09548a08027231244bc285919704fa1d2c8b5402784aa450413f8f2504e6453485b81a1004e1514688834108a2440c28f805300e61e8413e81cd27a5095611f914d22ba09648c0908d1fa203ac12a4259847e45348ae80f904ab09e4792423f80b64572072c0e522d507568c493bb01cb1d3c8cb407f9fa21264017405b80fe016c0728f25089a111c8c09177023f) (q (ReplayFast.packedGroup 6 0xd5614883548db7137c37e46d5802e1384a29435587b60d522fcc0990bf115562aa855f14891b4e2618cce8d9b11ac30786070e51072e14882b682cf059c0e546b381ca245a352c699043a1a763bd878316b11a669e8868b8bba03b21a5c34b0a4a032416f46798022001409f436384d20d8a2fcc09f0031079608d81ae80ab0794a41805483cb079402a94830bf119a6651871b1889197e1fb94bc8ca3340438d8c708c9f0bec1b595808a8315045d4405382b60484029464b8fee4dd2324c4f11cfa1042322c3d32a7d17e63c285f88c4307c4a75861d8736395223dc41d08f5126e336849b2a1d04ae1ed812a8c270e2cade461181364be2302d4cf0b39150638d8b788a0b2a8456e44e99c7a4fbca7e436197ee1c6c25540b18a0a2d3a02ac5410c2201542748d0301621df465040b1948e02c467f860517ea340c26586130bee135c56d8b4d19ce198c3ea87b106c22e9c1e5809103c6045c4588c2f18e605ec395838502961c6c1b791168c2b045c1e3830e8c0b02c467f861305da0ba46508ba709ae0f4ca3d8b4d18e60fac05b814b197e07ec1b7933a8163184c17a82f305de32845d38bf521760dfc05844e98a821844523861300aa181426b8d03169a339c05c86630fb21ebc27446058c221812309c2290c263282274c4e9197d181667f87791a050156308805503cb32843be8d0280ab184466a8a470a82184c3028055169a185456d80930b6207945fa8d030c3a2e9ca7b87c7253e22c474e8c728c3b0fbc30990bb19ce3a3c1e38385185d07961f580b705d22e9c1e9947b18e6052c0fd87d50f6207946b68113185e102e1c28245081518562a08611148e184c1ea840f07e202c202ac5410c22291c3098cd50bb207741fa95d326522b6c208840f01260f441e98c2f015a045c02a8fa68c0b184466a8615169a18745fa8d030bee2b6c0498ce7097202e4302461d9a061ffc3ec879b2a5e339a30ac61119aa15040ee8adb01264f440568fc0816302c46814613843e085c56d81dd169915ee05c8645071e15ea308c78501a114963b19326844f16e4113400380061f82274c0711d090cd6274843085a31c6c63040d181a21dc452440d181a217e4309854105a20cd426584d70c3a087c1b086150c2236dc04887cd0f5e1dc46608ce900e212ec39c436187a61a5c85d82910dde09f415c42d1866a150430984d70c3a087c1e781d10eb60d8430a86110c9236dc1f580b7051e0ba43e3881f253e0be429283f106fe0b42308c77117510d8626584d7043e0f4c34b86eb0dde195c30a86c10c2219e431082bd06c21f5231fc37f28f618961ce8d168c4731346604621a4ca2fdc8ce8ce8866b18842a0861d066a087c99a87c70f9a4a7c42486230c2a189431f929f2a821892311c21f266a1f34424809307e61764ae98145143a51b420880ad07a20d9431181171f4e1fc409e854528bd188e6108df116dd0cd619a86218ee2335a19ac21f266a1f1c94f8853066a193c311864b0c41193e99a87cd0ffa185c324464b843e550429246498ee22fda322c5d30e7d0cd610f93350f8e214c04981d90bb20fd46a195d3143a02b46aa882b000e021c3df83350e2a3e9c08b8c21186254bc5db463f8c7e198c6f88ba88c7f22c467446258c4a3a743318c608c4b31d49a18ce88a4b149463a8bf707ce377a311cafb169e54bc59e462196c61c445d4461f8b561c1cab1461d8ee22b72156c28f05d20ab230cd28901f9185e174828f11a917ee945890681a315042fd85f925ee02342fb80cf0c2e4a4c30a8771042e2fdc0688ba88c2f185410b87710c222fdc66b8ce907d616bc2e984b90616330230ac771169d184e3c087711a01184605b80b917cd1836932860b9e0e03f2302c7c924c9180e91a9107256117ee2a081dd0bf31dc465145079c0245fc283870e8b3716cc6b64591818e52922bfc08d0e1115ce637872b2a3a0032058c0b118e515062a08cfd0ee233ea2a0c7830a5b1dec681452982961a4a292c7111d3a2f0a282c71b162913f61fd87dd0416056c06344fb87f2097404092bc863b039418e42c58faa1f5c3c68819058913e6230919d01861abc98944e98012139226bc5b709965052058c72b016112de31e842a895b1ab41f594d0894f045c1b992be893f217c9f6449b80ee51e403a80188137026c0508018840f0fec06382068933016c9484493822e24f2246c3f1299512162eb94ec88ef16dc035c5d700d511be2db84f088cf18f441e44558b6e17ba113c3db110e0264943809f044d085610a8484887f1cac0064423800e10ba20fc70509f1105e395814086c31ec471f43418bb6522219ac3d126c50c9627d857309f90c8e19180bb016e2d02191cbeb01722bfa076c0ed0f1603b43c1877b19590c76148839d060a0ae4966804300310c461fb88328617118410087d50fb2208c3d7847b088e03f216ac36d06de0dac50242c1ab5a4cf2151c0412a8e04ea12ec5d902d6082a12cc6e525cd095e246959484ab025414782e90f3a235211fc28f05d250c211dc2e9051e37c441488d484730f6c0f94237a22e148488a4235846a08dc4de811d144d08de08b811b157908d65468a070232304a119c03900c24dec01092f480af0b2402b82568017002c359422780161dca111c00b0da9077600587128303002c0c041d580160772093c00b024d) (ReplayFast.packedGroup 6 0x1df452a4433801a1cdc8c3874123190afe21982be903b236441f8a008fe756cc40e87f2924326ec50d811d1409236635686ab147d22ae3c4877914451ffe177872513e5104e20988ab124220d43ff86a111561e044f58687012a23644eb89310b720f5470f904d017228ea498c0ad1f9a249e04a809313711ffe3ff88ab12431e0451947ff91da24840ee948b13ae294c4fe87ff0fb21e6ca978a3a924323b41e989212716275a490c8ed1156270c99a87c7253e522c4fe919d147523b63c088aa91b307749fc48ab94aa1de45284835906a1e143c08a1e80ff0f2403f483594a21e245104815829e053458847838b8e2a3c08d8ac48b8f045c08c8c188b470f9c38e8bda84330864296454d81222dda296c77b1155130e5908435163912d66208435187911f60a7814d161d086610c85a308fa177407680552ace170c2a6822b098617944398875102a1ec43bd88ed106a4a5c46c421988fa171c34e87830a5a249c2a682190b4612d42f2892110e523de3bd88f6924f1dec6784921a53e54f2485c38f11450cae1d6839f065523664519335071e0e4446c8c7e906b4cd441a45798e3a2c6a294c14f029a1c6458d447d8ef622ac261888f0d1608ac29489210ef600acab388910b4623b469887cd0f62212443a890b0b4615e42e2847d0d0e33c2490c02b11f107961b481e491fb1c44490846a8a53223c115869d0bba14a407641718d6e05c2294c4c30056168c47e88c50ef614a447d48fd91f210441bf877b11f923e63bd88f8924b2bbc3438b5492470254537492185320b7a48fc25f26be24a2069c00101a518ee3408a6886f30de4a62434b8522072c1d9863b00020d2a48cc77b11d924563c1877b17fd243634294709217157c2f2469b8ef600ac34d88f89207052c1b786ba812f34c404b8e58920317142f248fd8b9223ec476951b267123ee3c18c7e91f31e0c5d948f78f0630ea476c78315cd23964f384f913911b4e14786d31a61238604a8a5691b71e0c67848d58d021a1457848cf945e107452248c995a2467453548a586e62292461c2e915e522fe049809514d922f651f8a01233a276a40bcacd150a1abc57246a995ee1aa45814787843a1e1a119c23327651a6601a94208ca7194c34c417f82fe205a374c6950dd1129e1e384a691770f5ca55425d87f2097212cc62f04b1009e0c78026911700ac02a4885852224a23e7c3f70f9d21be1c2870e85d7116417547e3843a1f8a429c2131d1d06061eb81808da70f2c74a452987ce157c29446a58232302a117c3cb03a20bec11746998d322f541798b5a8d330bbc1748b868d272d6c04a8bcc88d356bc5ec429b88d20a6a329c2f505da0bc45b2424d849a190c01f82868c5309ec32145f5850a0a2401e807881a70a44069455d805a214c1d944c98e46554a133c86d1a520ae2015c68b29161a2ca41868b0d260f4c26486970056099c373402b8d26132434b86c30d32033c34583d328f611b43528411268a28742fa88c90cba558415c800d2ab609ec137827d22a2123c44788851dae40fc828904b208a01c401586530c524bb2264c699019e1a2c35285dd09a213242ae4267882209f413346938d160f4c20783f107ea1044352838b0da61a74437888f0abe1a4a442c77b0f711dfe2af88848d2717242f2877f0f0e1a4c439814b253e222a349c78723c61a4a419c8330a7d22d6336801c91571e0c66f488f8f061dec52a46d38ef61b4a32ed2d90cba4f12445cbc10cc62f22442c77b147d220613d85f5056d21fe1f8852490df16942d1877b19bd1f261e982668eff1f243c3877e8aab28d43b88a36863b1dec2aa42678bea0ae2069c267063a034c1dc486b80ce4c3242fc02d08e6214e33f9320863b0c1c134831c90831c145a3483f8d5227e241ec62f2a4d037e06f907e90171804972405785920cdc40580569077091c682483389be1ca2414c4d9106620a403c483599be22cc61d4833807e00ec28a482980c652223b0c2890ec20a0a410d05122b6037c791481fa7621fdc40f47eb816e1faa3dcc821016e1ee2410cb4501762c0a40fd54702ed206e0c98eea903301a40308288902f4ea47758f1503463c6a3fac88b230e13d48b747eb81722fb23f4ce190fa71fdc97a47c98b4a168c51a47bb81762cea3dac0b70176274a3c3c5c90fa60a923bfca010eea27fa2aec6bd22fa157482383230f0e1dfc3da8bfe8c770af431d82b68f6b02ec05b87b48f7302e45f747b58d562d123d3cc43187e107461e47998f4e1e6459047a7817202ec57a424f85220f5c15c824f2aa1028e1eb80a2893b160c24e47a587ae24523d1c42b0c7a23823d0c2ed17dd1e761768a848f3302dc5e74795874e20aa3c5d12f05751dce0b185db0a751d8631a866e8ebf0bb45f844c9897a13142648cb28dd319b437443c387860f045734759807e4b8a3a7c74f088a21ba3a7d17108a63c5a3a6c1db28851296252809d00311d16033930a8e730f6c9434731816e02e45f2472585da0bd44fe47118cee1c2e044846a85ab1c4416a870a8e230b543884715848a4a52389cbed01722c02388c37506e2280a385ca0f06e63002384d3a7181e1c0460546ff87b6075c1dc8e0905221b02252c4a500311bae39287231b410f8e7b6844511c902661f183ed177901ce04c80728da712f436944a5894a022a039c09f00e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9448a45c3a5261e1a152c78707aa51ecab388f90d3a15fc17481d307d60a9417d87d51bee55a22a5c5a729ee35bc3ba44c58b8613142a585e48f0f246448a87870d3a24649e888f9113a212a3c3c5a7054a1f543d894f711f2222c2d394d90a961e1a3ddc7bb15f116fe03181788a9b15342df435d873a0d723bac9ef0eea27b2352c9210d561a9236ac7190e3a312a0dbc1b704111aae08b811b155d18de3ad870728810df6355863715fd026604c8bd907ca312a091c0170712048c45d418186fa060220fc95f083d0afe91a82be8d731b0c3ff44698ba61ae21f0cb6908d10c762e694b282bb0c7465c409d87c20572045c09d011508660c182188a0f37fc28341db83b61b52354d2e70a7d18de35586a88b7f248c54d44638b7e560c15484628b7f471c42a92088b2318dc38645198172325a27bc82310b613da27cc0b9199d000e01a82310006243a0aec3ef07d62f62092c15d0249081e9ce95990a31056e382926880a716fc029815b0b2206da029c3fb040e082c09080530b1613e2401c38329dd1f8e38c871d154d15e638c85788eff191c33e477b8e022a7a39fc701155d1ace470958b15d91a6e03394768a9b024c2a6469187de0f9c50b410785221c5434881068bc300f4ac845df8312206a2d2cce102322b3214cc29905c516861bd95308a5b1c6435944e9a49614ac88d402b861a00aca71868a897b20cc29d402b8056223a096c8ff1e1500ae34583d1091a00ac48a873f0d3a147c0bd814d019e02dc817402b80aa00ac48a873f0d361a72015c807043a12f440389150a5a00ac09685c9123213a447c44bd897a201a2bfc77b11f512f610e8915097a00ac2d0884d0b4e177c2bf88f88b4300ac2f088f90efe22742bfc7e30afe246225ec02b063a21342d285a110062e9425e8cf8909b172471e929f10e60b1c425c77b11b5212617493a2900f1cfc34e46ab8d561abc3568b568d571aac5a244bd87da1abc25e46ab8d562d023c3c4c50f0d200e2d285a119c5168e0a985a28ffb1c7490c47fb9c46385a3dac09301222daa39fc73f11ed1e7e3808a908f231e4414445c59b7e572a25ec2e9051e171405d84bd27461e7c4038575109a0b1a334c7190cd11cfe940868a89570a3c17484aa8da71c7463446bb8e3a31fa255c72111990d86395800d09561c741b046b38a821c745be469f8cae1b02149ccf10d5a342a045c29301150b2601c939e858f12f448042c583a6052c16281fb05920b1ca6145738422166a2aac3eb291d15261ce93cc89f30e7408844b39eae459c0cc90d4883f42bc84981951dd5104e0849360878b052c2ea86ba8723001409c42bfab2a0afa1acc3a7075a0e0c1ac434b87de1c642a44131878a0a3c09843058e322332092c305024a524a14fc3c5101e0a7c3c643498baa13e219ec3ed29c905062b9833d0e56050463c433d8e564d04006433982960dbc19c42e587225272150c3f7123d08be1be8715048a1e94107c2e50526048a101d3731a0e080a098c6af11cd048e0918131003107ae94f833c812f13542a3841e802b005410787370aaa025c0ee93d1015a1744a2d94ff06921dc43ae8927147a271450a89ed148616c41f4894528da0f4409e8a0b023a07ac1178fa90f9a0a84727434983ba4f44a2d89ef126a28fc52a823b07a251b450043258696295204bc555012e104c3b884b2812f1744a2d85d725ee17dc269808d0a8a531c04b8771147a290c1a489fe812f519c08992f7011a28fc52288cf012e212c42e83250e0229522e8c3fd01a317440688771147e10d451745d180aa28f421a8a2c8b5f1ed44fc80b9139515f676d80e31e8512ce4ec8213138911ee476840b14a5104e4e3821313b5102e3b88a5086971e045294349812e4e4ca9740978b521184259847a802b083c39b80152916025a185c55d05220fcc1e9834b10fe192c6f283490d6e1aca04bc55527a2025c205893f0ee20c2a205d3d113b60c2c4e381f70d3e1f1c94f88bc861728f42e989c513fe38f43ea87b111664da450581130815025e1e992f703ba023450e83a707ba025c49f80cf0c2e12e433180b90fb218343cd82672a5e411422389f4812f4bdc04681dd128229543dc8a3f0b5e12e42e9830b145d00562aa8015127627ba00ac737041e104c00a85f7124e02b404b86d3126e24fc6a180b30ee2104469887cd10920f2c2d88a3d0ba21cfc6f686a70cfe15f413e86e68da700542fb83ef126e0f2c42986178ee228f204bc737041e00542fb8930802b025c4f289f7051e0ba400a89bf146e185c40193f11461185e3d88db7146900560ee8a3113a2005451b4097812e251c49d87fb2a5a24dc0e88d310f9a1ff44a4875d07da185c4ec92810da51fee2ea81f711ca17543fd89498ee227fa3fdce3d0faa1ec43fd8d310c2e27124a3c09703ba251c4e489cb047e274a4a3c1dd012e17544a388e593ba279c25c88e4928f1dc44a2c9ff047e28f204bc94503ee025c97b8a3f0f72023497f89ef140212e42e983dd05d2244a4a2c941012f27bc50089c714aa0f2c3438096928307744ed4097851e0ba404b493f8ee2276249dc77113d924de3b889c48da7271450589ff13da1b4c50a493593de295450689c7296e291239bc737270924ce1cf82971c4d24c652a89c7147e34c4a2c8df0907f55b4ae54741ab2a415c37747378f0a) (ReplayFast.packedGroup 6 0xdc439580210e1e049402980590c060dac3b887190efa1c2441c8c4886d7147c39582030f0a1c0c36a88391895080e6568cf91996337c20e862a824b04943b8877d06d50496101878518fe04945ac42039656312c64f8c990172080a20ac4150f0a17d21b8c3710ee21e1464c843519110dc61ef85b906e204be097856929d617cc2f7858b0a2a119c9d6437187be0dc428cc77d192e10d46434371873232b41b88b58882b10543bc877d1951105665687891a150dc61b8870f04361df467c8705070645a2203c6fb0d6e1c9a1b5cc4916520dac17d8519293d0fb63be8b5687bf008419bc5f701d90c1612f953282b700ac6844125843621a2010c021024a539c0ad8bbb0ee22ee20adc1250042056c19b8d3f03ba539ca69877106090cde010812502b6534c69f81dd29ce2c2c603855f18550c165868c2d0abe30220adc15b0f0a056c092802129ce0b963b88c1082b70494a73802102b60a4e3be8c3a82b7539c6074125824a04c60158bf8825700aca9541258056008409281310a3e4f9c31280ed07ea4b4c0158c350b9a308c05d812a826300aca7d92ad016616042e092b3186a308c38c83ed02571abc3b788af100a1e6c424952f18362dc2092c0210526049469f83870056056c6144125824a04c43c2812a824b00ac092857f16a10a4ea6980ec826300ac14981258056049469f8cf2824b04c404c802b180a2c2460681250e3a0b9420342938d1e00ac6f3415b805630142af8b08826300ac652412b80562c942af8c46824b00acabe409980561a3a010c02102620a4c09281dd036e04bc5f9877d17a1008601080990e0e139c09882930b7204940ee83990bb20c3428f870f06c206dc2798013037207149b3820b0736387c265865302b6100c8f8402189ce0a4c2dc812503ba0e642ec8099061a0f6c095802082bf2e8c3418681173104c6182851f024a0a4c1cc81dd02be0c3439586d5066e06dc097870f0e12327c6218b8519263ae40984337824a0a4c1cc81dd0a3e026436a872b02be16e42ec830d09ce1c1c38781b724360cdc32943bda6ce082c1cd8e1e866f13cc0dc936704160e6c00984cb1c3d06de2dc85d925621874943415f824a026414985b903ba0e642ec830d07b60084984812b82564a1c007815f036e01a43c2851f0e561c3c38486d523d244c4291927b038a12d419b9236860b1e1404c4293824a184c07641c181ea3e2a04cc1250382077404c85e517ad056e5ec877917a9026609281c10732176404c8293060a132c68985690efa0c34387851f0e5631fc6788ccb19f21c7425d815a860b02643be81250382026418283df077a0e6428f872b0bb22ecc63f8cdf0e3a0a3c17d8cf10b961184310830d0e1e33e426a87050b523ae475d87ec860b16e41cc83db26124a1c3be830d0e1e147c3958c7f19f20dc438e85470e0a49ec0e292368527070404c82ed024a0e6435e877d0a3e1cac63f82930ff902660e0812503ba0e6436a8099195a173464b80bb0d5e1dbc45788050f3621244638b892526323a0e0c02b1d6a00ac0928613194904961828785024a0f549ab80cf1a7e0c14186851f0e1e1cac0e0841516921eec3818719212107060928d3f0b4e0c1420a8731061a1c3c06794670822070438190510d3a524220ac1250b4e033ca338411038207142a384ec84771dc43dc4125860a04943b88b2a824b169c3058305061a18dc3ba80cf0f32049411d878683e30ba45c041258ad216e409784cb1a26162c9d68415024a1b54840800d210e1124a634125a9d607c40978125013605940e480650a911dd618287750f0f1dc45ec47758c16169c1828637061a1c2438780b70476132c067905120fe531c25d87138ee2326211dc77119222e2c11d8c988c6f0c1498486370ee2327a34ec0f51dc918de18285a70ee216ac26a85b907b64a1c08992930b9e074c64885470c6e118464c45a781da00ac69f830d0e1e555428f94d30d3a1cac0a086250b4d1a7628f872b0c4a486a345c02b017202dc5f445a781c603bc07a9091204e169c7c546258056547a305c60b060a1a2c3b88bfc8c170c14305868b28a9182e305862506091a2e3c083048c4b34fc3c086250ee233da312c0b707aa080c9ab87428c170c142fac7810ee232aa2d3c06127190c1618285a70bcb1df45ff45a7860a0ef41b8877d16b2101e17683df0436101c6f0452782a61c8481d4305a906169c293929316522f5c5c480b705d20a3c1828c968a4f169c5948bd7191e149c9848b89047e325a2eec2e90b930a3c4664527991e32742d48527192d170e3bc8b268b4f32b41ea8d3f26ae2d645ff8cf90abe31fa2bfcc770abf02dc101454b805633aa134c02b1211034e14883f70a4a032414883f70a4a4ba413480d301ca0ae2282c11b022e2b62262d19d19e108ae085813e843b0bd417889ea84331c4c05d80b7168500ae3458219100e08ac10e802b070f0e1c208422b91ee086634582190456170a1c0d531103217d2163c0b90c164d0a10cc5dd01da08642fb82c70d16522c10c42c78bba03b426283811232223c425854b0f6221d42d3855f058d0e0648c80551a6a086447c869d1096169ca7b87c7253e172405c934303fa15fc0a2935707021892262c9190b4e23e4a7b87b110ea1314a6c421984321a2a152c7e30a09086615282190b87520c44742a58b86)) (q (ReplayFast.packedGroup 6 0x1d763ae875b02b51d3e3a7821f0afd13be1d9821f0ad911662778458916732340498aae8827143420944318bda10c2453c5210a4644b21f1c8a708960f8a0c3d0ff1e3e061c859441f902a052c59941a192be06820d5c1ab21f5068620f88b3030e068487d48b39e36062c78248af8ef22ada19ac6090669229e1f18441089a3d8a1f6c78907d910ce1a9843290fb161443e489d86e655fa448c117042256fa447ccdd19b5222e0a8811b15a921fe26c84e1027d1b3694b81508cd319a436a8ca285a31c6416845378a6e1b342ce48778f02337a43ac78119e121ce3c0877919e11e2eaca878a84430f0411095d890cb1dc45f641ff8baa0fbc95a81fe90bb29e43b88a7a90b721545d78771176121563bc87811765068e45f80911501067e0ab819f12c23c120cfc19f268e424a096c855025a06ac0d18ee890ab3c2488a81a1212d213644880911595212e53a86831591212646a8aed0d062cda420c925166920e653b890d158d20ce0a6814f162d208e26586ee903736a46d68d1d030e373a40cc3b100020c9a259c36905f61c1c453449ba192455c0cc8f4a81e33c7c76880f11edd07060e0921a86b300347a8818d22250c1e25983071e3e066c77e4307833e0694859416187a63a02062c3f704be058448d953106b20c1c06294bd09360322403c6330c721bba3dbc39d2621158e381869c88b311643db88650ac507760ee8052805700ac569480580564fd200ac02b0029050601581408fff00acaaa47fd805629923f6c02b2ad51f8e01593d68f7700ac4ea4787805627a23bac02b15f91dbe0158ade8ac700ac2b1474f80562a8a391c02b18ed1bfe0158c788dbf00ac52046db80562dc234ec02b14111a560158c288d1f00ac6194647805630d22bfc02b142115b60158a4e8a9300ac4e045258056293228cc02b145113260158b7a892700ac5d543d780562e7a1d9c02b15c10c3e0158a9285cb00ac63142cd805628e2159c02b167d0ac60158b5084bb00ac5a9424780563362116c02b1759081e0158cc484070f2c187415198721dc461b4143842653da09cc7810e85047e53e952f153503ce55a8093191d02fe05f954f01e60f5c32340f3817e0ecc14892c52a9e221412f83f71902034c0648613060e149437f83d302721b8415986df050a0e0c0a880f3028653fc2f985d9023d03ce1428383050e3484079868f0ce505ae0b58ab909762b0a0b5c4c109722aea079c02b002a0eec35380b301e605ac14982e481e7045c03c803b1f4e429c07990ac82d7309461d88b9183d05461fb80bf07660a44aa780d30192149409c82b30dbe221412f828507060a1c690956d00f104e6015888502d60314aa783f7190202fc069861301920c1c37f83b3052214941e9815107064b1400b82bb048e04e400a827b001e0974388825f10da080c3f9874f045a081c37a86f90e464a142b54207860e152410381790e1e1b6a101d54f07ee3204069861301920c1c37f83b3052214941c192c50576091c09c827b04be080c158870f0ad61c8c36d42b189b6081c37a87230a3615b42f48e16840f0c1c2a491bb28a205e2101c38307a6097c07686ef04060d4c0bc84df0599080e2a4841f05621bd437c851b04690546442954f017e0a4496280d301920fdc18383b30a4a0f4c15d816b001e005c062825d04be554c2649397051205440bc81bd10da081c02a82030ee21462101c2030f0a1c242bf425d8dc609fc70b41d58efa53a20b5c0bf0576091caa780d301920c1c442825f03aa09f40b541d5817e0aec123954f01a60324183888504be07540b5c16b272d075605f82bb048e0fdc1d982912a9e034c064852507a6320430983070dfe4b14442825f00560e0c00a827b01da1bbc436816b0a921bd437c872304ba4d5409c82b10a3615ac0ea42b18bd216d40eac7f3046a107a0b5c16b258d034e34a955c817f221404080bf03ae0f6c15881d50062034a158c0bf118a105208fc11f0be102fe15880bf07af0f4c20a42b18056553c05f82b107ae0f4c1ce88850102097c9bd93030c960114020828712361b8c00a869d0ce61dbc3b88c11092632223b7cc0f0926321a339c67315691a76347802b002a1df41498117127a53a2347c77d0f0a2b9a339c771156d02fe4428081052202fcad381d58cfe1a5401680d2817f553c442825f052202043fb954926f64c0c0ea8247017e18bc1434647852219cc9664637842e084c5108053156918ae064864705c518962ad89028c4300ac0098ca48447176495e8d7d044518762169235007e3b2a309c7630eca0072107c24507ae4b1410793fa8c170e6ca1644fda90603b206ec4fd01b917d69c6915085531c5472d92c481af035c15382a91fad17962dc8d988aff1c3c43b94c70afe113c22292488b9b1c2410d85cb8b962c1c3808b0a8b971c0c42040dd9e9e41b406e88208b8316e4010948700a9169e04280aa8b17123c91a457fa49e110c937455f81f640422a3d20d230e03ec92d4515a2fe3c8c07c915a89fb03d40718ee488cf520c02943df9ba60072029c02100aa03b42b385d709a500860298021296a014ca7380ec80a700842fb805286e330dc3bc8c3a80a7014c149805306e10a4e3c2829286e30b94607436b8bb213f2029c02100a60f54a6b412f8e8e49c2092c74300b31e0463f405387be16e409783df0a3e) (ReplayFast.packedGroup 6 0x57626b80ed00960feca71815d1a6a0aba0aed56702ba16ec157956702ba176c16d820b063a07e418b41b39ada045c0d9431d82c213bc38d874e862f00343b884ee85f3091c00642db89b2176c1a085392a4a145a0aec15d0ade1c3c09e87ff0056439a159c41101d90abe02a84350a95081e475934a818b0e0c062420387c6006a0f3c7f30035078e20e801a83ab158400d410d89fe127200dc8e108c218aca41801b021a006c230862b043e006ca639483002a154c516410d843e146200dccc3021a006c26b81d4803704341fa801b29061184315801503c632bc2d88d6d253230520f1c10d00361184315890727a2191a0d7c1171139043610381af0036330c230862b05660f1c2cd81e7022e0dcc65d81e3011a080c5c983d3063a2f7c1f9829125e611cc15b823d055e0be418b88130f8a0b6c2eb810c863b081c00d84610c560acc2cd8d6d0b6232bc0f38cbb0ae215d41b981172952330c1f580b71c7a55fc3ec8cbf0f3615942eb85ed1a2612c4663953519690ace0d78c150ee2305a103d483145e520ca6441af835e52a41038771290628bc230862b0036081c68c8cbc840f006ca4184610c5628b465d93b702320e3c94b86230c4a174c65a41afa52e081c30f401b863a006c2348cc2803706bc159801b08c218ac18e8b311996305c65e83cf252e0ce4311431d835e0acc00d87c7253e1dc460a8b2f252e19da0eac5df0d1506be661801b05661f2c3e1831d035e516c0ea861f252e1dc460a41af8a8a330cae9814529061184315856b29fe14d4311800d06de1c6c0d7811919790c7666187c70036574c0a285d910ae17bc2da845503aa187c02a831d252e304a22accc30bb2218c66194ff0bb217bc2da8455289a4f442308647015a3f243a48fce8567330ca418015145a0acc2a9c4d70f0228aa159d4830f8e4a7c15942db9986520c230862b145a32fc2a988a5028a0534ae98b2e8567273c1598a2e840f516c661401b9986081ca2d801a8567198c512401b8aee006a103ccc3061a520c230813d040e006c38787032169006e661830d2906118400d8207027a1c3c16d90b48037330c2da84610c561f2c3e187c7253e520c516811706e6006c2ec95d31d3217ba00dcccb165e520c5168cc300360aca347c0932a6d177ea6a946e88c3118446288e08aef1dc40ea4469a8b60752230c8e12ace52a423088e11986559ca63861f0bae11542b285670a8a188ca33811307ce11a46658a2f197a1c042d5836f0296240c0d7857727821f02234c62307ce11844708cc32ace531c30f85d708aa159c2a294670226175448194c888c31184a63956711c11186470956729521a3c1ea8cc3081e0fc431183dd28ce044c2dc846103aa32dca43945b0ba60054476890288c311843b88cae88c3177c23084710d5e11a4a5c80548d1f0f54a368be10ee22f7a33bce9d0c4504be33b87490e6604ba33bc67724fe1cf493746778e761d4c93d45df8ee232d2159d45b197d08d6297856a840f044ca33823483ab177c0ea862b198219dc51785530d1e1a5460b811706e6081c598814d0fe2332a103c677145e1a5460b837303aa18ac08b8cc10aa61a3c10395d30566332a34ac68f252e187a347c677145e075410f862a8cef177c34794c70ced1a3e103956707ea18ac665868b143a135c5ca8d2d25a632c465e94b7182d1a2ea668cc88cef536c30f45df99961e1464441d59982008451785df03aa187a2efd4c70452559c64441d583aa2314644458d91762a3a2a4c8bb158a02445cc430f834200520abc157033e063c2ef411d8b1a17ba015c02b0a921a7408e86de805700ac34a830e8c8f23dc48e462b957e1dc4560462398a21dc4629429988d619dc14c461f8e56003431187190e3a314a182c3f706090ece0b8862a848f091c07a80f72409091e7a880fb1ee9058604c8161048e191c1d986ff009616cc38180ed094e15b469a814082c305842f1c247076505860b0825d848e09720b0c16109271bfc123c771009505863f687fd013209a4025875b079e1dc409580ed05f61c0c2a58df910a61f5412387b1101e1e346db94bb051a08b411e8160856705143f842b183ce4b6c30f429f8b724ac494392f500c208320e8c90102a102ee345877501760aca025c0ed0096520c292415b8c160b72025c0ed0e5a0ac49e888dd01321c8c0ad83e90eba124c347836905f6559c3b7811703a20fd40c181410e36176c10585e3028a0a7c02548dd8306559c45c44a7a5e2129a396c15b0e46085c04c88dd0d1d1aee04485088bc7045c04890a70e5a3f022a5c7710a9514a629493808a831c6435d452d8516529c14144638a5a150206bc4630bc606a406b4815829a053c589441f883e205462c49198ef21e045ac49158e0a2b5a486c18d1df9242609e850928bd1c7e300871e92031c0c3828cf491ff1ccc85a48fb8ee215b247cc7711691035e06b9472909b0a7442648f7853a22ec0488ab891db156c65e46ab991e1dc464846a58d4a1aac545488b82a2045c44546cb8da21b2c7c148e7870a0c9a472d0a701f242b2470c1d52929236e17782f517a1235697a9436919f08a438448b58cd622d2463c5e90a65218e43185ee917f0dbc2a648bd815a04f400a82d5071a43047f788bb0f0504362b28675021a522234ac1190d2922ee049809510b922e63b7821f0a49))) (q (q (ReplayFast.packedGroup 6 0xd863958361001a0bb433440eb8dbe3c6c0758fc88dbf03d40778ecc8c8b2acc1778a7e82bb520c20a40c5818a09a40ae8645018a105221bc1d105ea1c2216dc0550e56003433482f5037f1c7438c8c7c82bb520c0ae83fb29f20e640a040c5818a0feca7c81bf05b601521b5c71d0e320c7463f42db87f653e41cc872b001a1c7438c831718d1050639582db0019031621b81bf018a05020e0c453088e45c20dfc4fd086e03bc07a83fb03ba17641cc836b02ba082c9e881bf0e560704324c669044a0a920e0c6df007201147be84431ed106fe0ae93d107f617641058399086e07642b481bd020e1014387872b0cd21c240e0415d873206fc0ae8415037e16dc2ec83fb0c9106fe0ee80ad0bb20fec1058437073203bc07a81bf00aa1bc439081bb08220b6a390c5211d9906fe0df81bd08223b1c395805507fe1b5476a46f183ba02b42ec83fb04160dac28f839901de03d439586df9daa00fc0de8655a01a110c80d464d83c6322a313c48308d5096e140827704b6114436f425b8dfe1a64118865904b2114479c8f4b00be195422186271e8642344798ec51e9a090433887e10d7e1e3c12d86f10c991bfe22484511e891b7e39e8f508d3303dc8d3815908a23ca2159c277032d056607b91a7089e46a414091a101ee1d5c8d340f781ee46a40ac84531e51056607b91a902b2468c9dd87472355056607b8445235103de07b8f290566056405e844123460f9401f85692b963cba0acc0f71e5244d40ac86df0502468420884030d3222ac50f469981ee3ca414091a10d3244d236fc159056644d407b8f2909960a0400a91a10d33063c0cd910505ee42e20acc2b3226a03dc79481c70ad2159c8d0841107ca100c8d1815900aa0c5c64981e30996322a0acc0f71e520acc2b483e52346070c85c81bd220a04140e391a1030609e48cc886702b21fbc8d6931f0cb21a6495491aa856703dc7948281056503de07b80bd088e468c8468fd501d244d207bc0f7226915563be8b9c835f08440d74237846e148c2959230832b3c548b1819521e90cf6147855529820cf211dc23b04311856573861517651b664328bee8d6f23e45a342ad83c6006c15688428d4b0c5c55646958db21b5c80e45df8bbe203493d468b842612e2341c77d1691119623287f4892f02b424b46778cee460c22191708cef113c222916e8ccf521c331c583059d12e604980b9097203f43d587ad253e1ec4323c90b1bf1185e10986168a2f089428b46398a2e086c52f462b955e086c5314421807e108421646238426086c39f8636884316d42104621889611149204585a426113c907411d8b0a047230fcb21044a298230bc2251645177e2918521226117768fb8443240d117622791f48037117400d445b88b6006a260c4c10035155e2ab801a898f131c00d445788ae006a2a8c5510035153e2a7801a88a7114c00d445188a2006a227c44f00351136226801a8897112c00d44498892006a223c44700351116222801a8887110c00d44418882006a21cc439003512ae33584aa844704d4111420f8712083a2edc29112650d061a089208b770f4447345afa46a1e2a2d4d5670c4116360c18d72882706e420941238022048a2bbc3a310310f963199350858b0f9416241eb87ca07aa2bac08911f915c63be878519bd15863be878517fd15663be878519e10e4600883908aa74a4c00a40ff864603fc48987ad0ba61ec4566890719d9149e2ac801a8a330a0482192a90e96414228bcb1f04262aaa282c0670a8513de45391270a5649c225dc0150ad2415a1dcc29107a60fcc1dc44ab84c6195c0128414890b1e74559440b8bae218a038c07100350ab62d484f680d70054156806b0996102c3bc82ac80d70ab43bc84ab055a1414199956700d6275c242805502f61c840a9872b224901ae25582ad0a0a0ccc00a92932ace16e42fb806b019e16bc02a817b20661c840a989d3139217744e544abaace0f54255946d0b5d12ae1568505002a4a4cab385b90976275c4e989c90bee01ac4e584ab00a912ee156850506660054ab385b9003612ec51d85f700d6033c02a817b0e56149a156c2ad147e12b625d801a855b005494989ef25ee559c4ed8a550a2e294c34182ad092a28fc05c85f71402033c35e88d921150ab600a929313de295428b8a530d064bdc17983cd2ace0ab4a719201141a1c0c6e49202855b0bcc4ed808d14020ab43fc8801095a28fa28bc015252627bcab385f70996033c2d785171401141628288c5142d14163bc85050c2e28fa282c3d50a0a005494995670b7217dc03585af00aa231450b89df13e20a3c17493811199145e17490628a0b51ec50944978d421acc7e68849108111a645d84688347068c45d8b5c88e7087450f4469909a2e72231c7b50b190c3e178959e839b066c0c7909e833f018c95b92d102f1065e0e6817f002904b60968197033d07260e4830e88c3199c00d445588aa2ada096c12d1196062c0ca8ef288ab046464f41978312065c0c98ef8886b45647a68199219510762828a9687d7125c00d43438c724d4219fc01b088a442a169c343067e0b4a1f1c3e7029622421e3c3f712590d060c186a48673045c08c8b6c863b1c043818c2c862f10d400d42afa546082c47482af0016255a16dc66905e2118a0aec15d00350abe3df88eb014d07e635b866b2a19) (ReplayFast.packedGroup 6 0xa4415c823d25e602342b6806b138e29541e78a3f0ba6084c05c89070f8e1f2c85d929f10220d9410083930d220de41b3831914190a5651f832513b6174c5008361002a15b452a83d300d6271c1098e3d0faa1ec4483808d057a0a541c184cb2bae1a7c41143838d7a294c5008a3f018607dc40e80cf05de41aa1b0c0150d2e294c192856d00d6271c4ed82130d8628fc1b580b913de522c1b0436b8ada01ac4e38213097e02e404882f30bf62952192c56d002a135c192436794aa0de43818a0c86c3033c35e881d209d0cae00a9293136d0c8e76282ab1e950c467a3844723e90c1622884431e850be62ee844508b90bd61cd940c85b703941ef42c986fe097c1e342b58256012a141c4fd09de1dc445c425daace097210ec473043a0bcc4f04259a1c203ec85a425387ee0a449bb42518e26325a117cc9d155e22cc1e786191145086e0388f18842b2abc0f18aaa841f201cacb41e98dce077645d80228397078c78b41c181c603ec76e41b983960e6c980415b904e0a440ad41819d92110c766416582ca41d4222908282cb110c227907682a7110c78b4141822a40542219008822b113c22290068043008402a4105888a3b22029d48301da050402940df83c6048a029c05301da159c06f40c584ee031207cc0850c4d037e02a83170e5600342ac86d4818b09f4351405381da15a4001838300a60a2c89780a9838202a2053c4411ee5025e07c80de80a703b4001809700a615a438780c5020a159c02a80cf1042029c38441058cda0e0c2b385690592097ca3c8165050644bc08282530032553c4428089017e1b8c04092fa820b010c03a40538cd60e0c2b38053018a041408a82c90f9e097c0dc942505060cac32f89290dc61fea08ac115099602b406780d4822b385c9f99150820b19b433586131cba0604107822f04ca1b942fa40978006025c1c48105022a194c1228d9504a214b204bc00301da15a4029856700aa025c16d81158706097ca8787610cb2195c1884097812e0bd408a409782a2121404b875f1935045617788db176a025c322410581da159c16d40b5808a123c9bd40a99e2e111478e407b8ee22ca203ad56d01a9015e01c803d0f6d000e0768077038e06f40e185690ace014c02a815300ea17a42f3814103ba07a442f8445042a03640018fcb21fa381c05495490a560214302800c8007036413c827f00063ec487990f1015a0a7408a4003887214ac00682590006459c8a28367226d000e06c8057000642cc1b390a4800704140014057a27a3ef489984010dae02b414e80568007000c487807b016a1f8498186bf1ab23efa10ac445205e40a4821904b04f209fc81f903d10ce202448741e983ba054c03a81410ace01540298569038e06f42a280c5099611140f4902f209614ac28c8659001907a618b81e905ea2b345a0832319c20854a988c6483d30c5c3cc8c93164254c426a85a3096907760a980750282179c2f4856700aa014c2b48077038e06f40e181dd062e07a406c9043208a4eec8978401065a1c2482841e9899607a49dd93e1091e235c897832d0d2a07447e741e98996457c7e28401092a325436b917283bb217c20c8dfd208a43dc06c8fc501525524042859d299e220a0a0c56700aa014c06283170105048e28b86388117185c31540838c3e086c0ee407582a6159c02a8053038e031403a80e301f60c148384075837a054c0918e190ace0154029856900ee01d40e381c3018a022c0418419015201ec21c814122c242b48b68105088a000c8bd827f0179050607384412089048e87c80e7205d029e18b8558810738640418697094a1e9438780a72a620be2053c69706c24dfc24e93510bfa17fc36086e88107023402a80a7010605044948ae914e20f8427883ef0b9e37d42d681e90f8e4a7c10082190eee1e62045c1531c32159c2b481c7037a070c1f286530246020c04582b507fe0dac2509294856b09fc122870f080d048e3298e1900a601dc03a80192606048c1ff912f056a12749bf8360880f51a421b80e720a10ffe387836a87cb159c0e381bd2a620b6a1b5c32d086e4144073917e860b0c5c1ff861f03bb084c5564153882a03140de81c700ea01dc2b4856700a6033c0659375052e0b240ee84cb0832054c0a082a90e1e0be20a9c72b00aa03bc3249005201a3eec1ff87a7062e054c59042f98e5600343348733080245a2164c3051006101c68b41dd80aa1cac16482a90e1e07742e6836b00190b2639582c9028203bc07d8649202507762af935922fd031606284fd03ba0e640ae82f907ca15a42b38051038e1cac9b395d300aa0d8432480ef01f64aec802901307fe132c20c900d062e193464943e5a9061bc407780e305f2153c27e85d902ba344c1cc81dd0e3a34b41f2872b0c921954abb907b0886421a38ec6f10a9e13f41cc81dd0e3a1cac3248721089e110c9284721a4e21114925471d85f201dc27e815d0bb2344c696842c8de3153c27e8399018a0d822a7c4fd02c6199a278c4f105e20bb45b044f1970a0ba45e842f989e21bc40ae84fd073217640ee80c50ace39f41fa82f889e313f42ec815d1a260e640ee80c509e2160c3b9805505f24f44056854e8de313f40ae84110de20e640ee80c505f1153e2a780ea8de3159c97742f98e560d8407a80e301de192476a82f91dce02042658dbf0151)) (q (ReplayFast.packedGroup 6 0x111487b432387a622042084027804e3d520fad2f503e90c3ea6d80ec855f10cc191426d9eb23d7418b876d080a3262050c5b90bb20ef204dc5b90bb2028404d848309f604240b6826d055d07c618781f0874316d403c88eb0aca20a21c5c27905bd0df632b86e306cf0064337433b86e62a2a180c479055610e2161c47322d909a690e84471ea5096e1cd947482a73cc422391b881f311440a940bd81f202f200cc66d0032104420a41cf837a0716057837681ff00dc21340f988a2110c7b340bda492111c7bd405da0ca110c830402980a611ea00cc01901fe0a0431a86330c5e18c433680291e5a3d9c7b282a70dae1d9c5d7805d1e2d00a6317863301fe006401480f522e500a600c80ff0c6a18cc01480f5227100a633686310c5e18cc31a80ff003202f401482a706761f8435f8d5911c60b0c0e286d70ece03e20e2ce4724a903e607f86350c5e19b45d787c905da32a205ec27723b647748cd82a70dae1d9c5d7914700bb1f242028ca88033111c221801900ba03fc140863504ee3c9c3178f3d054e18c479f866d1e221b5c3b38405175e1f24654401990621f840e780bd01fe0a0431a862f0c6219b42ff861b04b609a401b892b0922090ca25842706023de41868ed109ce071433c813d2abe010407c856b0ade16e400c85e70e9909a644482811e6209a496b8f3284d31b243388cd10d11017633686310c5e18d414080ff04d2017c35f8d59277e0b0c7238f3301fe0a04317866d1c8e3e0c15384910fca223412d86d700b909a602f845d1f0a00dc1b3833a839f03fc13b82810c6a18bc318866d04d200d40e7845d1e7e3e1419d805f06cf1f8435f8d59277e0b0c7238f8884d33bbc7768efd00be00dc19d87e10d7e35649df82c31c8e3bfa0e7c4f5006a03fc13b82810c6a19b430d825b084e20c441b86bf0f2e073c793805f1ab24efc1618e471e65096e05e866d0fcd02f607f8277050210dc31a86330c5e19b405e836706460cec3f086bf04d219b43198437050209dc07f8635017a0d9c317832306761f8435f84471ebe475c4718d5904b648fa191c485247909a67af8f3b093a356412dc2c31c8d03fe14084370c6603fc120c49523e503fe07f82810c6a18cc12d40ff89420c8c336828104ee09a412084370c5e391c20a85e707420ea41d583dd011a0e2c1c283f508f6179c2f4859d099e03fc4848509021619e430840ffa8ce10d424d837d0d8e085c07f43a1882a0e2c1c2840f08f60e841d183d5121210d424d86c702a2205c08b8e551496429a250c2770cda128420a889b28d9128633692d6864719b4140827704d217a412086330c5e4d72120c6350c6618bc31885ff01f220f41208f43229e03a47f8424184821f8435f8323088e3d2c79c93311ab22ebc16186c71c8e3d32191c699088e0c8a120c699088e3d2c1208ec484b7096c18841c180e245440e08f44893b111c79d94331ee112562238f44891b0c5c02a4485888e3dba239c4471e3109a6336826888bb111c79a4457889a3c5a21cc555170110de263866d04d218bc25886330982223c2db93c8886711042268f64880f112c77d43ff889a3de2053c0a71ee6111c92043e58b862caa1efc85d0d0e2aaa1e3c91515290e4e1c9844f08a63de21c9cf7f08a249aa1c1cf1f088e45ca1b5c36b1ef2110c7b2436b888e11449224367817a56ec01b8f5e814f029c2268f66814f115c0534339868204f438490d6837f06fc328432d88a63c62192c83910ba1a144254187830e0c940cc81851e190c9648690a08633046408d8a5a862b2b5c08b823d9856046454a41e986722172015c02b085618f420c95950c821e0c03884c11ee63dbc30e80bd0ece024c18a8a948057060c015878303d2133a10dc44f1e3507a6aca90570b5e07a210ac4c10f0505be04c85b706ce00540ba82290b6a08542f4821b06f6106411e827f02de0cb4a0e836a843715c4260821a842b02642db8367002a05d411485b5042a415c21591070832562431e84330341085604c85b706ce00540ba82290cee02642db8367002a05d4114831900e2075478d417586ce0c940ba94ff252e26da0bad29702ea02642db8367002a16d410a905703aa45bc2f4916d09821aaa10ac215252e02642db85b5082a1d0411e421582ea02642db8367002a16d42f481d522de454c91a841901d505d694b80990b6e1aac04c85b5064a16dc10a8367002a078c03884c1045e02cc0ba86b70972324a1bcc78506f10b063b8845482df0d9c04c85b5064a16042c1827928060dec13f816f0a86507416043798efa33e218cc367013216d419285810b06198c0b785390632500ca0e94a086d74fec1cd827926490d9e04c856702d2198a18cc5810b060c6211ec23d089611048b84361a2be11148b243258b720f6424680ec8633273429c4295900a54b42f1426fa44e111490e40dd81ba208211ed16d088a45ea100c8fb0a4900961f9829107a600946f2826f056d07f63688a4a83d71ae43928a1e82871cdc061ca55018654b450b40c38ada01ac4e385b303fa280451f832513b6030c11e89ef051e0f2c0a1821305d207ac3e341fd847a27bc51f81fd14a60c941b589da83fb15b403589c7047a27bc51f80150b6e132ca0a89db14aa174c2d98143042602e43e3929f040207f434881450c7d08f611e832513b508f614a836107a6) (ReplayFast.packedGroup 6 0xc406040dd89c60c2437e94470221027e12f872a80ff119c2a9846700fe522c1c6812105aa027c098828907b612ac3b088c102c2234c03886e505c23d54966800b01b90806a4b804a832b21fc29e409f8096119c9498015024201fca45822705aa0e3404f805502f6064e0388f151e1208a423e409f8096119c03f948b071a0b541ed85b903e6027c9498015250e048411385650cf21c3c038828d0b9a3d6a0b0c29104ce05a426082688257522c20a412180960d54090846707b60a442dc95cb00f20b8416e812b250d052688c8445224104ae02583a500220d5403f948b08ce04fc2b285030a1e0e3439586fd0256006406492d682570a1412480c908290486025812b044e0f6c2dc81f328c60b84949807f2916119c0a48d8f04f604820a4c04b25ba209c2f9412185aa0482095c04b00fe04ac23385d7026200ec43f853a8263012c1ed94968257012c23383db044e16e43de9318824301540bd872b046d03b61f683e4804f03740c9802681bb064c07681a901b903e6443804a81db06540c995c6817751f4706409981f23c6c223916e812f0c14188404b81da54b404b804b02c1025e141804b813203b4ab383370176033c01081310fc60a3c095891100961c3c2738d3f0b7a080404b93a1042e0484089850f0a224104821827b050209d4a179049208a40f4825903f02920baa095c28f04ba03b2025c33709fa08040768131051e012cab380bb019e1d7410b904120a204ac3b482c509250a3e46280ec84cb0a2c143838d04be09949c7428d80e21d420d3c25f0f220e0202bc0570771009e0138f0a82cf2464a2b4121842e4b2a06ecf05120a065203fd293017d00860d3807f004201c4100409780960dcc095407f834e02640b38121034e559c06e8d3f00e21eec292869d0e0601fc03880970a160b3425680b901c3111c83940dd82ce069c03787ff0e1e037204bc09720da0384901407f80fe13420b3c3d528da559c0674121918a069c09084fd02cd06aea4580ce82cf01c400a412180de559c9f4812102ce1d1422884ec82cf10441c2812107aa20bc9f492f9034e559c0b395250a7d059e43f806f02ce03749aa813f2b86123c2a3851501ea1bfa0b3c0710ac61492090d3e90242059c30841a780e2170403541938326069c4ac419380de06540c981aa843301c410b8b2c83f74cbc29941d3a44648cc917845921ad05a62b886aa80ef05a403b830e835b4924222926e823f0d4429f411580324b9a05bc8a90ed5020e45b95d280ef159c3334003815a133405281f70172020c059802300062ab43be8ad0800702940018b830efa2e82001c4b1014a01bc05b85b1099a56e43e387cd253e1ebc08182f105c253cc64c8c4104f2541474e8dbb028a005402a80770006175ca448c93085a078c08a9008816f333c3be8c8a816722ec5cb80911585029603f84cb290600540d680a5016602e408f80b703a607eca718219004611a445d854d08c6175466683e315850866a3582e1073e09d49b541fb835a01fc26581d3015a520c00a80a50166085c06a41d380fe132ca418015035a029408f948b016f02e405b821703ee1ee45418be317823a7404987d50f62241c10c411f814a02e405b86d9023e01fc265948303f6005208fc07f014a02e40d684cb03ee13e43dc8ad1052a024c14640a5835a01fc2659483002a01c410b81f70962047c052860d01fa1eac94f822d03a60a3c14ac30b21750a3e03f84cb2906005410b8071035a12c4052860d01fa1eac94f822d03a6047c146c023059108b61f38dd6814b047c0d6807f0996520c00a8071042e0234052846924ca1f5c3e181fb086615320fdc2171161047e0d6807f0996520c00a8071042e07dc258811f0c1a03f43d587ad253e1ec40fd8907098a2ffa0fdc8c9150d047e03f81fb023e4a5c1f881ad0996520c00a84b1143a085c23488bb0346118c2ea9265077a0ba43ea885d17361ec42b941fb80fe132ca41801500e2085c1f3814b03f61f5c3e18432823f06b403f84cb2906005403882170962074c306811f153a024c62a411f842e49943ec879b023e085c93287d50f6201c425c8bbf18b61f6c68c83170e2e315c33a8c5883a72a9c62e84b918d106b603f84cb29060054038821703ee12c41ea92f728ce17dc208840f011a044c067836507ba0fc40e98ed70c1a06b497a814b029a0e1433c945b18e9074e10b81f70f7202dc05c956f178102961e981f726d64b34370802480ff13f4a96828f013213343ae891103a6012c3f682d305ca1f543d8822d014a0a3415a807f092508b6488828f0fda0b4c17287d50f6201c40258099099a12c419e83d70db613241168573058e0da4ab78295011a044c1ea8e3085cb37e499c82e4867b012c1e687ed01321d740e9833d0f1a012c09582fb09250cf6169804b101e026419e812b06e61c0c1cb433d80e21fb4025828f122212c459680b90a950b4e02587710185029634b83d3014a0af471f8294851f13340fb821704260a5494984fd0f0e231421a828f05d227ea147c217099a13f42928213052a4a4c3c383cd01860fbc16680b90eba074c0fb857f086a27ec357828f067a0b4c2e44435842617dc14a42c585f60da416243a180c60e82219c14b03aa5592213c4190c510ef60388217112908462e9821102964ad499c41b985c209c40dc43a9a1fa)))) (q (q (q (ReplayFast.packedGroup 6 0x43e0de8531021e067a23cc097080a026223bc445209511ce11b81f309b21172237c23302c2001c002846b011e1172234c5970b2a1404456445d8b3a070c000c3a30001116e22d8f4908a2481a22dc453089e3d1a22cc1e3215510ee16886d288732c643b88b1a886f0ccc21b877106fe2c6a21bc37f163110d626e856a8867001ca784431843e19ca201c4030882112c92743dd87ba437a210c44b2239103612e86bb0931102e275820a8807188492f43ed9efa114c93843e7815e07221f2d11b088a449a1f1c4e90a42148c88f421b88a6086a1eec44521b10ed611b81f310510e061da8380879b08a410f8719156d074e0e99229088648820e9c44503a5048e09581c28117048c04581e307990f5e11186a881bf037c04543cd8e1e0e5c2e69248803b0074064877e876b0ed4224844324750ef686d844521c5074e227921e835b074c3ab81ac876f18dc59443b5889e0e02184c63306110ec6347884710a24a7c3e88646875708dc08a85388663136419843a1917605a21ccc5490e0a118a1cbc55701150e061c092390896490a1c0c441088a495a025d49b0095020e041804a8137026c02540a18142012a1acc3a100950d56333804a867b571402542cf859e012a19bc42100950cc69ed804a865f11bc02543298976012a035c06b00950c9623b804a833f067c0254321a5f6012a08ec11d00950c4e205804a8623231c025430f9212012a14fc29f00950c2ea58804a861310c4025430590fa012a17fd48700950bf62f2804a836f06dc02542eb8c06012a172c4d300950b7626b804a8027004c02542d38cea012a166c7dd00950b16279804a8047008c02542bfa8ce012a15bd5d300950ad66a1804a852b344c0254293a82a012a147d4e700950a369fe804a85134bdc0254283a57a012a134c3990095098e9b3804a84bb4ac402542498bda012a106c20d009508de2eb804a8467179c025422b8aca012a113c5690095088e2b3804a83e716d402541dd8bb2012a0edc4cb0095071e2f8804a838717bc02541958bd6012a0b0c5e9009505562dc804a825716dc02541298be6012a090c7851479044622584531ee902eea2d804a813f012c2c3858f000217ba00fc21f0649000605d80010242027a000c04b0222007c20a84cb02d205840008765076a1d8c3e988b5056e22ec6ba87551acd0446025801f02221054265816902c21cdc0008765076a1d8c2c38595116a027c13a87d302520adc21d851d025622ec01f85911aaa360428d88ce813f10540aa8d3d013e12a20b0c04b02aa007c088858f0756161ca4385690e1e058402a8195038e39f468f85cd1a91065602585690e1e065468f8d491a5e100c3844195809615a4387858f0756070c0de831304160a4c3848b050d4a084c706416187564b520aac3ab02aa058496a841482c3012c0aa85690242007c1da83ab0996103c0298161057e393422d8e5682c305a405688bb08a635d20aac04b00e20054265847a82430eac0b081208223012c00083b1022206540aa84cb013e1ea40ed801482ab06540aa81110756105420692d3064211ec0edc071095234f20cac3ab02c24a6420a41618eca1d8c45a415580020eac1d8832f02aa18c420786130cd610520aac3b100020cbc088809f0b76105204fc04b05fa1d8c2658155122e0394ac38569002a01c404f41558096132c0aa812b8096132c00f83ab081e1b9c0ee8168822300041d8812b28320cbc2bb828105fa04420aac765291904ae00f80010762004409485770652070c28794028253012c1d5858f2652007c00083b5038e103c20a84cb0fee05a44db82b711763552088c04b003e00041da83ab283215dc0e392f5081e0adc20a84cb02d222ec6ba84451ad5007e025801f29ce0374025801f1aa2539c2c381f3076e163c1d581110416162c05d8415099601c40b4807b1bfa347c0f1834504661adc08387311b1501ee114821700f5048620784148223007c6a8858703e64a1c02087650ec6162c1bb80bb082a01c445a809e81770eac207401f8096161c94383ab0b2a170405d82230252159402a80dd003e16fc207804b0b8203740388d1f0452085c26140dd81ba012a00fc04b0176159402a83ab0b0e4a1c2ca82230b8207cc020811102ce132c0909463068a01e401380650756059c50e89170dc201ec2b08229003d01ee03d8b2a8243012c05d80710756161c9438595044607cc68f8229024254240138a1d019e1e6468a41218096161c94380bb0aca01540388d1b1a3e14340aa8d15013e038c29582ff06b104460a682171ba102ee025858703e64a1c02085c126fa19e4a0c804b01760376035873681771c3c2c783ab041602ec2e58071042e347a04fcd3d088a34ca03fc59d0a1208aa018c3310095009e025807f08ce16e41aa825f04c204ac46080270bae00c49ee860f0ec6027c06e856503b604fa06ec04b00fe098412f822708ce04ac013803127ba027c98584df059d027e02587630c1e175c46083db0b7257040ed85f88063012c013807f04c2097c1aa846707b6089c2dc8031250e012c2eb930b032900c60258027025601fc130835508ce0f6c2b280310e1e552c2fc813f2b81009e0258887009601fc095809f044e097c233817b11820054130835529160f6c2fc80dd02220e34013411184c201e206ec0dd0063098c0728d8f04e6) (ReplayFast.packedGroup 6 0xb0c1118467017a0d540b181b503761044189941d00de5284045846502d2042435b80b9097208bc3c28ad6817b088c02586e50052119c16182ff08f202641898583283a1dcc05e87672906188c59442c3844607cc26c851300ee08dc16188250dea4b0a161c22304b70cc419e82f703cd063e0c7825a826304c4161432d9f8a11147e5432983b61acc011431582421d2c2014311837a0152183c31708750ae60ee82b707ea10440948145081e0d9473e85450776005410f95d8855f07cc14942ab8ee22d0a148c4c10ee2333213ec771159d09be0aa830a831f11340c7425d879e237a12dc32d22f5090e39c80ab04b9014e2e88052848309e441f82e0847b19e4a0c41cb906631c40a58b4a8293052422081ca844f14ac7ae4201a1a211048674045808a012412e41e182aa07820fec217043e292c31d8a5e83c30afc1ea867903e9073611e830d02360c520e5c421029106a603881cb03c615f20d2c5290a821d9c880419d80d2032a088c11106be113486f418d831a0f720ccc1f303ae4a4439c859d008a169a0c7c44b1e39061e114821f07be2ad2090c12104dd026e04d82408263110422b41218882112c910410d82aa071a078c12b038d026e220844d1e85017e38781d11e0100a602f8029055e026c82b812b27c20114078409b8052026c226845124b2089c038822b01eb015418b80d182420342078ce77038d026e0148f6f095a026c157805f08920ffc89d8d41075e073402293e1021a08ac113848703ba042478f85d1057e03a610b821f14c1026e01482af00be4e9402280f080bf00a402f8f6f08963dfa02fc44d08a64972014c3af0052017c1c98131013603a407a801481d3061c247845301d24072085c00102c208cc7c380490a1a123c23f88ef08ba18040d4810b0446139204dc18702c208cc1d781830332026c7c3850d091e11fc0d4845c830f114c8c540f582c208cc1118227085610b430085ff000e002423584e508b9026e22990e880bf00a402f838301ea111c8fc405f8052017c04d80e908a246120a9c1f30385026e31983af0466058404d81830446089c19481db08fe0d9c19a845c8137000489d82330c660ebc4778009000a026c1949057030e0c1c23e822b02fa09dc057834d050615d46df409ba27608cc1d781db08fe122c2b58311030e11ea02fc633211a0ebc6bd8451202e08cc0b0913b11de3f347d6800903320ca40ed847f09160d9c22e8609112e13941eb847a80a700540ed8834805300a41b581a5072500be0b082330b3a11f444b8601085500a6017805300523d2a029c02f03b600540298f4a805f06747bf805f02a6026c1b381150032182401794090e663e1204dc19d1efe054c7a5805f04fa3c7c11981db0d8a038c04d80411dc21cbc9bd83db0572096c148843c82a7017c78f8f57031e3c3404dcf4b0d8a038c0058ee080bf06747bf837d1e3e1b140ce8f7f034a0c1c01a8f4b030e09dc79e8f8303061b3c78f84052b9a038c14e8ee1273e020439780670136032a01acf4b030e0c1c13b8f3d1f061b3c78f840500be3d9477e8035000a073402181530c5a4efcae687ef01c60a74430931b1dc2090c9ba82051b7e046c16f80ff073e11b410080ac839b1b1478f41a59e3e4234362419d8cca067437381a4837b0c5c08441a5833a1b2c3328131030605841198d41075e133c247847f091616740d481871dfa0974188848d0b4906763328131030605841198d41075e0674267848f08fe122c2ce81a5030e06a6024810b113e56aa0d2d2df23690676332813103b624e43a38f8483230d9c0c88005001e11740ed846b0cf64cbc3fb87390e2a19e20c8c15502561fda0c5c4c102d104c6098924d08a63d92098c445037900ce0c18187006642cc85081a503224354872822b21664324140805521d2053c13a827b217e42f40718893205a1fbc098931b23ce3eb2019c1870306062c115819d21fe06248b39157050201548c5814f04ea09ec8a4913d112600cc3f7931b23ce213c2428fcc833b061c0c2910f01c603bc81a81311f71062e0c5819d030a44a20c5d0ff03164612098c03926f604c49d941a5802a06940c78ee9035242740e6909b02c207843e987390689078600a818f1f4a03bc84a41cd889611040e693c3213107360e690b0831b112c22090dc8223101c77b41098ab20942015c111005604240068445030647f4071907b2b9600e4077900c822300ac0ea8183007e0444ae590870b0a038c0064111805600fc0c181110212112c006818d2b9642020c6c0e32409044601593bb007e04240b083770222060c01f95cb04c601e40088879005e00342c58419113e076c0fe4111801a14343a390ef030a44c2015c10903aa0fb4088802b088a114c7b4402b8056142c229818c814710cc46b402b84ae00bc897858b001a114c6a68d4b1daa3cdc36882ab08260124781825d030a0784787885d01461e8c01540a3809208cc0b0847f03b61674299888b08d23c4c051441388a621ec0c6c7471f1504260ea818324e212447c08447089a49449308161001a06340cc912d21d6104c28680490212162c44f449183060034248912d00c64bd480f80ef242512460ea9271001a0614875941900c2484c0719088890b0a741a2435f88a6112c77b431faa621bcca98831f06bd11f60f9823309fe11720dec4471efd)) (q (ReplayFast.packedGroup 6 0x11ac8d2860f0c0e19ec39483f706a20b9a019d56d0012000c02e804b03b600540198039025a4ec41ab81e711a60b8201cd56d0012000c02e804b00720d4c9d8403983b60b3c2c984df03ce234c372807705c2047c40540338006012c0ed83e6801300240168033046e0b92019c00300120154019804b03b600542a8802d008a4e94075845a8067012c0ed80150aa201740f68027005a011439784ec805b076c175800104663e1c27f81988013000c0ed80330cfe4b8c12b802d000e0024a78847c8013012400280090096076c00a81c902fe02bc0bb8353062500ce02589b703b6000c019908d00ea4e92019c05d0006012c4db81db10da0a2c143825f04c2563401c89391f0e0e34373959305b200ca01cc21b2306114478e403380ba012c4db800303b60e3408380ad01a9000e02e804b03b6005441f807b0072000411980650dc2000c49c8419007e034c7c384ff085e0ddc02a81990e3e00cc4db802b05420692001c0650dc201ec01c8161009601740ed809500061fdc1a285db0e2a009a001c07b00ca0174025883f012a098417a81db02b60a34001409580ca1b8403d803902c20174025883f03b601e428e92f511aa07bc001c9b70652000c165406580f600e40b0805d009620fc0ed801505c253cc373827500ca21e428e92f503de06e44db8361117e0cb203dc04b00ba076c46982408073012c0ed8015007200fc069842f00f2015431e871f00c6177c015873509ed00e602e804b107e076c0b282f900f6015401c807900c6027412983450129027639584f7088a0f8a01cc04b107e0be40b28039012901ee02e804b107e0be40b2807b25ea025606c814080f7012c059823702e2076c1308063104e0b8425e853f0d6a0c7c2d086eb0e1e109a02ec07b012a017417687851601017602581db002a075407b805d02aa01ec04a809d15d20f6c0fa80650476033c5908af501f2421418b86e300aa034c0b240f9813a01ec04a8ae916522c840ed8b1f009600540ea80f700ba05541ed81f500ca0014008823b00e2075c06784b10e7208e4089810b011a0bfc591823d03c60ab438082450cca41e4438828481ef01ec04a809d15d208ec02581db002a01c402e815503ae033c68a81d51dbe08cc39c82391dae042c1148edb163e2ca40f182c2813b01741ea8289057e104411d815503ae033c1478385081e0e9c04f804103b6012c1a2828104f6099c3e48165091208cc03f407b8476025402581db002a01c40678ed900f6410204ac04b03b6005403884b1014a085c04e80950f7203dc1f0868d199e2fbc5d0825519e103de052809d0096076c00a821700e212c407b868d021103de02e83db012a1ee4052809d0096076c00a821700e212c407b8df90fb21ebc07c80fc81ef1e8464c4095814a012c0ed8015042e01c402e84b1012a0f6c07b860d01f3023414640f78f321ddc3f5409580ba03dc2ea80a5013a012c0ed8015042e01c425880f9112a08643cc8b5f17c6025408187af036a20b41df40f981f22e0c1768b5e81f30bc41748bce81ef029404e804b03b6005410b807102aa12c405c868d0c1a023407b82ed05e208e43bb8b6681ef029404e804b03b6005410b8071096202e4306808d0d1a03e4349834903e1017611d805c81a71064059c22b076901760d1808d00ba012c0ed8015096201c4138803f085e034c35980b301ee029410b809d0d19068e02581db002a068c10f8217136e2964530822f047e09c419181e08347033c02581db002a01c47c687d31dad0176067804b03b60174180805d019e012c0ed8015042e08bc0d143019f1a41143e984471dad017604680cf0096076c00a827100ba0b2c10b89b706461aca165c4772089068e7cb8447088a3afc7ce805d8096076c3e980cf0d86234c372827904fe0a0415d805d01ee3e847cf8f911f1e3e5415384012b9903de0ed86b31176068c05281f080bb0aec0ed8f9300ba418483480f70d66029418042718096076c00a8071019e3afc76b80ef1db108fe067823f045f012c0ed87d30096076c00a8071045d08fe11f81db04e21b8c37082bb10da0b2c1988f9c8597076c1654271847e012c0ed801500e209c4165cb39012629aa138cebf1f423e4c1658f9104f209c47ce82bb10f20cc62228f96847f076c35980ad11863e4a0f0c85d14b208fc52f407b83b601ec0258411070a005410f83310ee22d0c534831703c202ec5a64331809610441c28b4514d6078417fc0bb09190a3e02581db002a07540eb8071019e3b7c68a82331dae085c03d841105120afc7c38437051e2ce45ac81a905871adc284850f09124a32147c4390ee21c6c5a18b011dce1abc32e8ee280f7012c03d8014845f033c02581db002a08ec76b8223843e29ac3b88a6883a705340a78438837706ec1ae41638e1e087c1148162837711d44978726836b0dd43cc41ad9bea237a0b1c33b067102de2d980b6825f453c22291548097012c02a94830379037e76d84431dbd02f6071867680ef032400e865b05c1012e11b8223052a012c05d842b096e415c03b8223101604ba045c80b084614da025c2c3017a561c387808b00ee088c11b86770096058c25e404b870e022c02581db0586088c147839701be490c3aa8389243d02f605e808b0446079a05ec08b0446147c0c18355036a06ec0e9874b0359022e02581db0962) (ReplayFast.packedGroup 6 0x15412f954d034e0d4c056802b079a0e84196400f82c2000c0ee81d9000e1174011804b001e012400086e7004e198406080c705b214cc234824c804f001c011804b02c2000c0ee81d908ba076c2e28dbf26f6009c27f8038804f10b401c402382c2000c0ee81d908ba00040ed801d91a61b94025800f03ba19ac00c801d116a19f414d8794801f137c007401d83ba07640258661003a14cc007c4db0ad5001e00181db0096001c044870b0e2253c433d86e7001e17141fd838a801f076c0038711011253c4373870b0c1e000c2c9800903ba012c00a8029001e009c415860b0045009e04494f1002a0fec2ba82730576008e0c383a11d81003e0b0804b03b6005405a87f7015a4dec06680bf018a093c020952305aa146c0b18f14800f164c004800303ba012c0ed801504120a0c166820d074a0e9c1fc80070dca003c0148023015a0214ad34023857a061c06a400f828a151400181dd0096076c00a87d305020ddc17b827f10760d642378327117a464c27882d514e2088419c40078006077410481db001e1b9c24480a329e200e40038376801f000c14183a703ba0834166859302c207640ed804b0dc2542c47a91a50d8211bc15e800f0bfa01e421780270045002600183f5081e0e8c1cf81dd2652076c9e880ad056a1044025800911a609dca6e80cd0b8a36fc04493a50066025c0c080ef013100ce00183f5056e07740ec804b02c214cca9688e88013000c1fa840f07464a640ed93d1015a0ad415b841103b2012c0048161006600e42e2952d04ea01442ba85328073009c0828ece8067000c1fa840f07460ad415b81d903b600bc05187110dcd009e05480ef07d5002605681dd03b200540e1811d0b0607cc18780270012152429380eb1e8d009e19b801785f20504077867680133b3c2278ecc8007002402e800307e602942fb804b03b60054a4594e328da02b43598329073e1b9c03882e3125e164441f8ed30e8e3b3a004c003014a01742fb804b03b6005446986e500f601c400492f30d66088c76040098c964e240564003802e009c0048003009605544db8098804f005c0de8055046e070a00bc017000208cc01c8045004e14249758032804f01140258027136e05841198001002e000c0ed856b05461d3403a813a808b012c01389b70072005c00181db262a00cc15180d48067012c01389b70072005c004800300ba076c05d850f00aa4e5405488d30dca53cc014872b0065009e01c81610466000400b800300ba012c0ed801503ae176c01380bb026e016c2848055272a0224494838d05aa064a013c03902c2005c02e80450082011c9978085024e009a023c05d0006002401c804b0ad601140eb81610466076c22e84df0a5e4dd400a804d015205a410b81a90d6d011601c804b0ad601740ed81610bb6075c1198001002e0024146839b07b2557c38780cb008a117403f84df008e019437082e280cb0b8c37186430191011601c801700960a341ec955f01960e6c02e81db053100e600b800300ba076c0258039008a26dc3fb80d4808b003c0b081db008a164c8d2846b29e2183c2ff860700ca009c713839b076501960eb800500220584119804b026e227c0c886e6808b075c0028011001e0584119800103b6012c22e850900fe15ac44f853309be4eac0368d9304d6032416d4039800a003c0b082330002005c00480030096076c00a819d00721b8c38880a90b1a011403f8e1d0e5d00e6002801102c208cc000801700ba076c025803900ca075c22e850900fe15ac44f852f09be1cbc6c981f905b501961198001002e076c025951110be1422022c005002200544db858d0a12227a01cc00f033a05841198017000601740ed94f1005200e41fb8574807311ac303860f0b260674963804b0e52150c02a856b0a1e15d41cd8033136e389c09b80268067069400640178006017402581db002a00e4119816100ca00cc40d845d002e003c8d2846b0c1e181c33d82610cbe01b439485050621005e01c823300ca0584001804b03b60054019881b08ba4c540ab8045002e26dc06a403380ca012c00b89b70072058411980330012000c02e81db0152234c372869b2b1a117498a939901a9019602e85930072012c0018009002e26dc032856b0a5e137c054804d8dca07e402640658b26136c05486e50cd6013600c801c8093138421a40458096005c4db8009000601740ed80ad0152234c37280c4802f00e40b08233000200cc001805d0096076c00a81d70e72090c0f785db05fa003c00b80850e5e1674022815712520e32022c53102f100e602e80030012011401c804b03b61a6c02480cb26aa2fec04383f705be0d3c0cb404980ba000c004803903b60b8415981e6808b000c0ed81c88067000c0ed80330392012c019956d0012000c02e81db002a05fc3ef82e100731b8c0f34033aada0014003805d03b6012c1198161007200cc9d8853107ee0a6422e81d7011e15740564033806655b4001805d0096076c00a815705420024001805d03b6012c1c682fd049601344db80ad01521b946d14039806655b4004800300ba012c0ed80150ad602bc0ab817105420e346a8824b0606013405680e51b4500ceab680070006017402581db002a00cc1198161007202bc38f872b10360fdc1d982990df2117201cc1610466012c0ed80150a5e14d40ab881b08ba))) (q (q (ReplayFast.packedGroup 6 0x4a4423d821f045222bc559400580ca00dc208805500720fac001800500c60044033806d00a500de0328039000611ec1f58037009e018c033d10b088a4432027c03705f204bc1f58067009e4432033c03705f204bc1f5833f009f00e42b592f50a3a4a44028837f06a601541e6802a806f04bc01c83eb030a00dc28e90c7088a430a01bc2f9025e061401b80390ad61114861850f0e8e47ea01bc3eb00c2013c17c827b02b208c413a80390ad6139c83391d123ee18b401b8055029e051c8e087ef10c24c6c3c980ff125601f4236829d068a3fda032c05b04060e0403481cf029200e4032801500ce0154036c14d01d9019e033806500d20e0401c80150ad6080c0e2837f029204840c4818d0a1e0c52033c06500d20e0401c8015040601440a481cb0ef2019c5a7814b18e901a61c08039055e15aa032c381007215ac0f9829300c9019e01c872b0a5200aa032c0650406016c01c83050642015497a8063029205340b34065807203d202dc05b00a9017600181c680b70c5c00b404d91160744866404985c20fdc16f83ad052e4b1c1b1404780920134a418a0b185604f40e68047185e1c3c47f8c3b001a0d2c39580831615011e0268003008d0136a418a0b0092087c54a40498006559c1ea826f0bee30ec585840f002e01545dc83f108e2301a023d4831416073409e8c2b064a307c3a08458808b1c0c382877919f1010e10f802c807b00f4005c16929060054021800b04de09243a08045008e0184ae5851d05ae0634ab692810f05011e022804302d2002c13794830fd101160b49483002a010c005826f0492011c1c28783027a520c00a80711dee3bc407d8eea801705a402180450dda0124101886d050e0a2c005837f281501260b48043008a1bbca4180150eb20e042b581f3052607140a4841f2a820dfc0dd947a808b010c0b49483008a15ac0944045808a0a04023c41102d101160b4804303e60a4c0058e17010255b40d580aa8017520c00a80db041e026c00580e70381010e001803d911e1de443b403b83ba198201cd483006b012c20a4033854a084c017c579016100b61e387030f3d009e00b887519dd005e00b8109004e4d146134027804e00b4025830d000600742b5826f027a005c672814302361c141b9802f04020a0438780a6804f000c00e804b005a15ac13780170286106c3a082dd01d2009a017c0030dde06341a18110805b012c0848003049217440f98293003a005c2a28b4519d201c410b814d005a309c1b98869036231a43e088c52a821ec4568859b0c2900b60258109000609242e8801703e60a4c5a28ce9029a4a5ca71872b087605ec06787b92075005e0848003005e09240168017003a0b749e882b707ea53fc1488535253200cc38d8a9d0572317a017c02d002e000c01782dd27a20a4c1fa829100aa07cc94c87190066020c39540338e1e02b49348399202500be3be8250805b000c025802d002a04ac185804b01a200b615583ef005a005c074801d0a8a00bc02a8109029a06bc0388771184a07fc94b836f18cd00be084801d00e2000c12483ef0baa00b400b80e90a8a1dc467181190b5a18940199297005e0dcc0d940338ee2319a017c771184900b613e8017802e012c06e40178006004c025810904de0f5420783f1002e05ec39582d100aa205489280fb2225009e5688ce519e21c0424f8d18803b000c094401785a210fa005c00b089a0382005cedd08823b6a004c0030829001e26780038096076c00a80710006001c16280170096000c00380092ace05540ee81db002a00b400581b70e7207bc17e86610bb61cbc021826511a61b9401a865f11d60e3416a85351e563d047ac8f151eba0a9c114876d1715002e0258003000e0024ab3800b026604d4020856b29fe0e3416a8f411d8e03bc78a400b802e012c00180070012008cab3815503ba07640ed800b0cc2082c0509559074e0fe411c85f900d200741c6813f05aa08ac78480550e56089a00ec0030096002438a86e51c39002e0aa80670016103445040178096000c00380090046559c0aa81dd03b2076c16682630d620a0c0db83f90082005c00e80550ad61efc39581370a1246941c682d51e8209b478a401d804605540ec807303f5005e162800280130a7c01d82f72b96098a003c04b03b6007402a8009000e000c0ee8153002d00460ee95cb00f20824008819e802f00542a8801703ce116c78d92350dbd005e3e98419002d008e1d1809e803b000ca7f8009000e076c00e8023085618042fe87290625008e00194ff03ba07640ed81f308e60b4ca4485990115007602581db03ce0be433b87d3001f03bc0a04009800e000c0ee80090096076c00a88d30dca070c2c181f320ae003ca7f82cf062605cc0b68659283a1ca437d801d040a009c063802f2aee09fc140851d11aa0e2c7898022805f11e42188098804f00546df85c526f6025c04c81d50dbd00760ee81c303e6415c00a820d003a1f4c03c803d0502147446a85e10047035c16a816303d242a200ec0970132038c06f400f80120c42003c009000607740ec81db00020584003845d001e0824141810f005e14cc1fc801d0e56012c0ed801501521924015400f801e002400380230dc2009c6df88d703b64dec02585c50071009e001804b02c207740ec845d009200040ed80151c561984017853302fa) (ReplayFast.packedGroup 6 0x1ae013932880d3009c4744067804e20aa032c00325c1018e0018a4a80c3000c63e405b80061a8202cc00302a1013e0018ae2809b000c572404b8006223a023c027038d00d601381c2800300d400040418006045201dc027024500de387804c806b08ac12d403184260ec200bc017159900b600b8cec803b008c7004015a90601aa009c0230061002e0f9851a800b04ac2514003804e000c086804b002a1cdc01a80150ce6009c001804101e2002c00a8035193a00140018c8f01e60072005c035002a010416080270006004c01a8005002a10940258041005a0dec01b81c70256002c1518093009d00de0028013006a0054212804b005a0dec00490a8805b04f41a0870f0e1242d200ac0270026000c02584112a5a0d941c281c7006204a418285890b3e05540958545061e00540168aa500c2301a016c0270096000c0e3812b002a01c420881f310de04a42a281550b3e0e141b2952d000a004c01b81b3005a05ac8bf403795120974601400580060174013800300960014a9694ff021a26da002c02700060014086800304921c3c009804b027a0c9400a821f154a2a7c3bd80591511001601a80130096001401b9345141e087c54c4005804e001201ac77d0f0a009c01a8003021a2b9a01ac027008e08940ef80030096016c1248035032a0a540b78015027a0754857821522f100d6023805b29fe000c12482250782077c1fe804b0a8a018c00a837500e2237c3418003002e00ec01a4063804e000c078403b809620fcab6803a80bb009c0e3812903e600aa023c0130efa1e1463f4041804e000c02e4037804e00da009c0270096000c00981c70256005420881f310de00c42c48155070a0c1418781290a8a167c1b28041043e018402380630b8e046499a87c70f964a7c3e1806500ce2c1c283915b01ce08b2033c0270026012c00181c70256005402081f308220e141b2859f02521514018858902aa0c141878061008e1dc418e4065804e012c00181c702560054094854502aa10441b282b727a2051405681b100de385a031c7f1216a05140a582b70b95018610f811711ca06ca020c0270006004c0e381f308220e14025812b002a05540188589060a0c3c437802d008207343b8841c80b3046c020c2592199007603881e3098218748b640138666004c0208229003a105c02a401d804e000c086800300260104114836d00b20074038854504920f0c3c2837911be2b9a02cc77d0025010602587368027012c39b802700b2004c001804100bb07cc0e34059804e0ccc001871b0cd2092464f855b00e21cec0e3815502561154abd8c9103160ab2020cc9f0ee23272009c4e706de0ccc0018013001a5134020870122d245fc0388f2308960a048c6404189ce0ccc0018013001a51342ad836f195a0fa402c8ab50232193c607805d165201840a2804100e206b2020c02704160e9c1cd83a504c6000c0258245055235a441d8e170082102a030c119068d01761f483c480b3009c08640138006087c10b8013156a16a41db40138ee2000c55b8013165500e601c805915c61de4573405980b20c3401c81cd0e1e520c09e870511a101661868039039a1c3ca41813d19a633d456b83730b62087c02284a721ae0dfc63640398072016410f85b300ba057c381803d0d02129caa08c6a80bb087c1e48703016d016601c878115a900e601c87810ee22b9201cc039043e0ac401e86872a82216a01cc039027216ac383811b0792520c259836905f607f401e928f06361a044098a670f8a052c2ad81e4807316ac383811b07920c343879483027a0fd485a81390966287400f4027846e015401382370072077402c803908220dfc01c40598e320042029c01719dd009e013823709190146179809107960e52027c0091f8500e611b8310805700e42b54011805600440e980548057520c0bd872b00221044015828100e23c3a01dc003009626dc0c78309026100de0aa805c806b02e4256904680671364115818300e2075423080b307563dda014c47f02c208cc01c848b046a1172008d4830ba1003eab88a5c8013003c1b28011009600a40a18411001100a61b284110ee2003c008804b005200245104011802200cc20a948308f60dbc3a1403380221de43c084152906030c1b78c7e8023105401987792906030c1b9801080671054a41847b06e61b32014c3fd06ea1df401a8142801f016c20a805b290617441b78373001e1b343bc80118f024a5c61d400f8e861de402c400980121dc41b7837518921054004877106e60dd46078003046e0dd40ba81c680130dcc1b78375189630441888237082a0016001816f038d00060048065001e000411980390ad6000c00281d7057e0a242848483099d00160078065000a10441bf80390ba200041198161000600cc15b83f500a2103c47483d300221cac014802b0dae06fa019c41106fe1cac208837f007205ec2e88055005614a401983a8801f015433b800f000a019400180370076174410e8015065e0caa01dc00504d2038c077803b02ca02040a0403b83ce038c9508164806f00140f380650006003c0ae85d1043a081c0f5803b0655003e01b81e7000a060c2a883bd030a0f9403192f5001d00de0f380050072147403080bd02c9004600184810d4100260048064800b019400182f907d600e42b5812f006e104400292f50a3a)) (q (ReplayFast.packedGroup 5 0xb60f9807307ea009c0c1859309b201a2014c1f30069009ea968072804b0014039801d057e0c6200fc05b002a007c362401d80e6060c0128027027a0e440f9801d03b20ad415b83f5002601ec01a80bb01121bdc033929b00ca0b22013c005007201ca012c02500e60f449c8801c804b0e14039401d800a021200ac005002a0212008c011000a00ba00dc8f100c5005603981832ace0adc1fa806b002a0c3417b92f500360074387807900fa00dc85a80ef1f5d006e00a80732ace006c001801d830601cc15b802706fe0ad4ae5803f07ea51ec1ce8001008209e41ad401b88c2060c03982b52b96004c00a830d2ace076400d870f0b8a0b5c02b801d008a463200ec70f043e010c42e82f32421006e03982b7056a060c01395cb0852171400080412535005603983f52532014a007c0730e1e559c02d806d08c63f340219022800b00140108015005a01c4345804b0256011c010818303ee00b4007883f000a0054038868b009604ac2568213003a00d468e801b1e3a1cec00680290151006e010818303ee00b4007883f0012005410980711e2a001406781d50422021c020808304ee0124790800d0eda0182007c02100e200b400a821301723b5c00a802100e200b4002868b009604ac0238009000a0054016802100e21a2c025812b095a084c05c801d006a3624821804d05021cec006802905950016018802d03ee1de43c0803d0256003c0198855000a1a9c356802517fd00160028031007a04ac007803310aa0f4c0048021002a00b40ea807104220bbc3c0877917fe54ec63f4005806200f401684bf004202e42e9804f011a014442c8899108a12bc22f846103aa01c436e801b0cfe106c002405180420054109802d01721ecc0388100809f00b425f8015042602e42e9891312860e3c7494033805a12fc00a82130172174c028400f8ef2002400a821300421e240c181df005a02e40fb80350a8a1184038800f00aa00cc02693552ada20fc09d84551dd501360108071002a084c01680b92086412c1408ed6804300840394031802a084c016809300621b1c36b857a8043520c0404015805a02e4039804d02aa0084144801525fe011c046821707e212c430682c700e9013602c804d0ee2013a02cc7790f022b9a029c08b0f020162016c873005a1dc40294039aace0212012c0252175000e00180388067000c0194037800600da045c00306e1017e001805e810f000c96b40858006059a041c00306cd007e001801e804f009c1ac4081800611ea03fc003092d01f600181d080f7009c18740798006222a03bc027091501d6001812480e7000c20a406f804e23ba036c0030811) (q (ReplayFast.packedGroup 3 0x1041528f02801f01cc0048055003a005403883171dd6087c15f8efb08c2005a004c00f00e6000c002822b07ea007415f8009253201e2004c00900e2007400a80731de60e1402f400f80e6000c1158071003a0afc00a87790f022b9c67c821f2a250016039801d057e060c00d80050006009c00e801500e601c477580091e2a0e14012801104561ada001c073003a0afc0138183000600540d0803b103e217c70b8023001e007c06a91bd10d60ee200fc00500e6007415f8222801f0014039801d057e009c0c18003002a068401d881f003e01fa001c32f00e6007415f8029000600bc1e883d3015a003a017d38b00e5) (ReplayFast.packedGroup 2 0x840028003001200ac005800100ba004c0ec8077000d002e0048055004e0c1c04186090006002400c8041001e0014009802b005a01cc15b8027030623ac03881d9003a0054006819b1eba0e14386824700de002a007c00900e201cc013801d057e0054775821f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30300 : (runProg 6 (evenMask 217) (s30300,get4 s30300 0) p30300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h35 h60 h64 h72 h80 h84 h88 h100 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s30300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,Z6986,(R u1 Z3 1)⟩,⟨Z748,(R Z4978 u127 127),(R Z7662 u88 88),Z748⟩,⟨(R u64 Z1624 64),Z5587,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2508 113),(R Z6320 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,Z7150,(R u65 Z221 65)⟩,⟨(R u84 Z1035 84),Z5106,Z7844,(R u84 Z1035 84)⟩,⟨Z1953,(R (R Z5709 u100 100) u103 103),Z1953,Z1953⟩,⟨Z2748,Z6550,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z378 8),(R Z4246 u126 126),(R Z7304 u80 80),(R u8 Z378 8)⟩,⟨(R u93 Z1286 93),(R Z5233 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2165,(R Z5859 u127 127),Z2165,Z2165⟩,⟨(R u60 Z2958 60),Z6761,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z564,(R Z4564 u100 100),(R Z7466 u80 80),Z564⟩,⟨Z1445,Z5455,Z1445,Z1445⟩,⟨(R u109 Z2313 109),Z6092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6872,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7027,(R u65 Z34 65)⟩,⟨Z789,(R Z5010 u126 126),Z7691,Z789⟩,⟨(R Z1734 u33 33),(R Z5626 u103 103),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2525 49),Z6371,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,Z3866,Z7183,Z291⟩,⟨Z1099,Z5132,Z1099,Z1099⟩,⟨Z1974,(R Z5741 u126 126),Z1974,Z1974⟩,⟨(R Z2784 u126 126),Z6640,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z486,(R Z4362 u126 126),Z7371,Z486⟩,⟨Z1349,(R Z5260 u103 103),Z1349,Z1349⟩,⟨(R u35 Z2197 35),Z5974,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3018,(R Z6789 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z580,(R Z4690 u127 127),(R Z7501 u88 88),Z580⟩,⟨(R u93 Z1487 93),(R (R Z5487 u103 103) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6150,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,Z6897,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R (R Z7070 u80 80) u88 88),(R u65 Z66 65)⟩,⟨(R Z906 u20 20),Z5037,Z7745,(R Z906 u20 20)⟩,⟨(R u35 Z1819 35),(R Z5655 u103 103),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2558 113),Z6436,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z316,Z4074,(R Z7227 u88 88),Z316⟩,⟨(R Z1147 u88 88),(R (R Z5156 u100 100) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2043 8),(R (R Z5778 u100 100) u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6716 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z510,Z4426,(R Z7409 u80 80),Z510⟩,⟨Z1377,(R Z5288 u103 103),Z1377,Z1377⟩,⟨(R Z2240 u99 99),Z6012,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u60 Z3060 60),(R Z6818 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z605,Z4916,Z7543,Z605⟩,⟨(R u29 Z1503 29),(R Z5524 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z6212,Z2382,Z2382⟩,⟨Z3433,(R (R Z6934 u80 80) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z7108 u88 88),(R u65 Z115 65)⟩,⟨(R u84 Z968 84),(R Z5065 u103 103),Z7806,(R u84 Z968 84)⟩,⟨(R u45 Z1873 45),(R Z5681 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),(R Z6486 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4154,Z7269,(R u8 Z360 8)⟩,⟨(R Z1197 u88 88),(R Z5186 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5819 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,Z6743,Z2869,Z2869⟩⟩,⟨⟨Z544,(R Z4516 u100 100),(R Z7436 u80 80),Z544⟩,⟨Z1411,Z5424,Z1411,Z1411⟩,⟨(R u60 Z2262 60),(R Z6055 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6841,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z682,Z4955,Z7613,Z682⟩,⟨(R u29 Z1556 29),(R (R Z5550 u100 100) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2452 64),Z6266,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3488,Z6956,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,Z6995,(R u65 Z21 65)⟩,⟨(R Z772 u80 80),Z4986,(R Z7668 u88 88),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5597 u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R Z6330 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,Z7161,(R u65 Z233 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5115,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1960,(R (R Z5716 u100 100) u127 127),Z1960,Z1960⟩,⟨Z2755,Z6560,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z434 65),Z4316,Z7329,(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),Z5242,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,(R (R Z5868 u126 126) u127 127),Z2175,Z2175⟩,⟨Z2982,Z6768,Z2982,Z2982⟩⟩,⟨⟨Z568,Z4608,(R Z7472 u80 80),Z568⟩,⟨(R u84 Z1453 84),(R Z5462 u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2317 109),(R Z6110 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6878,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7038 u80 80),(R u1 Z38 1)⟩,⟨(R u8 Z794 8),(R Z5016 u100 100),Z7712,(R u8 Z794 8)⟩,⟨Z1756,Z5633,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z6392,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3878,(R Z7191 u80 80),(R Z295 u72 72)⟩,⟨Z1111,(R Z5138 u100 100),Z1111,Z1111⟩,⟨(R u35 Z1990 35),(R Z5748 u126 126),(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2795,Z6656,Z2795,Z2795⟩⟩,⟨⟨Z492,Z4378,Z7378,Z492⟩,⟨Z1355,(R Z5266 u126 126),Z1355,Z1355⟩,⟨(R u35 Z2207 35),(R Z5982 u88 88),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6794 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z584,(R Z4706 u127 127),(R Z7506 u88 88),Z584⟩,⟨(R u93 Z1491 93),(R Z5498 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6170,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3366,(R Z6905 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R Z7075 u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z922 84),(R Z5046 u127 127),Z7751,(R u84 Z922 84)⟩,⟨(R u35 Z1823 35),(R Z5661 u126 126),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z6452 u88 88),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4102,(R Z7233 u88 88),(R Z347 u72 72)⟩,⟨Z1154,(R Z5163 u126 126),Z1154,Z1154⟩,⟨(R u8 Z2050 8),(R (R Z5785 u100 100) u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2844,Z6721,Z2844,Z2844⟩⟩,⟨⟨Z517,Z4450,(R Z7418 u80 80),Z517⟩,⟨Z1388,(R Z5297 u127 127),Z1388,Z1388⟩,⟨Z2246,Z6020,Z2246,Z2246⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6823 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4922,Z7548,(R Z613 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5531 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6222,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3452,(R Z6939 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R Z7113 u88 88),(R u65 Z126 65)⟩,⟨Z980,(R Z5071 u126 126),Z7815,Z980⟩,⟨(R u109 Z1917 109),(R (R Z5686 u103 103) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2651 u20 20),Z6504,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z364 8),(R Z4182 u126 126),Z7278,(R u8 Z364 8)⟩,⟨(R u8 Z1204 8),Z5208,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2144,(R (R Z5827 u103 103) u127 127),Z2144,Z2144⟩,⟨(R Z2889 u88 88),Z6748,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z548,Z4528,(R Z7441 u80 80),Z548⟩,⟨Z1416,(R Z5430 u127 127),Z1416,Z1416⟩,⟨Z2281,Z6062,Z2281,Z2281⟩,⟨(R u64 Z3171 64),Z6846,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z695,Z4961,Z7630,Z695⟩,⟨(R u29 Z1566 29),(R Z5561 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2472,Z6280,Z2472,Z2472⟩,⟨Z3495,Z6964,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z7013,(R u65 Z25 65)⟩,⟨Z778,Z4997,(R Z7675 u88 88),Z778⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5607 u127 127),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2516 113),(R Z6342 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3821,Z7170,(R u8 Z261 8)⟩,⟨(R u93 Z1070 93),Z5120,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1964,(R Z5724 u127 127),Z1964,Z1964⟩,⟨Z2764,Z6608,Z2764,Z2764⟩⟩,⟨⟨Z455,(R Z4329 u100 100),(R Z7340 u88 88),Z455⟩,⟨Z1322,Z5249,Z1322,Z1322⟩,⟨Z2182,Z5954,Z2182,Z2182⟩,⟨(R Z2996 u124 124),(R Z6780 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z572,(R (R Z4642 u103 103) u126 126),(R Z7480 u80 80),Z572⟩,⟨(R u29 Z1469 29),(R Z5469 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),Z6120,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7056 u88 88),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5021 u103 103),Z7716,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u100 100),(R Z5642 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2550 113),Z6410,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3885,(R Z7196 u80 80),(R Z299 u72 72)⟩,⟨Z1138,Z5143,Z1138,Z1138⟩,⟨Z2030,(R (R Z5760 u100 100) u127 127),Z2030,Z2030⟩,⟨Z2809,Z6674,Z2809,Z2809⟩⟩,⟨⟨Z499,(R Z4392 u103 103),Z7395,Z499⟩,⟨Z1359,(R (R Z5276 u100 100) u127 127),Z1359,Z1359⟩,⟨Z2219,Z5990,Z2219,Z2219⟩,⟨(R Z3051 u127 127),Z6801,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z590,(R Z4720 u127 127),Z7515,Z590⟩,⟨(R u93 Z1495 93),(R Z5505 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R Z6186 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3397,(R Z6917 u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3679,(R Z7079 u80 80),(R u1 Z90 1)⟩,⟨Z927,(R Z5052 u126 126),Z7757,Z927⟩,⟨(R u35 Z1827 35),(R (R Z5670 u100 100) u126 126),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z6466 u88 88),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4130,Z7240,(R (R Z351 u72 72) u103 103)⟩,⟨Z1169,(R (R Z5171 u103 103) u127 127),Z1169,Z1169⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5798,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2851 64),Z6726,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z528,(R Z4466 u127 127),(R (R Z7426 u80 80) u88 88),Z528⟩,⟨Z1395,(R Z5305 u126 126),Z1395,Z1395⟩,⟨Z2251,Z6034,Z2251,Z2251⟩,⟨(R u60 Z3068 60),(R Z6827 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4928,(R Z7572 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z5535,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2396 45),(R Z6236 u80 80),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3458,(R Z6944 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3756,Z7120,(R u8 Z159 8)⟩,⟨(R u84 Z1018 84),Z5091,Z7821,(R u84 Z1018 84)⟩,⟨Z1936,Z5694,Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z6520,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z368 8),Z4194,(R Z7293 u80 80),(R u8 Z368 8)⟩,⟨(R u8 Z1215 8),(R Z5220 u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2152,(R (R (R Z5837 u103 103) u126 126) u127 127),Z2152,Z2152⟩,⟨Z2893,(R Z6752 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z555,Z4540,(R Z7447 u80 80),Z555⟩,⟨(R u60 Z1426 60),Z5438,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),Z6076,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6859,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4967,(R Z7640 u88 88),(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),Z5568,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6294 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3501,(R Z6972 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,Z7019,(R u65 Z29 65)⟩,⟨Z784,(R Z5002 u100 100),(R Z7683 u88 88),Z784⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5618,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6354 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3832,Z7178,Z281⟩,⟨(R u93 Z1083 93),Z5127,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1968,(R (R Z5731 u103 103) u127 127),Z1968,Z1968⟩,⟨Z2779,Z6630,Z2779,Z2779⟩⟩,⟨⟨Z472,(R Z4338 u103 103),Z7354,Z472⟩,⟨Z1329,(R Z5256 u126 126),Z1329,Z1329⟩,⟨Z2186,Z5966,Z2186,Z2186⟩,⟨(R u60 Z3005 60),(R Z6785 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z576,(R Z4672 u127 127),(R Z7489 u88 88),Z576⟩,⟨(R u29 Z1483 29),Z5474,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6130,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,Z6893,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z7065,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5031 u103 103),Z7741,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u35 Z1774 35),(R Z5649 u127 127),(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4056,(R Z7203 u88 88),(R u8 Z309 8)⟩,⟨(R Z1143 u88 88),(R Z5148 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u8 Z2034 8),(R Z5769 u100 100),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6701,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z506,(R Z4416 u126 126),(R Z7401 u80 80),Z506⟩,⟨Z1369,(R Z5284 u127 127),Z1369,Z1369⟩,⟨(R Z2236 u99 99),Z6004,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u60 Z3056 60),(R Z6806 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z595,Z4906,Z7526,Z595⟩,⟨(R u93 Z1499 93),(R Z5519 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z6196,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3417,Z6927,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3688,(R Z7095 u88 88),(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z959 u20 20),Z5059,Z7798,(R Z959 u20 20)⟩,⟨Z1832,Z5674,Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R Z6474 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4138,Z7249,(R u8 Z356 8)⟩,⟨Z1193,(R Z5177 u127 127),Z1193,Z1193⟩,⟨(R u109 Z2110 109),(R Z5810 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2858 64),(R Z6736 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z536,Z4500,(R (R Z7430 u80 80) u88 88),Z536⟩,⟨Z1407,(R (R Z5312 u126 126) u127 127),Z1407,Z1407⟩,⟨Z2257,Z6050,Z2257,Z2257⟩,⟨(R u60 Z3072 60),Z6835,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4935 u126 126),Z7590,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5541 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R Z6248 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3464,Z6949,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3763,Z7134,(R (R Z189 u72 72) u100 100)⟩,⟨(R u84 Z1025 84),(R Z5100 u126 126),Z7828,(R u84 Z1025 84)⟩,⟨Z1943,(R Z5701 u127 127),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6542,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4202,(R Z7299 u80 80),(R u8 Z372 8)⟩,⟨Z1254,Z5228,Z1254,Z1254⟩,⟨Z2159,(R (R Z5852 u126 126) u127 127),Z2159,Z2159⟩,⟨(R u113 Z2933 113),Z6757,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z560,(R Z4552 u127 127),(R Z7461 u80 80),Z560⟩,⟨Z1440,Z5448,Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z6082,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6864,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z729,(R Z4971 u103 103),(R Z7647 u88 88),Z729⟩,⟨(R u93 Z1591 93),(R Z5579 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2495 49),(R Z6306 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3527,(R Z6977 u88 88),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3538,Z6987,(R (R u1 Z18 1) u33 33)⟩,⟨Z750,Z4979,(R Z7664 u88 88),Z750⟩,⟨(R u64 Z1625 64),Z5591,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2509 113),(R Z6324 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,Z7152,(R u65 Z226 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5107 u103 103),Z7846,(R (R u84 Z1036 84) u88 88)⟩,⟨Z1954,(R Z5711 u100 100),Z1954,Z1954⟩,⟨Z2749,Z6552,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z379 8),(R Z4250 u127 127),(R Z7305 u80 80),(R u8 Z379 8)⟩,⟨(R u93 Z1287 93),(R Z5234 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,(R (R Z5862 u126 126) u127 127),Z2166,Z2166⟩,⟨(R u60 Z2959 60),Z6762,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z565,(R Z4568 u100 100),(R Z7468 u80 80),Z565⟩,⟨(R u84 Z1447 84),(R Z5456 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2314 109),Z6096,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6874,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7028,Z35⟩,⟨Z790,(R Z5011 u127 127),Z7694,Z790⟩,⟨(R Z1735 u33 33),(R Z5627 u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3868,(R Z7188 u80 80),Z292⟩,⟨Z1106,Z5133,Z1106,Z1106⟩,⟨Z1975,(R Z5742 u127 127),Z1975,Z1975⟩,⟨(R Z2785 u126 126),Z6644,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z488,(R Z4364 u126 126),Z7373,Z488⟩,⟨Z1350,Z5261,Z1350,Z1350⟩,⟨(R u35 Z2198 35),Z5976,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3041,(R Z6790 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z581,(R Z4692 u127 127),(R Z7502 u88 88),Z581⟩,⟨(R u93 Z1488 93),Z5490,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6154,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,Z6898,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R Z7071 u80 80),(R u65 Z67 65)⟩,⟨(R Z907 u20 20),(R Z5040 u126 126),Z7748,(R Z907 u20 20)⟩,⟨(R u35 Z1820 35),Z5656,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2574,Z6440,Z2574,Z2574⟩⟩,⟨⟨Z320,Z4078,(R Z7228 u88 88),Z320⟩,⟨Z1148,(R Z5157 u103 103),Z1148,Z1148⟩,⟨(R u8 Z2045 8),(R (R Z5781 u100 100) u126 126),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2840,Z6718,Z2840,Z2840⟩⟩,⟨⟨Z511,(R Z4432 u100 100),(R (R Z7411 u80 80) u88 88),Z511⟩,⟨Z1380,(R (R Z5290 u103 103) u126 126),Z1380,Z1380⟩,⟨(R Z2241 u99 99),Z6014,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z3061 60),(R Z6819 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z606,Z4917,Z7544,Z606⟩,⟨(R u29 Z1504 29),Z5526,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z6214,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,(R Z6935 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R Z7110 u88 88),(R u65 Z116 65)⟩,⟨(R u84 Z969 84),Z5066,Z7808,(R u84 Z969 84)⟩,⟨(R u45 Z1885 45),(R Z5682 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2626 u99 99),(R Z6488 u88 88),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u8 Z361 8),Z4156,Z7272,(R u8 Z361 8)⟩,⟨(R Z1198 u88 88),(R Z5188 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z5821 u103 103) u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2872,Z6744,Z2872,Z2872⟩⟩,⟨⟨Z545,Z4520,(R Z7437 u80 80),Z545⟩,⟨Z1412,Z5425,Z1412,Z1412⟩,⟨Z2264,(R Z6056 u88 88),Z2264,Z2264⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6842,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z692,(R Z4956 u100 100),Z7614,Z692⟩,⟨(R u29 Z1557 29),(R Z5551 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u64 Z2455 64),Z6272,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3489,(R Z6959 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,Z6996,(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R Z4989 u126 126),(R Z7669 u88 88),(R Z773 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5601,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),(R Z6334 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3811,Z7163,Z244⟩,⟨(R (R u84 Z1041 84) u88 88),Z5116,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1961,(R Z5717 u103 103),Z1961,Z1961⟩,⟨Z2757,Z6564,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R Z7333 u88 88),(R u65 Z441 65)⟩,⟨Z1304,(R Z5245 u126 126),Z1304,Z1304⟩,⟨Z2176,(R (R Z5871 u126 126) u127 127),Z2176,Z2176⟩,⟨(R (R Z2993 u124 124) u126 126),Z6772,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z569,(R Z4616 u126 126),(R Z7474 u80 80),Z569⟩,⟨(R u84 Z1456 84),(R Z5463 u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2318 109),(R Z6112 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6881,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7041 u88 88),(R u1 Z39 1)⟩,⟨(R u8 Z795 8),(R Z5017 u100 100),Z7713,(R u8 Z795 8)⟩,⟨(R Z1759 u100 100),(R Z5636 u126 126),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2531 49),(R Z6402 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3879,(R Z7192 u80 80),(R Z296 u72 72)⟩,⟨Z1114,Z5139,Z1114,Z1114⟩,⟨(R u35 Z1995 35),(R Z5749 u127 127),(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2796,Z6660,Z2796,Z2796⟩⟩,⟨⟨Z496,Z4380,Z7380,Z496⟩,⟨Z1356,(R Z5267 u127 127),Z1356,Z1356⟩,⟨(R u35 Z2209 35),(R Z5984 u88 88),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6795,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z585,(R Z4708 u127 127),(R Z7509 u88 88),Z585⟩,⟨(R u93 Z1492 93),(R Z5501 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z6172,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3392,Z6911,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R Z7076 u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z923 84),Z5047,Z7752,(R u84 Z923 84)⟩,⟨(R u35 Z1824 35),(R Z5662 u127 127),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 Z2579 49),(R Z6454 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4114 u126 126),(R Z7234 u88 88),(R (R Z348 u72 72) u103 103)⟩,⟨Z1155,(R Z5164 u127 127),Z1155,Z1155⟩,⟨Z2070,(R (R (R Z5788 u100 100) u126 126) u127 127),Z2070,Z2070⟩,⟨(R u64 Z2845 64),Z6723,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z518,Z4454,(R Z7419 u80 80),Z518⟩,⟨Z1391,Z5299,Z1391,Z1391⟩,⟨Z2247,Z6022,Z2247,Z2247⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6824 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4923,Z7549,(R Z616 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5532 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),Z6224,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3454,(R Z6940 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,(R Z7114 u88 88),(R u65 Z128 65)⟩,⟨Z981,(R Z5072 u127 127),Z7818,Z981⟩,⟨(R Z1920 u103 103),Z5689,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2661 84),Z6508,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4184 u126 126),Z7281,(R u8 Z365 8)⟩,⟨Z1205,Z5211,Z1205,Z1205⟩,⟨Z2145,(R (R Z5831 u103 103) u127 127),Z2145,Z2145⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6749 u80 80),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z550,Z4532,(R Z7442 u80 80),Z550⟩,⟨(R u60 Z1417 60),Z5434,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6064,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3183,Z6856,Z3183,Z3183⟩⟩,⟨⟨Z696,Z4962,(R Z7633 u88 88),Z696⟩,⟨(R u29 Z1567 29),(R Z5562 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u128 128),Z6284,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3496,Z6965,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,Z7014,(R u65 Z26 65)⟩,⟨(R u8 Z779 8),Z4998,(R Z7676 u88 88),(R u8 Z779 8)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5610 u100 100),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2517 113),(R Z6343 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3823,(R Z7173 u80 80),(R u8 Z262 8)⟩,⟨(R u93 Z1076 93),Z5122,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1965,(R Z5725 u103 103),Z1965,Z1965⟩,⟨Z2770,Z6610,Z2770,Z2770⟩⟩,⟨⟨Z459,(R Z4332 u100 100),(R Z7341 u88 88),Z459⟩,⟨Z1323,(R Z5250 u103 103),Z1323,Z1323⟩,⟨Z2183,Z5958,Z2183,Z2183⟩,⟨(R Z2997 u126 126),(R (R Z6781 u80 80) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z573,(R (R Z4644 u103 103) u126 126),(R Z7481 u80 80),Z573⟩,⟨(R u29 Z1473 29),(R (R Z5471 u100 100) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R Z6122 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,(R Z6889 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7060,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5025,Z7720,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1763,(R Z5645 u126 126),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6412,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3886,(R Z7197 u80 80),Z300⟩,⟨Z1139,Z5144,Z1139,Z1139⟩,⟨Z2031,(R (R Z5764 u100 100) u103 103),Z2031,Z2031⟩,⟨Z2810,Z6676,Z2810,Z2810⟩⟩,⟨⟨Z502,Z4402,(R Z7398 u80 80),Z502⟩,⟨Z1360,Z5279,Z1360,Z1360⟩,⟨Z2222,Z5992,Z2222,Z2222⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6802,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z591,(R (R Z4730 u126 126) u127 127),Z7517,Z591⟩,⟨(R u93 Z1496 93),(R (R Z5508 u126 126) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),(R Z6188 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3399,(R Z6920 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7080 u80 80),(R u1 Z91 1)⟩,⟨Z934,(R Z5053 u127 127),Z7761,Z934⟩,⟨(R u35 Z1828 35),(R (R Z5671 u100 100) u127 127),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u49 Z2590 49),(R Z6468 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4132,Z7241,(R Z352 u103 103)⟩,⟨Z1170,Z5173,Z1170,Z1170⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5800 u126 126),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2853,Z6728,Z2853,Z2853⟩⟩,⟨⟨Z531,Z4470,(R (R Z7427 u80 80) u88 88),Z531⟩,⟨Z1396,(R Z5306 u127 127),Z1396,Z1396⟩,⟨(R u60 Z2252 60),(R Z6042 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6831,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4929 u103 103),(R Z7575 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z5536,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),Z6242,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3460,Z6946,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3758,Z7129,(R Z165 u20 20)⟩,⟨(R u84 Z1019 84),(R Z5092 u100 100),Z7823,(R u84 Z1019 84)⟩,⟨Z1937,(R Z5696 u126 126),Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6524,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z369 8),Z4196,(R Z7294 u80 80),(R u8 Z369 8)⟩,⟨(R u8 Z1217 8),(R Z5221 u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2154,(R Z5845 u126 126),Z2154,Z2154⟩,⟨Z2916,Z6753,Z2916,Z2916⟩⟩,⟨⟨Z556,(R Z4546 u126 126),(R Z7448 u80 80),Z556⟩,⟨(R u60 Z1429 60),Z5439,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2298 45),Z6078,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3266 64),Z6860,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4968,(R Z7644 u88 88),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5571 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6300 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3503,(R Z6974 u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3581,Z7020,(R u65 Z30 65)⟩,⟨(R u8 Z785 8),Z5005,(R Z7685 u88 88),(R u8 Z785 8)⟩,⟨Z1712,Z5620,Z1712,Z1712⟩,⟨Z2522,Z6360,Z2522,Z2522⟩⟩,⟨⟨Z282,Z3839,Z7180,Z282⟩,⟨(R u93 Z1088 93),Z5129,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1969,Z5734,Z1969,Z1969⟩,⟨(R Z2781 u126 126),Z6632,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z475,(R Z4340 u103 103),Z7355,Z475⟩,⟨Z1330,(R Z5257 u127 127),Z1330,Z1330⟩,⟨Z2187,Z5968,Z2187,Z2187⟩,⟨(R u60 Z3006 60),(R Z6786 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z577,Z4680,Z7491,Z577⟩,⟨(R u93 Z1484 93),(R Z5479 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6138,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,Z6894,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z7066,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5032 u103 103),Z7742,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u35 (R Z1788 u33 33) 35),(R (R Z5652 u126 126) u127 127),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4062,Z7207,(R u8 Z310 8)⟩,⟨(R Z1144 u88 88),(R (R Z5149 u100 100) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u8 Z2037 8),(R (R Z5772 u100 100) u126 126),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R Z2836 u103 103),Z6703,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z507,(R Z4418 u127 127),(R Z7403 u80 80),Z507⟩,⟨Z1370,(R Z5285 u103 103),Z1370,Z1370⟩,⟨(R Z2237 u99 99),Z6006,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6810,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z599,Z4910,Z7539,Z599⟩,⟨Z1500,(R Z5520 u127 127),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6202,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3422,Z6930,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,Z7100,(R u1 Z102 1)⟩,⟨(R Z960 u20 20),Z5060,Z7800,(R Z960 u20 20)⟩,⟨Z1834,(R Z5678 u126 126),Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R Z6478 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4146,Z7250,(R u8 Z357 8)⟩,⟨Z1194,(R Z5181 u126 126),Z1194,Z1194⟩,⟨(R u109 Z2115 109),(R Z5812 u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2859,Z6738,Z2859,Z2859⟩⟩,⟨⟨Z539,(R Z4506 u126 126),(R (R Z7431 u80 80) u88 88),Z539⟩,⟨Z1408,Z5420,Z1408,Z1408⟩,⟨(R u60 Z2258 60),Z6052,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6836,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4936 u127 127),Z7592,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6252,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,Z6952,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z194,Z3765,Z7135,Z194⟩,⟨(R u84 Z1029 84),(R Z5101 u127 127),Z7830,(R u84 Z1029 84)⟩,⟨Z1946,(R Z5703 u126 126),Z1946,Z1946⟩,⟨(R u113 Z2726 113),Z6544,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z373 8),Z4210,(R Z7300 u80 80),(R u8 Z373 8)⟩,⟨(R u29 Z1255 29),Z5229,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2160,(R Z5855 u126 126),Z2160,Z2160⟩,⟨(R u113 Z2934 113),Z6758,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z561,(R Z4556 u100 100),(R Z7462 u80 80),Z561⟩,⟨(R u84 Z1441 84),Z5449,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2304 45),Z6084,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6866,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z745,Z4974,(R Z7649 u88 88),Z745⟩,⟨(R u93 Z1593 93),(R Z5580 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z6310 u80 80),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3528,(R Z6979 u88 88),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3540,Z6990,(R u65 Z19 65)⟩,⟨Z767,Z4980,(R Z7665 u88 88),Z767⟩,⟨(R u64 Z1626 64),Z5593,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2510 113),(R Z6326 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,Z7154,(R u65 Z227 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5111,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1956,(R Z5713 u100 100),Z1956,Z1956⟩,⟨Z2750,Z6554,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z408 1),(R Z4252 u127 127),(R Z7308 u88 88),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),Z5236,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R Z5864 u126 126),Z2171,Z2171⟩,⟨(R u60 Z2962 60),(R Z6764 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z566,(R (R Z4584 u100 100) u126 126),(R Z7469 u80 80),Z566⟩,⟨(R u84 Z1450 84),Z5457,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2315 109),Z6102,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6875,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,Z7029,(R u1 Z36 1)⟩,⟨(R u8 Z791 8),(R (R Z5013 u100 100) u103 103),Z7705,(R u8 Z791 8)⟩,⟨(R Z1736 u33 33),(R (R Z5630 u103 103) u126 126),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3875,(R Z7189 u80 80),Z293⟩,⟨Z1107,(R Z5136 u126 126),Z1107,Z1107⟩,⟨(R u35 Z1983 35),(R Z5745 u126 126),(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R Z2786 u126 126),Z6648,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z489,(R Z4366 u127 127),Z7375,Z489⟩,⟨Z1353,Z5263,Z1353,Z1353⟩,⟨(R u35 Z2204 35),Z5978,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3045,(R Z6791 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z582,(R Z4702 u126 126),(R Z7504 u88 88),Z582⟩,⟨(R u93 Z1489 93),(R Z5492 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6156,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3660,(R Z7072 u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z920 84),(R Z5041 u127 127),Z7749,(R u84 Z920 84)⟩,⟨(R u35 Z1821 35),Z5657,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2575,Z6444,Z2575,Z2575⟩⟩,⟨⟨Z340,Z4080,(R Z7231 u88 88),Z340⟩,⟨Z1149,Z5158,Z1149,Z1149⟩,⟨(R u8 Z2048 8),(R (R Z5782 u100 100) u127 127),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2841,(R Z6719 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z512,Z4434,(R Z7412 u80 80),Z512⟩,⟨Z1381,(R (R Z5291 u103 103) u127 127),Z1381,Z1381⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨(R u60 Z3062 60),(R Z6821 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z607,(R Z4919 u126 126),Z7546,Z607⟩,⟨(R u29 Z1505 29),Z5528,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),Z6218,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3437,(R Z6936 u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R Z7111 u88 88),(R u65 Z117 65)⟩,⟨(R u84 Z970 84),Z5068,Z7810,(R u84 Z970 84)⟩,⟨(R u45 Z1886 45),(R Z5683 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2628,Z6494,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z362 8),Z4168,Z7273,(R u8 Z362 8)⟩,⟨(R Z1199 u88 88),(R Z5189 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2133,(R (R Z5822 u103 103) u127 127),Z2133,Z2133⟩,⟨Z2878,Z6745,Z2878,Z2878⟩⟩,⟨⟨Z546,(R Z4524 u103 103),(R Z7438 u80 80),Z546⟩,⟨Z1413,Z5427,Z1413,Z1413⟩,⟨Z2269,Z6058,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6843,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z693,Z4957,Z7615,Z693⟩,⟨(R u29 Z1564 29),(R Z5559 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2457,Z6274,Z2457,Z2457⟩,⟨Z3491,Z6960,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z6999,(R u65 Z23 65)⟩,⟨(R Z774 u80 80),(R Z4990 u127 127),(R Z7670 u88 88),(R Z774 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5603,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),(R Z6340 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3813,Z7165,Z247⟩,⟨Z1042,(R Z5117 u100 100),Z1042,Z1042⟩,⟨Z1962,Z5718,Z1962,Z1962⟩,⟨Z2758,Z6604,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R Z7337 u88 88),(R u65 Z446 65)⟩,⟨Z1307,(R Z5246 u127 127),Z1307,Z1307⟩,⟨Z2177,(R Z5907 u88 88),Z2177,Z2177⟩,⟨(R (R Z2994 u124 124) u126 126),Z6774,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z570,(R Z4620 u127 127),(R Z7476 u80 80),Z570⟩,⟨(R Z1462 u124 124),(R Z5464 u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2319 109),Z6114,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R Z6886 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,Z7048,(R u1 Z40 1)⟩,⟨(R u8 Z797 8),(R (R Z5019 u100 100) u126 126),Z7714,(R u8 Z797 8)⟩,⟨(R Z1760 u100 100),(R Z5637 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2532 49),(R Z6404 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3881,(R Z7194 u80 80),(R Z297 u72 72)⟩,⟨Z1119,(R Z5140 u103 103),Z1119,Z1119⟩,⟨(R u35 Z1996 35),(R (R Z5752 u126 126) u127 127),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2797,Z6664,Z2797,Z2797⟩⟩,⟨⟨Z497,(R Z4384 u100 100),Z7386,Z497⟩,⟨Z1357,(R (R Z5269 u100 100) u103 103),Z1357,Z1357⟩,⟨Z2212,Z5986,Z2212,Z2212⟩,⟨(R Z3049 u124 124),Z6796,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z586,(R Z4714 u126 126),(R Z7510 u88 88),Z586⟩,⟨(R u93 Z1493 93),(R Z5502 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R Z6174 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3393,Z6912,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z87,Z3675,(R Z7077 u80 80),Z87⟩,⟨(R u84 Z925 84),(R Z5049 u126 126),Z7754,(R u84 Z925 84)⟩,⟨(R u35 Z1825 35),(R Z5666 u100 100),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u49 (R u35 Z2587 35) 49),(R Z6456 u88 88),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4118 u127 127),(R Z7235 u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1158,(R Z5168 u103 103),Z1158,Z1158⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5794 u103 103) u126 126),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2847,Z6724,Z2847,Z2847⟩⟩,⟨⟨Z519,Z4456,(R Z7421 u80 80),Z519⟩,⟨Z1392,(R Z5301 u126 126),Z1392,Z1392⟩,⟨Z2249,Z6024,Z2249,Z2249⟩,⟨(R u60 Z3066 60),(R Z6825 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4926,Z7559,(R Z617 u80 80)⟩,⟨(R u29 Z1509 29),Z5533,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z6228,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3455,(R Z6941 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3739,(R Z7115 u88 88),(R Z139 u99 99)⟩,⟨Z988,Z5088,Z7819,Z988⟩,⟨Z1924,(R Z5691 u126 126),Z1924,Z1924⟩,⟨(R u84 Z2667 84),Z6512,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4186 u127 127),Z7285,(R u8 Z366 8)⟩,⟨(R u8 Z1209 8),Z5213,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2150,(R (R Z5833 u103 103) u126 126),Z2150,Z2150⟩,⟨(R (R Z2891 u88 88) u128 128),Z6750,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z551,Z4534,(R Z7445 u80 80),Z551⟩,⟨(R u60 Z1420 60),Z5436,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6070,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u64 Z3216 64),Z6857,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4964 u126 126),(R Z7636 u88 88),(R Z718 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5564 u103 103) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2483 u80 80),Z6286,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3498,Z6966,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7016,(R u65 Z27 65)⟩,⟨Z780,(R Z5000 u126 126),(R Z7679 u88 88),Z780⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5615 u100 100) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6344 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3825,(R Z7176 u88 88),(R u8 Z263 8)⟩,⟨(R u93 Z1077 93),(R Z5125 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1966,(R Z5728 u103 103),Z1966,Z1966⟩,⟨Z2773,Z6614,Z2773,Z2773⟩⟩,⟨⟨Z460,Z4334,Z7346,Z460⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨Z2184,Z5960,Z2184,Z2184⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6782 u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z574,(R (R Z4648 u103 103) u127 127),(R Z7484 u80 80),Z574⟩,⟨(R u29 Z1474 29),(R (R Z5472 u100 100) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6126,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,Z6890,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z7063,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5027 u126 126),Z7725,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u35 Z1770 35),(R Z5646 u127 127),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 Z2552 113),Z6418,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4050,(R Z7199 u80 80),(R u8 Z303 8)⟩,⟨Z1140,(R Z5146 u126 126),Z1140,Z1140⟩,⟨Z2032,(R (R (R Z5766 u100 100) u103 103) u126 126),Z2032,Z2032⟩,⟨Z2817,Z6678,Z2817,Z2817⟩⟩,⟨⟨Z503,Z4408,(R (R Z7399 u80 80) u88 88),Z503⟩,⟨Z1362,Z5281,Z1362,Z1362⟩,⟨Z2225,Z5998,Z2225,Z2225⟩,⟨(R u60 Z3054 60),Z6803,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z593,(R (R Z4732 u126 126) u127 127),Z7523,Z593⟩,⟨(R u93 Z1497 93),Z5510,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6192,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3410,Z6922,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3682,(R Z7083 u88 88),(R u35 (R u1 Z92 1) 35)⟩,⟨Z936,(R (R Z5056 u126 126) u127 127),Z7763,Z936⟩,⟨Z1830,(R Z5672 u103 103),Z1830,Z1830⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z6470 u88 88),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4134,Z7243,(R u8 Z354 8)⟩,⟨Z1172,Z5174,Z1172,Z1172⟩,⟨(R u45 Z2084 45),(R Z5805 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2854 64),Z6729,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z533,(R Z4476 u100 100),(R (R Z7428 u80 80) u88 88),Z533⟩,⟨Z1402,(R Z5308 u126 126),Z1402,Z1402⟩,⟨(R u60 Z2254 60),(R Z6044 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6832,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4932,Z7581,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1529 93),Z5538,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z6244,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3462,(R Z6947 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3759,Z7130,(R u84 Z175 84)⟩,⟨(R u84 Z1023 84),Z5093,Z7824,(R u84 Z1023 84)⟩,⟨Z1940,(R Z5697 u127 127),Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6528,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z370 8),Z4198,(R Z7296 u80 80),(R u8 Z370 8)⟩,⟨(R u8 Z1221 8),Z5224,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2156,(R Z5848 u126 126),Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z6754,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,(R Z4548 u126 126),(R Z7450 u80 80),Z557⟩,⟨(R u60 Z1432 60),(R Z5441 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2299 45),Z6080,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3267 64),Z6861,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z722,(R Z4969 u100 100),(R Z7645 u88 88),Z722⟩,⟨(R u93 Z1582 93),(R Z5575 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6302 u80 80) u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3505,(R Z6975 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3585,Z7022,(R u65 Z31 65)⟩,⟨(R u8 Z786 8),Z5007,Z7689,(R u8 Z786 8)⟩,⟨Z1723,Z5621,Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z6362,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z283,Z3854,Z7181,Z283⟩,⟨Z1095,(R Z5130 u103 103),Z1095,Z1095⟩,⟨Z1971,(R Z5736 u126 126),Z1971,Z1971⟩,⟨(R Z2782 u126 126),Z6634,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z478,Z4350,Z7356,Z478⟩,⟨Z1341,(R Z5258 u100 100),Z1341,Z1341⟩,⟨Z2188,(R Z5970 u80 80),Z2188,Z2188⟩,⟨(R u60 Z3009 60),(R Z6787 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z578,(R Z4686 u126 126),Z7493,Z578⟩,⟨(R u93 Z1485 93),(R Z5480 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6146,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R Z7068 u80 80),(R u65 Z64 65)⟩,⟨Z883,(R (R Z5034 u103 103) u126 126),Z7743,Z883⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5653 u100 100),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z314,Z4066,Z7210,Z314⟩,⟨(R Z1145 u88 88),(R Z5150 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u8 Z2039 8),(R (R Z5773 u100 100) u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6704,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z508,(R Z4420 u127 127),(R Z7406 u80 80),Z508⟩,⟨Z1374,(R Z5286 u103 103),Z1374,Z1374⟩,⟨Z2238,Z6008,Z2238,Z2238⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6813,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z600,(R Z4911 u100 100),Z7540,Z600⟩,⟨(R u29 Z1501 29),Z5521,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6208,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3427,(R Z6932 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3710,Z7105,(R u35 (R u1 Z103 1) 35)⟩,⟨Z962,Z5062,Z7803,Z962⟩,⟨Z1844,(R Z5679 u127 127),Z1844,Z1844⟩,⟨(R u113 Z2612 113),(R Z6482 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z358 8),Z4148,Z7251,(R u8 Z358 8)⟩,⟨(R Z1195 u88 88),(R Z5182 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5813 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2863,Z6740,Z2863,Z2863⟩⟩,⟨⟨Z541,(R Z4510 u127 127),(R (R Z7432 u80 80) u88 88),Z541⟩,⟨Z1409,Z5422,Z1409,Z1409⟩,⟨(R u60 Z2259 60),(R Z6053 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6837,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4952,Z7594,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R Z5547 u100 100),Z1553,Z1553⟩,⟨Z2435,Z6256,Z2435,Z2435⟩,⟨Z3467,Z6953,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3767,Z7148,(R u1 Z195 1)⟩,⟨(R u84 Z1030 84),Z5103,Z7835,(R u84 Z1030 84)⟩,⟨Z1948,(R Z5704 u127 127),Z1948,Z1948⟩,⟨Z2731,Z6546,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z375 8),(R Z4224 u103 103),(R Z7301 u80 80),(R u8 Z375 8)⟩,⟨(R u29 Z1267 29),Z5230,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2162,(R Z5856 u127 127),Z2162,Z2162⟩,⟨Z2942,Z6759,Z2942,Z2942⟩⟩,⟨⟨Z562,(R (R Z4558 u100 100) u103 103),(R Z7464 u80 80),Z562⟩,⟨Z1442,(R Z5453 u127 127),Z1442,Z1442⟩,⟨(R u45 Z2306 45),Z6086,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6867,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z746,Z4975,(R Z7650 u88 88),Z746⟩,⟨Z1606,(R Z5583 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z6312 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,(R Z6980 u88 88),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3542,Z6994,(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R Z4981 u100 100),(R Z7667 u88 88),(R Z771 u80 80)⟩,⟨Z1627,(R Z5596 u126 126),Z1627,Z1627⟩,⟨(R u113 Z2511 113),(R Z6328 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,Z7156,(R u65 Z232 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5114 u127 127),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1957,(R (R Z5715 u100 100) u126 126),Z1957,Z1957⟩,⟨Z2754,Z6558,Z2754,Z2754⟩⟩,⟨⟨Z429,Z4314,Z7312,Z429⟩,⟨(R u93 Z1293 93),Z5240,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2174,(R Z5865 u127 127),Z2174,Z2174⟩,⟨Z2965,Z6766,Z2965,Z2965⟩⟩,⟨⟨Z567,(R (R Z4588 u100 100) u127 127),(R Z7471 u80 80),Z567⟩,⟨Z1451,Z5460,Z1451,Z1451⟩,⟨(R u109 Z2316 109),Z6106,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3278 64),Z6876,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,Z7034,(R u1 Z37 1)⟩,⟨(R u8 Z792 8),(R Z5014 u100 100),Z7706,(R u8 Z792 8)⟩,⟨(R Z1737 u33 33),(R (R Z5631 u103 103) u127 127),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3876,(R (R Z7190 u80 80) u88 88),(R Z294 u72 72)⟩,⟨Z1108,(R Z5137 u127 127),Z1108,Z1108⟩,⟨(R u35 Z1984 35),(R Z5746 u127 127),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2787,Z6654,Z2787,Z2787⟩⟩,⟨⟨Z491,(R Z4368 u127 127),Z7377,Z491⟩,⟨Z1354,Z5264,Z1354,Z1354⟩,⟨Z2205,Z5980,Z2205,Z2205⟩,⟨(R (R Z3046 u124 124) u127 127),Z6793,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z583,(R Z4704 u126 126),(R Z7505 u88 88),Z583⟩,⟨(R u93 Z1490 93),(R Z5497 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6164,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,(R Z6902 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R Z7074 u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z921 84),(R Z5045 u126 126),Z7750,(R u84 Z921 84)⟩,⟨(R u35 Z1822 35),Z5658,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u49 Z2576 49),(R Z6450 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,(R Z4084 u100 100),(R Z7232 u88 88),Z343⟩,⟨Z1151,Z5161,Z1151,Z1151⟩,⟨(R u8 Z2049 8),(R (R Z5784 u100 100) u126 126),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u64 Z2842 64),Z6720,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z516,Z4442,(R Z7413 u80 80),Z516⟩,⟨Z1383,(R Z5296 u126 126),Z1383,Z1383⟩,⟨(R u60 Z2245 60),Z6018,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6822 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z611,(R Z4920 u127 127),Z7547,Z611⟩,⟨(R u29 Z1506 29),(R Z5530 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6220,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3451,(R Z6938 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R Z7112 u88 88),(R u65 Z125 65)⟩,⟨Z979,Z5069,Z7813,Z979⟩,⟨(R u109 Z1906 109),(R (R Z5685 u103 103) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2645 60),Z6496,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z363 8),Z4170,Z7275,(R u8 Z363 8)⟩,⟨Z1200,(R (R Z5192 u126 126) u127 127),Z1200,Z1200⟩,⟨Z2136,(R (R Z5826 u103 103) u126 126),Z2136,Z2136⟩,⟨(R (R Z2888 u88 88) u128 128),Z6746,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z547,Z4526,(R Z7439 u80 80),Z547⟩,⟨Z1414,(R Z5429 u126 126),Z1414,Z1414⟩,⟨Z2275,Z6060,Z2275,Z2275⟩,⟨(R u64 Z3169 64),Z6845,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z694,(R Z4958 u103 103),Z7625,Z694⟩,⟨(R u29 Z1565 29),(R Z5560 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2466,Z6278,Z2466,Z2466⟩,⟨Z3493,Z6961,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,Z7011,(R u65 Z24 65)⟩,⟨Z776,Z4991,(R Z7671 u88 88),Z776⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5606 u126 126),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6341 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3820,Z7168,(R u8 Z249 8)⟩,⟨(R u29 Z1044 29),Z5118,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1963,(R Z5723 u126 126),Z1963,Z1963⟩,⟨Z2760,Z6606,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z447 65),Z4328,(R Z7338 u88 88),(R u65 Z447 65)⟩,⟨Z1321,Z5247,Z1321,Z1321⟩,⟨Z2178,Z5935,Z2178,Z2178⟩,⟨(R (R Z2995 u124 124) u126 126),Z6777,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z571,(R Z4636 u103 103),(R Z7477 u80 80),Z571⟩,⟨(R u29 Z1468 29),(R (R Z5465 u100 100) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),Z6118,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z7053 u80 80),(R u1 Z41 1)⟩,⟨Z800,(R (R Z5020 u100 100) u127 127),Z7715,Z800⟩,⟨(R Z1761 u100 100),(R Z5641 u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2549 113),Z6408,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3884,(R Z7195 u80 80),Z298⟩,⟨Z1128,Z5141,Z1128,Z1128⟩,⟨Z2001,(R (R Z5759 u100 100) u126 126),Z2001,Z2001⟩,⟨Z2807,Z6668,Z2807,Z2807⟩⟩,⟨⟨Z498,Z4388,Z7390,Z498⟩,⟨Z1358,(R (R Z5275 u100 100) u126 126),Z1358,Z1358⟩,⟨Z2218,Z5988,Z2218,Z2218⟩,⟨(R (R Z3050 u124 124) u127 127),Z6798,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z588,(R Z4716 u126 126),Z7514,Z588⟩,⟨(R u93 Z1494 93),(R Z5504 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z6180,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3395,Z6914,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7078 u80 80),Z88⟩,⟨Z926,(R Z5050 u127 127),Z7756,Z926⟩,⟨(R u35 Z1826 35),(R Z5668 u100 100),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u49 Z2588 49),(R Z6462 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4124,Z7238,(R (R Z350 u72 72) u103 103)⟩,⟨Z1167,(R (R Z5170 u103 103) u126 126),Z1167,Z1167⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5795 u103 103) u127 127),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2849 64),Z6725,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z522,(R Z4462 u126 126),(R (R Z7424 u80 80) u88 88),Z522⟩,⟨Z1394,(R Z5302 u127 127),Z1394,Z1394⟩,⟨(R u60 Z2250 60),Z6030,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3067 60),(R Z6826 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z618,(R Z4927 u100 100),(R Z7571 u88 88),Z618⟩,⟨(R u29 Z1510 29),(R Z5534 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R Z6234 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3456,(R Z6943 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3741,(R Z7116 u88 88),Z141⟩,⟨(R u84 Z1017 84),Z5090,Z7820,(R u84 Z1017 84)⟩,⟨Z1931,Z5693,Z1931,Z1931⟩,⟨(R (R Z2675 u100 100) u124 124),Z6516,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z367 8),(R Z4188 u127 127),Z7290,(R u8 Z367 8)⟩,⟨(R u8 Z1211 8),Z5218,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2151,(R (R Z5834 u103 103) u127 127),Z2151,Z2151⟩,⟨(R (R Z2892 u88 88) u128 128),Z6751,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z554,Z4536,(R Z7446 u80 80),Z554⟩,⟨(R u60 Z1423 60),Z5437,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6074,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3237,Z6858,Z3237,Z3237⟩⟩,⟨⟨(R Z719 u80 80),(R Z4965 u127 127),(R Z7638 u88 88),(R Z719 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5565 u103 103) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6288,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3500,(R Z6971 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,Z7017,(R u65 Z28 65)⟩,⟨(R u8 Z782 8),(R Z5001 u127 127),(R Z7680 u88 88),(R u8 Z782 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5616 u100 100) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6350,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3830,Z7177,Z267⟩,⟨(R u93 Z1082 93),(R Z5126 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,(R (R Z5730 u103 103) u126 126),Z1967,Z1967⟩,⟨Z2776,Z6620,Z2776,Z2776⟩⟩,⟨⟨Z471,Z4336,Z7351,Z471⟩,⟨Z1328,Z5254,Z1328,Z1328⟩,⟨Z2185,Z5962,Z2185,Z2185⟩,⟨Z2999,(R Z6783 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z575,(R Z4666 u126 126),(R Z7486 u80 80),Z575⟩,⟨(R u29 Z1477 29),(R Z5473 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6128,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,Z6891,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z7064,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5028 u127 127),Z7730,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u35 Z1772 35),(R Z5648 u126 126),(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4052,(R Z7200 u80 80),(R u8 Z308 8)⟩,⟨(R Z1142 u88 88),(R Z5147 u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2033,(R (R (R Z5767 u100 100) u103 103) u127 127),Z2033,Z2033⟩,⟨Z2820,Z6696,Z2820,Z2820⟩⟩,⟨⟨Z504,(R Z4414 u126 126),(R Z7400 u80 80),Z504⟩,⟨Z1368,(R Z5283 u126 126),Z1368,Z1368⟩,⟨Z2231,Z6002,Z2231,Z2231⟩,⟨(R u60 Z3055 60),Z6804,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z594,Z4904,Z7524,Z594⟩,⟨(R u93 Z1498 93),Z5515,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z6194,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3413,Z6926,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z7087,(R u1 Z100 1)⟩,⟨(R Z957 u20 20),Z5058,Z7797,(R Z957 u20 20)⟩,⟨Z1831,Z5673,Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R Z6472 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z355 8),Z4136,Z7245,(R u8 Z355 8)⟩,⟨Z1190,(R Z5176 u126 126),Z1190,Z1190⟩,⟨(R u45 Z2090 45),(R Z5806 u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2855 64),(R Z6733 u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z534,Z4492,(R (R Z7429 u80 80) u88 88),Z534⟩,⟨Z1406,(R Z5309 u127 127),Z1406,Z1406⟩,⟨(R u60 Z2256 60),Z6046,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6834,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4933,Z7589,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5540 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z6246 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,Z6948,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3762,Z7131,(R u84 Z181 84)⟩,⟨(R u84 Z1024 84),Z5098,Z7825,(R u84 Z1024 84)⟩,⟨Z1942,(R Z5700 u126 126),Z1942,Z1942⟩,⟨(R u113 Z2719 113),Z6538,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z371 8),Z4200,(R Z7297 u80 80),(R u8 Z371 8)⟩,⟨(R Z1223 u20 20),(R Z5227 u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2158,(R Z5849 u127 127),Z2158,Z2158⟩,⟨(R u113 Z2927 113),Z6756,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z559,(R Z4550 u127 127),(R Z7451 u80 80),Z559⟩,⟨(R Z1434 u20 20),Z5445,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2302 45),Z6081,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3268 64),Z6863,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z724,Z4970,(R Z7646 u88 88),Z724⟩,⟨(R u93 Z1590 93),(R Z5576 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),(R (R Z6303 u80 80) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3506,(R Z6976 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,Z7025,(R u65 Z32 65)⟩,⟨(R u8 Z788 8),Z5008,Z7690,(R u8 Z788 8)⟩,⟨Z1729,(R Z5623 u126 126),Z1729,Z1729⟩,⟨(R u49 Z2524 49),Z6369,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3861,Z7182,Z290⟩,⟨Z1096,Z5131,Z1096,Z1096⟩,⟨Z1972,(R Z5737 u127 127),Z1972,Z1972⟩,⟨Z2783,Z6636,Z2783,Z2783⟩⟩,⟨⟨Z483,Z4356,Z7360,Z483⟩,⟨Z1348,Z5259,Z1348,Z1348⟩,⟨Z2189,(R Z5972 u80 80),Z2189,Z2189⟩,⟨Z3015,(R Z6788 u80 80),Z3015,Z3015⟩⟩,⟨⟨Z579,(R Z4688 u126 126),Z7494,Z579⟩,⟨(R u93 Z1486 93),(R Z5483 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6148,Z2329,Z2329⟩,⟨Z3339,Z6896,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R Z7069 u80 80),(R u65 Z65 65)⟩,⟨(R Z905 u20 20),(R (R Z5035 u103 103) u127 127),Z7744,(R Z905 u20 20)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5654,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2557 113),Z6434,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z315,Z4070,Z7222,Z315⟩,⟨Z1146,(R (R Z5155 u100 100) u126 126),Z1146,Z1146⟩,⟨(R u8 Z2040 8),(R (R Z5777 u100 100) u126 126),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6713,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z509,Z4422,(R Z7408 u80 80),Z509⟩,⟨Z1376,(R Z5287 u103 103),Z1376,Z1376⟩,⟨(R Z2239 u99 99),Z6010,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6815,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z601,Z4912,Z7542,Z601⟩,⟨(R u29 Z1502 29),Z5523,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6210,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3432,(R Z6933 u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3715,(R Z7107 u88 88),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u84 Z967 84),Z5064,Z7805,(R u84 Z967 84)⟩,⟨Z1871,(R Z5680 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2614 113),(R Z6484 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4152 u100 100),Z7266,(R u8 Z359 8)⟩,⟨(R Z1196 u88 88),(R Z5185 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5816 u126 126) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z6741,Z2867,Z2867⟩⟩,⟨⟨Z543,(R Z4512 u127 127),(R Z7434 u80 80),Z543⟩,⟨Z1410,(R Z5423 u103 103),Z1410,Z1410⟩,⟨(R u60 Z2261 60),(R Z6054 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6840,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z671,Z4954,Z7612,Z671⟩,⟨(R u29 Z1555 29),(R (R Z5549 u100 100) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2449 64),Z6262,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3471,Z6954,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z218,Z3793,Z7149,Z218⟩,⟨(R u84 Z1031 84),Z5104,Z7840,(R u84 Z1031 84)⟩,⟨Z1951,(R (R Z5707 u126 126) u127 127),Z1951,Z1951⟩,⟨Z2734,Z6548,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z377 8),Z4240,(R Z7302 u80 80),(R u8 Z377 8)⟩,⟨(R u93 Z1281 93),Z5231,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2164,(R Z5858 u126 126),Z2164,Z2164⟩,⟨Z2946,Z6760,Z2946,Z2946⟩⟩,⟨⟨Z563,(R (R Z4560 u100 100) u103 103),(R Z7465 u80 80),Z563⟩,⟨(R u84 Z1444 84),(R Z5454 u100 100),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2312 45),Z6090,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3272 64),Z6869,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z747,(R Z4977 u126 126),(R Z7660 u88 88),Z747⟩,⟨Z1623,(R (R Z5586 u126 126) u127 127),Z1623,Z1623⟩,⟨(R u113 Z2507 113),(R Z6318 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3533,Z6982,Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30300 ok30300)
