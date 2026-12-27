import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s23588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 86441664369572614550798358) (lf 774711505353801756) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523358271) (lf 101165472088112) (lf 8523358271) (lf 8523358271)) (lf 1843421)) (node (node (lf 110512261111943) (lf 3211625) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168335525) (lf 94569275310124) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 8559955859918876213260) (lf 57729796874311) (lf 57729796874311)) (lf 15906676901)) (node (node (lf 5436088329) (lf 1008895937332641822) (lf 5436088329) (lf 5436088329)) (node (lf 4362477613) (lf 7527091336166825705524) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 972859988789952534) (lf 53331750395977) (lf 53331750395977)) (lf 16040960233)) (node (node (lf 6715326495144419672198) (lf 112158642372643) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 972862740790706184) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 1107976775717486630) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523620417))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6509830175) (lf 7379562406379015110684) (lf 6509830175) (lf 6509830175)) (node (lf 4362543153) (lf 972885282054144068) (lf 4362543153) (lf 4362543153)) (lf 1843423)) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 1008918477992099916) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 972854491231944716) (lf 110514274869385) (lf 110514274869385)) (lf 15638257863)) (node (node (lf 46732801155093) (lf 819749701120606252) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 7896125297933001785398) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 101158828245024) (lf 64327135043605) (lf 64327135043605)) (lf 16443662517)) (node (node (lf 18143619751945) (lf 7084252369413516525592) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973658265) (lf 85221547048972) (lf 101716973658265) (lf 101716973658265)) (node (lf 5973385241) (lf 1108015258624950320) (lf 5973385241) (lf 5973385241)) (lf 3358987))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 963862689837924382) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 666607513789169672) (lf 1728707) (lf 1728707)) (lf 843877)) (node (node (lf 918820095354028164) (lf 89620399243288) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 90673421238059478307651620) (lf 819749698637578284) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 78068547059726) (lf 15772262603) (lf 15772262603)) (lf 16040960235)) (node (node (lf 117108525670533) (lf 963865988708352046) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 954868682575216704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 1044942872669356064) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 135805122822326)) (node (node (lf 119309428007061) (lf 6641611576436974796824) (lf 119309428007061) (lf 119309428007061)) (node (lf 94905178124558540946620442) (lf 85222083919892) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 977398781112287384) (lf 8560262136579375169606) (lf 977398781112287384) (lf 977398781112287384)) (lf 3391773))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 8265006123018195828766) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 7969876220142187741192) (lf 1630279) (lf 1630279)) (lf 8929278100447367282850)) (node (node (lf 2214715405) (lf 1008892084880957468) (lf 2214715405) (lf 2214715405)) (node (lf 61026184060943) (lf 7084369475098456277038) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629901) (lf 738671705165398036) (lf 130306960629901) (lf 130306960629901)) (lf 1941709)) (node (node (lf 84023517546408279848181766) (lf 1008906378532118582) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407757334) (lf 963886876946251860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 747687703466000420) (lf 119311441748167) (lf 119311441748167)) (lf 860249)) (node (node (lf 85835946946058649289785356) (lf 7822320290746845429784) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094074909) (lf 10402529312) (lf 4094074909) (lf 4094074909)) (lf 1827027) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 999886538786652302) (lf 92369446748188) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 10402529328) (lf 4228243487) (lf 4228243487)) (lf 14832803997)) (node (node (lf 110512261243017) (lf 3244399) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 900818892795478068) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 828739301008474124) (lf 57729259986953) (lf 57729259986953)) (lf 1892455)) (node (node (lf 10035389090458612383756) (lf 86869874860062) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 3557187603) (lf 864790092957876276) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 9076545764274534137878) (lf 1728595) (lf 1728595)) (lf 1949932)) (node (node (lf 7896026205551489900678) (lf 1008922875703066708) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543157) (lf 1107970729612066824) (lf 4362543157) (lf 4362543157)) (node (lf 5973401685) (lf 101160438923312) (lf 5973401685) (lf 5973401685)) (lf 3293443))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 53328528777241) (lf 864776898818342940) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624304824) (lf 118757658394704) (lf 106115624304824) (lf 106115624304824)) (lf 1826975)) (node (node (lf 42333143932939) (lf 878288798956634136) (lf 42333143932939) (lf 42333143932939)) (node (lf 15772000427) (lf 1008923975550238806) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 972854491232206860) (lf 128107668906181) (lf 128107668906181)) (lf 16040911015)) (node (node (lf 86321931657363) (lf 963864889196724268) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864357) (lf 954863185017077814) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 135247849455648) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1103514964915290292)) (node (node (lf 48932092846089) (lf 702645113209454616) (lf 48932092846089) (lf 48932092846089)) (node (lf 833265998702641304) (lf 1107962482066153484) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973286937) (lf 972878680488017976) (lf 5973286937) (lf 5973286937)) (lf 3490065))) (node (node (node (lf 7231862348606289805445) (lf 3440973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773132750418740527108) (lf 774706005782396958) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412128261) (lf 891787497707929608) (lf 46734412128261) (lf 46734412128261)) (lf 1892581)) (node (node (lf 918828892453707908) (lf 878288799225069596) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130303739125901) (lf 900814491930394668) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1044913185855111182) (lf 1679437) (lf 1679437)) (lf 1941613)) (node (node (lf 7822230220957885309074) (lf 95668451393582) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 8265060189303468556360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1044943972181000224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974953)) (node (node (lf 972878684850667668) (lf 6715425574329711493144) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548443) (lf 85222218137622) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1108004263508508752) (lf 761939) (lf 761939)) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3440987) (lf 11208351879) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 8265060166213724373022) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 8560181037701221892104) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7047258149)) (node (node (lf 3288457225) (lf 107212853723164) (lf 3288457225) (lf 3288457225)) (node (lf 96218744414351) (lf 7527136368864564609070) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 81369229426708) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 15906480301)) (node (node (lf 87421443301511) (lf 954868679756505152) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669463) (lf 698136016694919176) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 7305793448880598712356) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 85837127663780156267462668) (lf 7896161310237346398232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 135250333057056) (lf 12953559197) (lf 12953559197)) (lf 1728667) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 18144022470681) (lf 774704906270769180) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575599) (lf 134150821412912) (lf 12953575599) (lf 12953575599)) (lf 1826911)) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 963870387090407478) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 972854491231813644) (lf 57730333745221) (lf 57730333745221)) (lf 7047274535)) (node (node (lf 1543675923) (lf 100066833752118) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 8265096207105371308084) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 9076770944255903072278) (lf 14430150867) (lf 14430150867)) (lf 16443662547)) (node (node (lf 13745439023113) (lf 116556688949315) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 85221546655756) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348761) (lf 891820483057057840) (lf 53332287348761) (lf 53332287348761)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 4362346521) (lf 8265060165114212745244) (lf 4362346521) (lf 4362346521)) (node (lf 12953551032) (lf 630578716770140168) (lf 12953551032) (lf 12953551032)) (lf 6510321745)) (node (node (lf 42334217805837) (lf 819744752580083736) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 783720901618548780) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 9076842996352382992396) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1621353597059760200)) (node (node (lf 117108525670547) (lf 94568939765804) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 7822320312737077985344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 972878680487821344) (lf 134704470319301) (lf 134704470319301)) (lf 7986667575)) (node (node (lf 84122774184073) (lf 8264852997332330070040) (lf 84122774184073) (lf 84122774184073)) (node (lf 499739) (lf 882790748645785614) (lf 499739) (lf 499739)) (node (lf 123709622509721) (lf 9076689904751377694788) (lf 123709622509721) (lf 123709622509721)) (lf 3211543))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 99517413531813) (lf 8264952079822667284510) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 738665111048454152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1876131)) (node (node (lf 10671480971) (lf 810737553593761820) (lf 10671480971) (lf 10671480971)) (node (lf 1062952877763674276) (lf 8265096202707324796972) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 738668409583337486) (lf 59928551661581) (lf 59928551661581)) (lf 1639370194458083372)) (node (node (lf 1237015) (lf 1008905283517022260) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 8265105225299742343240) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 135247849717792) (lf 48934106488855) (lf 48934106488855)) (lf 7986815033)) (node (node (lf 253979) (lf 8264952076524132401176) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 8254783520) (lf 1466539) (lf 1466539)) (lf 778267) (lf 3473695))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 127005338443943) (lf 954849990877544478) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503909063) (lf 639588115048153100) (lf 15503909063) (lf 15503909063)) (lf 7852564517)) (node (node (lf 5436219407) (lf 810737553727979550) (lf 5436219407) (lf 5436219407)) (node (lf 855780147877691534) (lf 8265060175009817395246) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14966907023) (lf 1107966880112705556) (lf 14966907023) (lf 14966907023)) (lf 1648378493627318318)) (node (node (lf 118207768879239) (lf 1008913531800387648) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 738675560167014408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 7969885242734605287460) (lf 118211661586583) (lf 118211661586583)) (lf 16376496316)) (node (node (lf 990878240020267148) (lf 963853891597418520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548469) (lf 90170356006948) (lf 1548469) (lf 1548469)) (lf 6510321749) (lf 3440941)))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 2214846489) (lf 810733703289798684) (lf 2214846489) (lf 2214846489)) (node (lf 12819226783) (lf 1107986671322202139) (lf 12819226783) (lf 12819226783)) (lf 8523604055)) (node (node (lf 80396297311661228071944203) (lf 3416479) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1044928033423917192) (lf 105564391587904) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852041) (lf 1107962482066194444) (lf 48933703852041) (lf 48933703852041)) (lf 7986798631)) (node (node (lf 7748434236364146507923) (lf 123158389915744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 7896071254737473241142) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 972867685371379744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16309182643)) (node (node (lf 31338296188951) (lf 123153758814275) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288719513) (lf 76974068727820) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 135247849717808) (lf 6510288981) (lf 6510288981)) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3162439) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 963856090620674076) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9076428662987640897544) (lf 680003) (lf 680003)) (lf 123709958095064)) (node (node (lf 112710479093893) (lf 954852741401444376) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926672416805) (lf 810742499382820908) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296242312) (lf 675618012652552206) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15638241449)) (node (node (lf 99516071190661) (lf 819750800632234030) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 8265060184905422045248) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 1107986671322202144) (lf 134704738771093) (lf 134704738771093)) (lf 135805928259798)) (node (node (lf 119307280507017) (lf 1008898685709058072) (lf 119307280507017) (lf 119307280507017)) (node (lf 1007679) (lf 738671711003901972) (lf 1007679) (lf 1007679)) (node (lf 123709622395033) (lf 8781623064364780814404) (lf 123709622395033) (lf 123709622395033)) (lf 3408153))) (node (node (node (lf 2617434119) (lf 3359063) (lf 2617434119) (lf 2617434119)) (node (lf 99517413499013) (lf 819742002056183838) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 1107960283043069960) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1990891)) (node (node (lf 11745222791) (lf 900809546141335580) (lf 11745222791) (lf 11745222791)) (node (lf 1062952877763625100) (lf 1008900882987483180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 972855590743572494) (lf 112713566560397) (lf 112713566560397)) (lf 130307900154029)) (node (node (lf 47830836371463) (lf 98964502765620) (lf 47830836371463) (lf 47830836371463)) (node (lf 93694038668630720082395158) (lf 954875279644983372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 1099008059235991584) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 958521)) (node (node (lf 1269907) (lf 8264961083723387158552) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 107760394469408) (lf 4362575925) (lf 4362575925)) (lf 1827037) (lf 3195173))) (node (node (node (lf 4899151881) (lf 3514795) (lf 4899151881) (lf 4899151881)) (node (lf 8486322024707362447522) (lf 783720904437121068) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166964805) (lf 666609712812425228) (lf 48933166964805) (lf 48933166964805)) (lf 15638241477)) (node (node (lf 3288604685) (lf 900809546275553310) (lf 3288604685) (lf 3288604685)) (node (lf 1071961176664227982) (lf 963865986225324078) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130855441318030) (lf 747680004065984534) (lf 130855441318030) (lf 130855441318030)) (lf 1958119)) (node (node (lf 118209782145171) (lf 1008916280780783688) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 882780298318929928) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1071946878650286116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523800687)) (node (node (lf 1302559) (lf 7822131141761518780444) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 91269867372582) (lf 1564735) (lf 1564735)) (lf 6241820701) (lf 3408175))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798350) (lf 864783497901375516) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 101163324604464) (lf 4228309039) (lf 4228309039)) (lf 15101304989)) (node (node (lf 92919001325701) (lf 3195245) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 864786797241565230) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 738667307118886924) (lf 44535120453641) (lf 44535120453641)) (lf 16443547845)) (node (node (lf 5436219401) (lf 1008893184392585246) (lf 5436219401) (lf 5436219401)) (node (lf 1369129474381430828) (lf 8264961099116549947444) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436448841) (lf 1107967979624333334) (lf 5436448841) (lf 5436448841)) (lf 15973843176)) (node (node (lf 7895918115861830975622) (lf 112161125810252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543159) (lf 1044920334828765192) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 972868784883367974) (lf 1777753) (lf 1777753)) (lf 794689))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 53330676293663) (lf 7527136358968959959068) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362477601) (lf 1044942876092203076) (lf 4362477601) (lf 4362477601)) (lf 15101321375)) (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 3154485291) (lf 112161461354572) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 1107962482066325516) (lf 128107668906183) (lf 128107668906183)) (lf 15638257831)) (node (node (lf 46732801187861) (lf 864785697394393132) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 8265060179407863906358) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 107756703318048) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443547861)) (node (node (lf 31338296188949) (lf 7379400274593406222360) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115288604825) (lf 972862741059141644) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288969) (lf 882806687403638840) (lf 6510288969) (lf 6510288969)) (lf 3375377))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 1008898686111711262) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 74770012176392) (lf 1613893) (lf 1613893)) (lf 876645)) (node (node (lf 918828891447050372) (lf 83571339976728) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90673421184014633310388236) (lf 8265006130714777223212) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 828740400520101902) (lf 13758980235) (lf 13758980235)) (lf 15906726091)) (node (node (lf 117110136348821) (lf 1008901984982138926) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 8265105220901695832128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 1062957271447273504) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 974965)) (node (node (lf 119309428007049) (lf 7084333434206809341976) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564861) (lf 82471626735638) (lf 1564861) (lf 1564861)) (node (lf 1008925627905540248) (lf 1044953867785797712) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3440925))) (node (node (node (lf 11208302727) (lf 3178841) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 864777998329970718) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664485213765386246) (lf 8560172030501967134728) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1876069)) (node (node (lf 3288457229) (lf 1008913529384468508) (lf 3288457229) (lf 3288457229)) (node (lf 61026049777679) (lf 7896026214343152943150) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 81367081943060) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1941677)) (node (node (lf 87421443301523) (lf 1008913531129298998) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 1008922873220038740) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 828752495148138532) (lf 119311441748119) (lf 119311441748119)) (lf 860217)) (node (node (lf 85837127537679366701088780) (lf 8265042148516679974936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094009373) (lf 118753161642011) (lf 4094009373) (lf 4094009373)) (lf 1827019) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 999903581552459926) (lf 6641602571436743295004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 118757658394672) (lf 8523341871) (lf 8523341871)) (lf 1810637)) (node (node (lf 756688309476966532) (lf 3285391) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447402121) (lf 1008905283852566580) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852101) (lf 882782497342226444) (lf 48933703852101) (lf 48933703852101)) (lf 7449944167)) (node (node (lf 10035389090458612383752) (lf 94569275613228) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 7717953587) (lf 8265042163909842763828) (lf 7717953587) (lf 7717953587)) (node (lf 5839167571) (lf 828744798566744086) (lf 5839167571) (lf 5839167571)) (lf 1949928)) (node (node (lf 7896026205551422750854) (lf 1008922871206674499) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639449) (lf 698136016963354636) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603545) (lf 972878680487821360) (lf 48934106603545) (lf 48934106603545)) (lf 3326211))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 4362346525) (lf 8265042150715703230492) (lf 4362346525) (lf 4362346525)) (node (lf 106115624304824) (lf 127553751547984) (lf 106115624304824) (lf 106115624304824)) (lf 1843297)) (node (node (lf 3020136461) (lf 92369916723224) (lf 3020136461) (lf 3020136461)) (node (lf 11745452171) (lf 117659019493462) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 1107962482066587660) (lf 119310502109321) (lf 119310502109321)) (lf 16577781959)) (node (node (lf 99516071190675) (lf 1008900885470511148) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 8265105215404137693238) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 882806686598234144) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023543)) (node (node (lf 84628054252200188107210772) (lf 7084261376612771282968) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 864792845361676440) (lf 85221680873486) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 103971162662587912732344344) (lf 891820483728162884) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 10773348927599370608674) (lf 8264925058224903012382) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926090784102505085681668) (lf 74772159660040) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1925349)) (node (node (lf 1171471) (lf 92369916755996) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 8265060173910305767468) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 1062927584633028622) (lf 59928820162629) (lf 59928820162629)) (lf 1639370194860933196)) (node (node (lf 7822230218758660702340) (lf 107214061682734) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 918844283602698312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 1107994367903711264) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 974937)) (node (node (lf 972878684850667656) (lf 7084360455804573614104) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564851) (lf 90170355646496) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 1108015258624950352) (lf 1007709) (lf 1007709)) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3473755) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 918821193858514974) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430052551) (lf 972852292208951304) (lf 14430052551) (lf 14430052551)) (lf 7315693637)) (node (node (lf 5435940873) (lf 92369916772382) (lf 5435940873) (lf 5435940873)) (node (lf 131403384971431) (lf 8265006131814288850990) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097415308) (lf 972858889278324756) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1957999)) (node (node (lf 100615985504407) (lf 1008911876090232867) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 698139315229851656) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 882795692287361060) (lf 119311441649815) (lf 119311441649815)) (lf 16443613405)) (node (node (lf 103914386137229) (lf 8265096191712208519192) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581245) (lf 90170355744804) (lf 1581245) (lf 1581245)) (lf 1663131) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1335431) (lf 1335431)) (node (lf 2214846493) (lf 8264925057125391384604) (lf 2214846493) (lf 2214846493)) (node (lf 12953575583) (lf 135247849455643) (lf 12953575583) (lf 12953575583)) (lf 6510338135)) (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128105521160329) (lf 1008906383364194358) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 1044912086343483404) (lf 48933166948361) (lf 48933166948361)) (lf 7449927751)) (node (node (lf 10134659219) (lf 105564391891008) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8265105214304626065460) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 90163174998048) (lf 14295916691) (lf 14295916691)) (lf 16443662515)) (node (node (lf 31337759301653) (lf 1008923970718318659) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974313) (lf 76974068596748) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401673) (lf 972885277557686320) (lf 5973401673) (lf 5973401673)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3260741) (lf 4630814725) (lf 4630814725)) (node (lf 6509830169) (lf 918820094346887196) (lf 6509830169) (lf 6509830169)) (node (lf 565315) (lf 630578717843881992) (lf 565315) (lf 565315)) (lf 53332287299617)) (node (node (lf 95118293049483) (lf 864780748853870616) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941055131685) (lf 7527082324569524437036) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 666610812324053006) (lf 972888033719779464) (lf 972888033719779464)) (lf 15638257865)) (node (node (lf 86321931657349) (lf 94566456254508) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593222676) (lf 8265042170506912530496) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 1044936275599491104) (lf 117112149942421) (lf 117112149942421)) (lf 69826975031351)) (node (node (lf 101715094462613) (lf 711652312464211992) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007677) (lf 891797947900542990) (lf 1007677) (lf 1007677)) (node (lf 119311441666201) (lf 972885277557784644) (lf 119311441666201) (lf 119311441666201)) (lf 3277079))) (node (node (node (lf 4764803079) (lf 3424597) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552453) (lf 810734802801426462) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 828737101985349640) (lf 117111747322053) (lf 117111747322053)) (lf 1990887)) (node (node (lf 11745222795) (lf 819744752848519196) (lf 11745222795) (lf 11745222795)) (node (lf 1062944631225090188) (lf 954857687458938924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 747675606690611214) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941739)) (node (node (lf 30238650343447) (lf 1008905279020490804) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 963880279876485192) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1098997064119549984) (lf 65426915254295) (lf 65426915254295)) (lf 7986683961)) (node (node (lf 221195) (lf 810731504266543128) (lf 221195) (lf 221195)) (node (lf 1466523) (lf 101165472088096) (lf 1466523) (lf 1466523)) (lf 680011) (lf 3490079))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 100616656707719) (lf 8265105202209998159902) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 639588116121894924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 6778560549)) (node (node (lf 2214699017) (lf 819744752982736926) (lf 2214699017) (lf 2214699017)) (node (lf 1071961176664260774) (lf 918829989951537198) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040648847) (lf 738671708118220820) (lf 16040648847) (lf 16040648847)) (lf 1648386740300070958)) (node (node (lf 118209782161559) (lf 105561572532288) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 747682759421771784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 972867685371740196) (lf 135804116164759) (lf 135804116164759)) (lf 16376365244)) (node (node (lf 990895282651873428) (lf 1008889887871205400) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 972867689868099620) (lf 12684992669) (lf 12684992669)) (lf 6510321741) (lf 3457325)))) (node (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 35736342749209) (lf 7896026204447548293148) (lf 35736342749209) (lf 35736342749209)) (node (lf 864796144030826654) (lf 891820483057057819) (lf 864796144030826654) (lf 864796144030826654)) (lf 6376054815)) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 954873083440300104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 738667310071709708) (lf 57729796874249) (lf 57729796874249)) (lf 6912794663)) (node (node (lf 1220629) (lf 11275624574) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 8265006136212335362102) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1107975676205760544) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 31337759301641) (lf 123158389571680) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107875993) (lf 828747552983023628) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287332377) (lf 1044953867785797680) (lf 53332287332377) (lf 53332287332377)) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 1008892086894460956) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 639585916024897544) (lf 1614019) (lf 1614019)) (lf 15101313244)) (node (node (lf 112711552835717) (lf 1008895936929988632) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416781) (lf 7527091331768779194412) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 9076473702282449567758) (lf 1663051) (lf 1663051)) (lf 15638012073)) (node (node (lf 117108257235077) (lf 864786796906020910) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 918839885556187200) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 891820483057057824) (lf 134705007206597) (lf 134705007206597)) (lf 135805928259766)) (node (node (lf 119309428007063) (lf 7895981166252251250712) (lf 119309428007063) (lf 119309428007063)) (node (lf 417835) (lf 85222083657748) (lf 417835) (lf 417835)) (node (lf 1008925627905638600) (lf 9076770969544670511172) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3424537))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 7379562407478526738462) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 7969822176946659196936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925315)) (node (node (lf 11745353871) (lf 918823944650850332) (lf 11745353871) (lf 11745353871)) (node (lf 1433647) (lf 7084360467899201519662) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1098956382188994574) (lf 130305886871693) (lf 130305886871693)) (lf 1941733)) (node (node (lf 47832447049751) (lf 864791188510081078) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 963882478899740748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1108015258624950304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852597337)) (node (node (lf 1269899) (lf 819738703521300504) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 108856349032475) (lf 4362575917) (lf 4362575917)) (lf 1810643) (lf 3227941))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8486285992611741450374) (lf 864785697729937452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 6124985642184786214924) (lf 57729259987013) (lf 57729259987013)) (lf 15638241445)) (node (node (lf 5436088333) (lf 918821190502998046) (lf 5436088333) (lf 5436088333)) (node (lf 35737416622125) (lf 1008901982499110958) (lf 35737416622125) (lf 35737416622125)) (node (lf 130856783528078) (lf 82466593570838) (lf 130856783528078) (lf 130856783528078)) (lf 16040911023)) (node (node (lf 100615985488007) (lf 954875276826345539) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 882790748243132424) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1098968476817162276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 115457101795695841518534718)) (node (node (lf 18144022421519) (lf 7895918118056491204636) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592311) (lf 891803996086911014) (lf 4362592311) (lf 4362592311)) (lf 6241755165) (lf 3457327))))) (node (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 900812294920405020) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 107762541953072) (lf 4228309023) (lf 4228309023)) (lf 14832804045)) (node (node (lf 110511187370117) (lf 3244397) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402149) (lf 1008901985317683246) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745223) (lf 747674506507845644) (lf 57730333745223) (lf 57730333745223)) (lf 16443547813)) (node (node (lf 5436219425) (lf 1008913529518686238) (lf 5436219425) (lf 5436219425)) (node (lf 1466419) (lf 819754096684089396) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 738672807629848598) (lf 6510223437) (lf 6510223437)) (lf 15973843176)) (node (node (lf 7896026205551489900690) (lf 112158642372675) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655833) (lf 1071941932593037320) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348821) (lf 882806686598234160) (lf 53332287348821) (lf 53332287348821)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 2214830105) (lf 7822284264148849655836) (lf 2214830105) (lf 2214830105)) (node (lf 96716463925156082222497824) (lf 108862053679174) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1827031)) (node (node (lf 7453250302387237781643) (lf 878287699444989976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 1008922876038611028) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 9076626823570268815372) (lf 119310502125705) (lf 119310502125705)) (lf 16577847527)) (node (node (lf 83418980732527781374738436) (lf 900814494413422636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64324987412517) (lf 918834387998048310) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 5369102368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443547829)) (node (node (lf 31337759285257) (lf 7526974227183351070744) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992488) (lf 1044920335097200652) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287234073) (lf 7969876246530466807864) (lf 53332287234073) (lf 53332287234073)) (lf 3408145))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 92369580965918) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 828737101985218568) (lf 46734412161093) (lf 46734412161093)) (lf 876647)) (node (node (lf 918828892453707914) (lf 734173611149213724) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90673421238059478307651596) (lf 864785694911365164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 891790796242812942) (lf 1925323) (lf 1925323)) (lf 15906726059)) (node (node (lf 6641530511650192507012) (lf 1008901980485607470) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 963875881829974080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 1107993268392067104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986913385)) (node (node (lf 828746454143238280) (lf 8264925054926368129048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 85222217875478) (lf 1548467) (lf 1548467)) (node (lf 1008925627771322520) (lf 1062968266563715152) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3473693))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 8265042151815214858270) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 891787498379329544) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7852597349)) (node (node (lf 5435940877) (lf 89620667678748) (lf 5435940877) (lf 5435940877)) (node (lf 91276186993368266130636814) (lf 8264961095818015064110) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990904631520952460) (lf 828743699054985236) (lf 990904631520952460) (lf 990904631520952460)) (lf 15906480301)) (node (node (lf 100615582834835) (lf 100066497904694) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 1008923972731666518) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 90165322580004) (lf 122610110881991) (lf 122610110881991)) (lf 729145)) (node (node (lf 85837127663781805736280084) (lf 900803496814116888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559221) (lf 118755510911008) (lf 12953559221) (lf 12953559221)) (lf 1826971) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 999903581552459918) (lf 7527046286976412385308) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 127553751547952) (lf 8523341855) (lf 8523341855)) (lf 14832738461)) (node (node (lf 900803497552822404) (lf 3342703) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716168319113) (lf 98967321821236) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 891789696731185164) (lf 57729796874309) (lf 57729796874309)) (lf 7986815079)) (node (node (lf 10035389090458612367368) (lf 95668787241006) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 7717969971) (lf 8265060178308352278580) (lf 7717969971) (lf 7717969971)) (node (lf 7718215763) (lf 1107967979624464406) (lf 7718215763) (lf 7718215763)) (lf 1933544)) (node (node (lf 1253401) (lf 1008922877850550356) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 698139315498287116) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348809) (lf 1044936275599491120) (lf 53332287348809) (lf 53332287348809)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 6509830173) (lf 7822338307344378200092) (lf 6509830173) (lf 6509830173)) (node (lf 12953567420) (lf 130852286480464) (lf 12953567420) (lf 12953567420)) (lf 6510338129)) (node (node (lf 5167620109) (lf 774708756306296856) (lf 5167620109) (lf 5167620109)) (node (lf 15772016811) (lf 123156577632352) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 8560262104693537964044) (lf 128106595131529) (lf 128106595131529)) (lf 16577781927)) (node (node (lf 117108257235091) (lf 1008900880973979692) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 963870384271835190) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 891813885987192864) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8523800663)) (node (node (lf 84628054252200188107210760) (lf 7526983234382605828120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499763) (lf 747682759824424974) (lf 499763) (lf 499763)) (node (lf 119311441764553) (lf 7969885260326791331908) (lf 119311441764553) (lf 119311441764553)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1006706695) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 783713205037154334) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 1044909887320227848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990885)) (node (node (lf 3154370575) (lf 774708756574732316) (lf 3154370575) (lf 3154370575)) (node (lf 130303739076749) (lf 918828890439909420) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1107963581577822222) (lf 44535388872717) (lf 44535388872717)) (lf 13429720636300764741676)) (node (node (lf 7822230220957683957892) (lf 864790095440904244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 8265096218100487585864) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 118753162035232) (lf 1761367) (lf 1761367)) (lf 974905)) (node (node (lf 972878684850651272) (lf 7527082313574408159256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564843) (lf 3221487643) (lf 1564843) (lf 1564843)) (lf 778323) (lf 3408159))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 100617059377319) (lf 7896161313535881281566) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 1044909887320621064) (lf 15503794375) (lf 15503794375)) (lf 7315693605)) (node (node (lf 3288604687) (lf 774708756708950046) (lf 3288604687) (lf 3288604687)) (node (lf 131404458746023) (lf 864786794422992942) (lf 131404458746023) (lf 131404458746023)) (node (lf 13624729743) (lf 1044916484389994516) (lf 13624729743) (lf 13624729743)) (lf 69826438324271)) (node (node (lf 118208171548823) (lf 1008911880586788928) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 698140414741495816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 7969876235535350530084) (lf 135804250415255) (lf 135804250415255)) (lf 16443613373)) (node (node (lf 121506572181645) (lf 954846692342661144) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 882795697320525860) (lf 12685058221) (lf 12685058221)) (lf 999920077649821850) (lf 3375405)))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 35736342749213) (lf 783712105525526556) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819292335) (lf 135250333057072) (lf 12819292335) (lf 12819292335)) (lf 8523620447)) (node (node (lf 900812294652502148) (lf 3187075) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 828755251310133384) (lf 100066833449014) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 1062926485121400844) (lf 57729259970569) (lf 57729259970569)) (lf 7449927719)) (node (node (lf 12013707411) (lf 123156577935456) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 963869284760207412) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 828752495148040224) (lf 16309215443) (lf 16309215443)) (lf 16577880275)) (node (node (lf 48929945346069) (lf 117656200593475) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107974297) (lf 738675560435449868) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401625) (lf 972886377069330480) (lf 5973401625) (lf 5973401625)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293657) (lf 7896161312436369653788) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 630578719991365640) (lf 581699) (lf 581699)) (lf 6510288929)) (node (node (lf 112710479093899) (lf 878307490654584856) (lf 112710479093899) (lf 112710479093899)) (node (lf 24741897609229) (lf 7822230229749414133804) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044945627757707400) (lf 666610813397794830) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15638257833)) (node (node (lf 99516339658901) (lf 107213927465004) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573477) (lf 900825487046672448) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 1062950674377408544) (lf 134704738771141) (lf 134704738771141)) (lf 135805995245751)) (node (node (lf 119307280507029) (lf 900812294651969560) (lf 119307280507029) (lf 119307280507029)) (node (lf 516147) (lf 85221681266702) (lf 516147) (lf 516147)) (node (lf 123709622493337) (lf 1044942872669454404) (lf 123709622493337) (lf 123709622493337)) (lf 3293463))) (node (node (node (lf 2617368583) (lf 3473749) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 7896026205547059920926) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713432342661) (lf 74772159791112) (lf 112713432342661) (lf 112713432342661)) (lf 1892547)) (node (node (lf 96217938911367) (lf 819740898585133084) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763674252) (lf 8265105209906579554348) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947084) (lf 828740400520232974) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726093)) (node (node (lf 47830836387863) (lf 1008913530995081268) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 1008916276150272072) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 1108004263508508704) (lf 65426780905495) (lf 65426780905495)) (lf 958569)) (node (node (lf 1286299) (lf 7084369463003828371480) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 107756703186971) (lf 1400987) (lf 1400987)) (lf 1007699) (lf 3522847))) (node (node (node (lf 1677795335) (lf 3408225) (lf 1677795335) (lf 1677795335)) (node (lf 100617059360903) (lf 963857190132301854) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 639588118269378572) (lf 1646665) (lf 1646665)) (lf 15906709733)) (node (node (lf 3288440841) (lf 864780749256523806) (lf 3288440841) (lf 3288440841)) (node (lf 1071952929991475342) (lf 8265096203806836424750) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783528134) (lf 7969822183543728963604) (lf 130856783528134) (lf 130856783528134)) (lf 1958123)) (node (node (lf 100615985488019) (lf 107215269642304) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 85221278351368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1044925280483409956) (lf 135804116066455) (lf 135804116066455)) (lf 15839494332)) (node (node (lf 990895282651873420) (lf 7084261378811794538524) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548461) (lf 1044925283906158628) (lf 1548461) (lf 1548461)) (lf 6510321693) (lf 3506477)))) (node (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 53328528793625) (lf 8264961085922410414108) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 107762542051396) (lf 1581121) (lf 1581121)) (lf 8523603999)) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468488) (lf 1008916278968844360) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125765) (lf 828739301008605196) (lf 119310502125765) (lf 119310502125765)) (lf 16040927463)) (node (node (lf 29139004497941) (lf 783720904101576748) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 864791192469504054) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 828753594659684384) (lf 64327403610181) (lf 64327403610181)) (lf 7852433461)) (node (node (lf 48929945346057) (lf 5829873772398985314328) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703145) (lf 882790748511567884) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973385289) (lf 1108004263508508720) (lf 5973385289) (lf 5973385289)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 774711505488019486) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 639585919246123016) (lf 1630403) (lf 1630403)) (lf 15101313240)) (node (node (lf 112711552966797) (lf 1008889885857701912) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403915789) (lf 7896026213243641315372) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 738668406630514702) (lf 7181279307) (lf 7181279307)) (lf 1049465172316979368)) (node (node (lf 117110136316053) (lf 900815593925050414) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 7896161332227578953792) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 107757508788256) (lf 121510330671253) (lf 121510330671253)) (lf 135805928128694)) (node (node (lf 101715094446217) (lf 8264916047727113371672) (lf 101715094446217) (lf 101715094446217)) (node (lf 417819) (lf 81372115238932) (lf 417819) (lf 417819)) (node (lf 8265118743802991411352) (lf 972886377069412422) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3522841))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 6641602578041397330052) (lf 7527136360068471586846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 7305793433487435923464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1990851)) (node (node (lf 783713206178758790) (lf 963859940924637212) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189316623) (lf 8264952088618760306734) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1107963581577953294) (lf 121509793800333) (lf 121509793800333)) (lf 15906676941)) (node (node (lf 84023517438318590189256710) (lf 900819991971561526) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 1008918475173527628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 1108016358136594464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7852597305)) (node (node (lf 1286173) (lf 8265006119719660945432) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 108862053597216) (lf 4362575901) (lf 4362575901)) (lf 1810635) (lf 3260709))) (node (node (node (lf 92919001325703) (lf 3309923) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 918828893258481708) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 666609713886167052) (lf 40136939708425) (lf 40136939708425)) (lf 16443613413)) (node (node (lf 5436219405) (lf 954852741804097566) (lf 5436219405) (lf 5436219405)) (node (lf 3288719405) (lf 7084369478396991160372) (lf 3288719405) (lf 3288719405)) (node (lf 130856783495310) (lf 828744798566613014) (lf 130856783495310) (lf 130856783495310)) (lf 1958063)) (node (node (lf 118208171532423) (lf 1008918477656555596) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813337) (lf 891797947497889800) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 1107975676206120996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1040481)) (node (node (lf 86440483642843358226989070) (lf 8264852999531353325596) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362592303) (lf 91269867634726) (lf 4362592303) (lf 4362592303)) (lf 15101305045) (lf 3506479))))) (node (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 855771350710796430) (lf 1008898685977493532) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341879) (lf 108862053597232) (lf 8523341879) (lf 8523341879)) (lf 1810645)) (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335497) (lf 95668786937902) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964745) (lf 76969035431948) (lf 48933166964745) (lf 48933166964745)) (lf 15369543845)) (node (node (lf 10035244966473235529736) (lf 89620801896478) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 3691421747) (lf 8265006135112823734324) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 747680004737122326) (lf 6510223433) (lf 6510223433)) (lf 15973843176)) (node (node (lf 7896026202252887867526) (lf 112163273293900) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 1098963530357309448) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603593) (lf 891813885987192880) (lf 48934106603593) (lf 48934106603593)) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 35736342732825) (lf 8265006121918684200988) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624304824) (lf 1044943975603830854) (lf 106115624304824) (lf 106115624304824)) (lf 14967038111)) (node (node (lf 1155085) (lf 734173610880778264) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 116559507865684) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 7969876222341210996748) (lf 128106595147913) (lf 128106595147913)) (lf 16040911047)) (node (node (lf 83418980840614172431630340) (lf 918828892922937388) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 8265096208204882935862) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 127550328537120) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443416757)) (node (node (lf 48929945329673) (lf 8264843990133075312664) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845495992472) (lf 1071941932861472780) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288921) (lf 891813886658396216) (lf 6510288921) (lf 6510288921)) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 8264916051025648255006) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 882780298318970888) (lf 55531042086981) (lf 55531042086981)) (lf 106994141370981130044981282)) (node (node (lf 7527046286980775231620) (lf 711654507528044572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307602444) (lf 8265042159511796252716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663115) (lf 78070694543374) (lf 1663115) (lf 1663115)) (lf 1071986469458493610)) (node (node (lf 7822122132367603810436) (lf 1008913530592428078) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 1008911878103760960) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 972886377069330464) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986913337)) (node (node (lf 972861642219094152) (lf 783709906502271000) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 82471626866710) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 1071975465952673872) (lf 778333) (lf 778333)) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 10847144912193109418018) (lf 900806795349000222) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 7969885227341442498568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7047258181)) (node (node (lf 2214715401) (lf 85770363232284) (lf 2214715401) (lf 2214715401)) (node (lf 91277957943850287122169870) (lf 819750798149206062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 882786895388737556) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15906676909)) (node (node (lf 118207768879251) (lf 918839888039215168) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 698134917183275016) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 828752496758816804) (lf 122610110881943) (lf 122610110881943)) (lf 7047159865)) (node (node (lf 85837127663781805736280076) (lf 918817895323631640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559213) (lf 127553751547936) (lf 12953559213) (lf 12953559213)) (lf 1728715) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 8264916049926136627228) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 130852286480432) (lf 12953575607) (lf 12953575607)) (lf 1810589)) (node (node (lf 900812293645844612) (lf 3482023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128105521160357) (lf 900819992307105846) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 76971182915596) (lf 44535120437257) (lf 44535120437257)) (lf 7047274567)) (node (node (lf 1204243) (lf 98967322124340) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 918833288486420532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933395) (lf 7969876227838769135638) (lf 5704933395) (lf 5704933395)) (lf 16577896691)) (node (node (lf 18143619768341) (lf 116559172321364) (lf 18143619768341) (lf 18143619768341)) (node (lf 11511056563710617616408) (lf 76967961649164) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510288983) (lf 1107986671322202160) (lf 6510288983) (lf 6510288983)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 53330676293661) (lf 7896125283639350624284) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953567416) (lf 135250333057104) (lf 12953567416) (lf 12953567416)) (lf 6510321753)) (node (node (lf 5167751181) (lf 783715955561054232) (lf 5167751181) (lf 5167751181)) (node (lf 8633859947400709554314) (lf 8264925065921484406828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 9076770938758344933388) (lf 128107668906121) (lf 128107668906121)) (lf 15503777959)) (node (node (lf 99516339626131) (lf 1008913530458210348) (lf 99516339626131) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 1008906380545622070) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 101160438923296) (lf 119311307530437) (lf 119311307530437)) (lf 8523800631)) (node (node (lf 84628054252200188107194376) (lf 7895918115857467949080) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499755) (lf 85221681004558) (lf 499755) (lf 499755)) (node (lf 119311441764505) (lf 8560181070686570725444) (lf 119311441764505) (lf 119311441764505)) (lf 3162391))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1543577607) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 7084360459103108497438) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 1107960283042938888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876163)) (node (node (lf 96217938911371) (lf 783715955829489692) (lf 96217938911371) (lf 96217938911371)) (node (lf 846771849111306380) (lf 7896161321232462676012) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 738668407435853838) (lf 59928820162573) (lf 59928820162573)) (lf 1639370194860736556)) (node (node (lf 7822230220957885309060) (lf 954862082686738484) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796967) (lf 954873080621727816) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 129749620490272) (lf 65426915254343) (lf 65426915254343)) (lf 7986815065)) (node (node (lf 237595) (lf 7822230218754297856024) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 10402267168) (lf 1564827) (lf 1564827)) (lf 778315) (lf 3440927))) (node (node (node (lf 13355901063) (lf 3539291) (lf 13355901063) (lf 13355901063)) (node (lf 96218610196615) (lf 8265096195010743402526) (lf 96218610196615) (lf 96218610196615)) (node (lf 118210990497927) (lf 1107960283043332104) (lf 118210990497927) (lf 118210990497927)) (lf 7852564549)) (node (node (lf 5436088335) (lf 783715955963707422) (lf 5436088335) (lf 5436088335)) (node (lf 131403384938639) (lf 8265042160611307880494) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 1062930883167911956) (lf 16040681615) (lf 16040681615)) (lf 69826438291503)) (node (node (lf 100615582834823) (lf 1008911876090257472) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 85221278220296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 891802891542118436) (lf 135804116164807) (lf 135804116164807)) (lf 16376496348)) (node (node (lf 846763051944411276) (lf 8265105198911463276568) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 891802896575283236) (lf 12685058205) (lf 12685058205)) (lf 1810525) (lf 3391789)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 53328528793629) (lf 8264952078723155656732) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819292319) (lf 101165472284728) (lf 12819292319) (lf 12819292319)) (lf 6510338079)) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 1044936279962468516) (lf 1008911880922333248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333810761) (lf 1098955282677235724) (lf 57730333810761) (lf 57730333810761)) (lf 7986798663)) (node (node (lf 14161207443) (lf 123156577386563) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 1008905281033994292) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 90165322481696) (lf 14430134419) (lf 14430134419)) (lf 16577880243)) (node (node (lf 18143619768329) (lf 123156242088032) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719529) (lf 85221546786828) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287332425) (lf 118753162035248) (lf 53332287332425) (lf 53332287332425)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 6510092321) (lf 8265096193911231774748) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 7969624018563054534664) (lf 614467) (lf 614467)) (lf 106389051217826615441096736)) (node (node (lf 95118293049477) (lf 900803493190197272) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 8264952087519248678956) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 675618011578810382) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 15638241481)) (node (node (lf 117108525703317) (lf 810743601377476654) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447589) (lf 7822338327135587500096) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 1098979471933243424) (lf 119311307415701) (lf 119311307415701)) (lf 135805189939383)) (node (node (lf 101715094462601) (lf 963862689435271192) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 738675560972320788) (lf 516139) (lf 516139)) (node (lf 119311307448473) (lf 8560262135479863541828) (lf 119311307448473) (lf 119311307448473)) (lf 3375385))) (node (node (node (lf 4764852231) (lf 3539285) (lf 4764852231) (lf 4764852231)) (node (lf 99517145063557) (lf 8264961087021922041886) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172896167502018) (lf 972852292208689160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892515)) (node (node (lf 10671480967) (lf 864780749122306076) (lf 10671480967) (lf 10671480967)) (node (lf 8707709974640019669132) (lf 963864886713696300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 78070694674446) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906726061)) (node (node (lf 47832447000599) (lf 98966986276916) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 8265096220299510841420) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 1108013059601661984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 958553)) (node (node (lf 1302683) (lf 7896026202248525037592) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 107762541953056) (lf 855787295240175770) (lf 855787295240175770)) (lf 104576584825608356753915930) (lf 3178789))) (node (node (node (lf 4899020807) (lf 3473761) (lf 4899020807) (lf 4899020807)) (node (lf 127005875364007) (lf 1008893186406088734) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 7969633027961332547596) (lf 44535120453701) (lf 44535120453701)) (lf 16443580645)) (node (node (lf 5435924489) (lf 864777994370547742) (lf 5435924489) (lf 5435924489)) (node (lf 1071961176664260750) (lf 954858786970566702) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122059348295822) (lf 8707836061681529323540) (lf 122059348295822) (lf 122059348295822)) (lf 16040943791)) (node (node (lf 118208171532435) (lf 1008916274136809539) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 828747552714588168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 1062939679261327396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 134156258083004)) (node (node (lf 8117414155484147122316) (lf 7526983236581629083676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548445) (lf 1098968479434702884) (lf 1548445) (lf 1548445)) (lf 6241820749) (lf 3359023)))) (node (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 4362346527) (lf 819740902544556060) (lf 4362346527) (lf 4362346527)) (node (lf 35737953509409) (lf 972885277557686299) (lf 35737953509409) (lf 35737953509409)) (lf 15101321431)) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962452104) (lf 109962438099016) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 76971183046668) (lf 128106595147973) (lf 128106595147973)) (lf 16577798375)) (node (node (lf 46731190542357) (lf 810742501865848876) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 8265042165009354391606) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1107976775717404704) (lf 48933972254741) (lf 48933972254741)) (lf 16443662549)) (node (node (lf 48932092846103) (lf 6346382606463792283672) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703129) (lf 891797947766325260) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 1108013059601662000) (lf 48933972287513) (lf 48933972287513)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 864783498035593246) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 7969633025762309292040) (lf 1663171) (lf 1663171)) (lf 15101296856)) (node (node (lf 774704907278172292) (lf 1008913529116033048) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90671650296583557193433100) (lf 8264961094718503436332) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 747675606019473422) (lf 1679563) (lf 1679563)) (lf 7449976939)) (node (node (lf 99516339626117) (lf 954858789453594670) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 8265096213702441074752) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 972885277557686304) (lf 134704470204565) (lf 134704470204565)) (lf 1112522164304265398)) (node (node (lf 119307280490633) (lf 774702707247513624) (lf 119307280490633) (lf 119307280490633)) (node (lf 1007667) (lf 882790749048438804) (lf 1007667) (lf 1007667)) (node (lf 1008925627905638552) (lf 1044943972181082182) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 7822284265248361283614) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 882780299124572168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1990819)) (node (node (lf 1006739465) (lf 1008895937198424092) (lf 1006739465) (lf 1006739465)) (node (lf 61026184060967) (lf 810743598894448686) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 9076770939857856561166) (lf 130305886822541) (lf 130305886822541)) (lf 15906676909)) (node (node (lf 84023517546404981246148614) (lf 1008906383028650038) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 8265105231896812109908) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 1108019656671526944) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7852466233)) (node (node (lf 18143888187405) (lf 864774699795087384) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074925) (lf 108859906113568) (lf 4094074925) (lf 4094074925)) (lf 1810587) (lf 3309861))) (node (node (node (lf 110511187370119) (lf 3178857) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 1008900885806055468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 7231790286609372577804) (lf 48933703852103) (lf 48933703852103)) (lf 15906676933)) (node (node (lf 3288604681) (lf 963859941058854942) (lf 3288604681) (lf 3288604681)) (node (lf 4362477615) (lf 7379517383576880857140) (lf 4362477615) (lf 4362477615)) (node (lf 1071978770662473870) (lf 891795194289324054) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16040911023)) (node (node (lf 118209782210711) (lf 1008918473160097859) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 85221278613512) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 828753594659766310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1040449)) (node (node (lf 86441664234464075638292494) (lf 711654511487467548) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4362592287) (lf 101158828245019) (lf 4362592287) (lf 4362592287)) (lf 15101305037) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p23588 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x391e21e869f0946391a78dc69308c93c6607f8d169e2f1c4c1eb4f158876090476e86f50e113c4e120827c9e231a8424f8f0f8cf21af2786cef71acd3c2e41d8e8c9d271a647494f098ea635f2783c36704f93c162198029089d3bd621d8ef49e071d346be4f018aea341277fc74b1af93bf63d487cc9df70ab41eb4e7f9cfe20ba77bc7651ae50e3e77b838e9deb011477a4ef984761a6c1354e4f8d46393a77bc41f1a2d3bd6254845c9de70b741344ef18f3e3bbe41088431d193bb6714883a9dd71d546bd4edf9dbe1faa774c539067a052a3a4c7491af9159e43887e882bb06340e181bd1ae633cc2a8811102b9158e2b385630bd93b9e738887e9dcb345c771c0ff1ac93b8616f82688a3b10cc337851d089d3b7e410884308c939d63af8d7a8aff10f42508e748afb15f42f0857e9dbb1c3c34186609db7147c2274ec38d2e3b0c0af4ed98b8a11ac2df4e778d0614d473b4ded887637b20aec43508ce0574761cec3107d1a5e34b855508cd3b5e03d879d90e21e7276ac1b900c202421bac6ab00ca11ca1b9c37307960dd2769c0350e813b4633b86bc9cc708e47314ec784763b1a767c18700120232766c56b08e53b2e004800503013b2600281829d8f1a4402c826a9d8b08ec088819306a209ac0af87e71d87222c3d9434b852612bc049434786960f141a34ec18c4a11ac2bb461f8c3e18e2713c0711c4d3afe0b686270af50626310863a830b062400881849d7b12fc27b4ebb822605126f9c017016a37ca3f9c88f0fe53ae615182e69d6f1a1c13145338a6617b275ac09b017d3ace06880209d6310541b64e97815e28c266bc41308551e163c2887e849b08e401582bd049931d6089814a81df03bc74b8c7501f2335a757c09b01b93ab631285ec8e83026c061473d8e7a194c3a04eab882610b2701c1d71c0617b2754c5ff1ccd38b62088e2c9d4717642ee84f48c7f394c751463d8c7e176431e48a186ba2284408c89310213a9e398872d13b53a9621d868308be182429f8dcc9d473a8c4d3821313613a8e10c822513f93a863048dcc9d3b3a6c74e8e9f846e08844d54e9d9d3626c410f89dc9d370864119823114c13a6616882d9054e0302106c419041907d60ea81f49b3f367c11b8233045a268274bc0ed01c2327a6c6c09b018131ce0ed81d5018103be07780fb020a31ca6c5cd8b1b193a5612182a700413a4e1a9826a9d23104421347858f0a20e42324e8f80261982746c69b08cb10d42324e8b886a01742334e8986220f5a743c2410d521982742c2870d52018c13d4e8380be0282740c52f1ced1f663ec8e7f912e1e6a73ec6b104d239ee6f4887e8fff22543ff4e7980be13da429c89310a539de21d84ab1ceb00ec22e444d8866113263fc02b006631fa739c7d71ce3225441c4e6f84720932736c061011939ae079810101fe327a734c4330cce12342264e678c4218e2732c7110bd9398e1938669005e093a050c2a501420372730ce6101fa038c6634e6198e203c46474e5f8e4e1dca064c113028d03160628007019139762828221021137be20b8dee9cb70744202815304013966391871f0cc1082e0eb820a9caf156c72ac78f0f9d394e119822d044226726cfcd9f134e08ac4ee4d9f844a08c451344318c161dd20a7c7730eea1c3c33e866082930524004814e885f08fc01c868506760a34130409588620f0c2174093812a00140494d9b808a11623ddc8930f7536366cd8d8d0ea6367a6c5ce531b161d446ce4e538ece1d3c6c74e518cf2115a727c24106ca0a2413e4e4d8cd20932725c0f501e603dc6924e498a7216fa723c56908e53916298853b0bd90da6355870f06d21cfa721c31907ad3906188836e9c7f10ec11f8047004138f628885ec9c7718142f64e398d0e011c22d4e3790e220d271ac8970fb11f86387873e8f1b1e343f040a583b60292719c4bf09c91f2e1298020828305043e5427f848209fa718c113030138be06d82f6828322744394131828204c4010413b825a04ec0104e2d854a0bda0f9c60903e5083631481d701b60832715c3e9085922161f5842c906720cc3d6c88b0f59202e44888848f2b1e544054e29912e20ba713c6af04f9216644e885890bf1ea443a47ef91321fba42ec87910bd1e3e3c7885c9c4b217c43c88129c37075470d4e23906a21c43ef4e2187ce382a05ec60d0179387e40388930f85386e3078e1a9c3b20bc44b88809c370fdc0fa4e19854a0bca70bc6490e753856352873a9c270e8c2134e11873e375a707c0b903e93836121824507ad382e15282d49c130fd437487768f231e443d381088f8320943d4c8990f811e4e3c987a89c0f0e9c6904e0584a20fb41674e03822e082a700c331104a201644c88049bff10fc22085ec9bfb162428585269bf7142c2ad4df9862237de15283ed07ad37d61f781351b991e5e3cb88590ab537ce0fa81f107de052a6f8c30706b937be0eb816b041537b6341845c9bd71f5c6f4c8950fc5379e0668cc090f71e1443d864682df0e6c03e816f03951fee44787fa8fef22743fb4de5822600826f1c1d70419378628885449bbf208c6eec89d0f95376e45187d390f21f4a44dc89d113537661ce8dd787ca109a6eac3ed05a102f60ea80bd07e607d26e9c7930f8d37460e780ab03ce373e08487c111321e920f9c1d5026e07ca6e6c1d503e5) (q (ReplayFast.packedGroup 6 0x11d42348ee518a2039c0328d750526107c6798f111ad610cc35085fd03860aec0cf80908bfb35d4054847501ce1a842348ee518a20a4c7688d7b0eae35ca20fc1bd083d01be0378ecc8b8313c42f645ab887a01bc2ba847288d33c346ba80e708d201947238d7d1ace1d1c6ba80e708d201947668d051c8e35f435080a908ea10f4239854d1ace3b4434c84fd907233ca234c4fd1aea19dc23444fd81ce13f46ba86a1015211d42b7c2950d7913f607380a908ea35d435080711ace13f414586bd0cee35ec3af8d75015211d407386a10b5513f66b384fd18a235cc7848d7301ce10f46ba80a9092635ac23a8bf10d4201c423986250ade39d41208f151dba1b0c36a85ed0a76394227ecd7501ce01c47238ab281cf039c6b2432b8d7e1bc2073c0e71dca314402f832a89f3225c44144699af61d646b3436b897e17b20fdc4f90bc613f2073cd6f086a02a423a8d7501ce0dac6b9848708f207ec6288d6b1ac20a4c01d8f0f00ba1a6c048869f031a06dc0de8d7d1a0a33cc2a7811106ae057c3d9888b107e11a22a5c89111110dae6ba87530697070c1a542bb815211d46ba86bd0cc619d46bb82bb09a20dac41a8871110e1b42073cf0d01ce35ba22ec1bf083f00dc048438f8cf22ad21b5c6791ad6198c320803108a1067e01a8c9a81cf039c1b58c51015211d441c80e706d631440cf81b91ace02a423a8d75071e3c0c0dc869f0ada17042e185fd0e721c3c38a8548871f00ec046419f81ce358402e8d671a0a05843f5882110861a6c21a819f1afa1554234432b90c633420cfc0a908ea039c6b0805d1ace359468281610fc6225440a835106d6314441c8cf30326067c6b58e771af60cac1c7419f81ce0dac62880a908ea20e46ba869f01ce358402e8d671a0a05843f288970f561a6c67981931d8a00c4088854d083e067c2a5441f9a0a04446b381930a36049c195873f1af50dae6b280a908ea35d4039847d052a35ac21d86790d7a1a7c6be89b708b9039e0fd80e71ae507ee0548d75090e11e46288f291ad5039e6b288b719a2039c5598d750d4609041b5827d051603a462840e79a0a22dc6ba86a30482359c054847501ce31441458f290d7a09ec13e8ed11ad619d420a8d7b1aee07ec0488037006a33cc1a38c9b0c820cac2688193139e389c4e641fb9af634146688d651ace2fc40df8d17040e33cc1a381fb083e0cac04a8a4e95672acc6be4ab58a6e3bd2559c74d1acd205e44e8817078126de4db8d6688bb117402080f5193526de29a8746916f35946ba86a30482359c0548475116e0a2c79486bd04f63b446b5867505d235ec6bb89b7006e00d4679834719360b4c320832b09a20aec5598ab51c4f181427549b7815211d404748b79e323142054c0a90ea6017c6688d6510c703b468b483384763bca3a9cd171dc6314239fc70f0e71190633c86771e3a35aa2a5cd7b065614840934463886a118a0cfc6770e1e1ca439f831107e20d020b0c3511df102a66ba8ee518a202a435084a702c20a4c7688093011e35ec0c681b7038606f401d80351a0a35cc6798d171ad6326c2a588331e650586350843d094e11cc6b387531ace1a8421e84a708e6153468289b71ae6067c431828b02c2358404688b71e02016401d80371ad633cc79386411d89218e35e867710c505866b38d05136e35cc0cf86a1087a129c239854d0516020c6b08d651e02345c6828d6100b208ec21e80f901da326c668809b09e635e416f869504d21f9c44587b302be058408781f900423abc1228eb112b926de6b386a1087a129c239854d1c8e35f441c8cf30d3216ae76885aa8d330a2c6b080590d323b1241cc1bf089700dc04640a99dca31446ba844b052602a441c808a815335d47728c5108960a4c0c681b7038626dc04784ad015126de7728c511aea112c0db81c3031a00ec054c0a91ad5112e2258d671aca26dc795808c936f00d464d80f91a2d112e6b38d6f1e56359c2258ef71a09218e73a8d668897359c225808f107300d464d8d1701f23592225c05b0516358411d869b06a2112c135482f8482389a3a9c5751afa3b343a94787836202423afc75f1ae516ae6bd8d671c8e3cb22a5c023007614746b545478a8e176c2a5444b9dde1faa0aec05d1df104960c78d16815335cc6ba8ee518a20a4c6b784351a0a016c2a889b704761a6c233883b112e20bc3c387ab02ba022c0118037006a33cc64d81110a3e000c09280a9089505762a8843500b6119c41c889510c620ec44b87ab037a05746798d17022200c428f8125042e16aa4dbcd6f1ae634142a8805b1aea3b946288293086a35844db82410d4609f40de834d06ce33cc6be81111d853cce01681110a3e077c09249b79ade35cc68285511aea3b9462882931ac20904351827d06ce15f44db4f31887611722bbc5e70bc615da77bc1b91ded1d1e3a38d7a9e1720bc44b805d1e153cbe3b28d669e5b1d1c6be47ff8ffe1f8a76fc69b00ba3b7a3a9c7531ae53cae2578ef69e531a8c1458f0f895a3c3a793c0310a3e0444227815f105a1ebe44a87ae9e4b0d441354f1f8876010478f4ef19de201ea749c23b1d253c061a983511e0235f2791c7170e753b36350843d09463b3234bc43506ae1a5c77c85678ace2102073ccd101ce345a790c43d0cea010424f8f1f89be116a26ec4dd09b217b278ec5211af5) (ReplayFast.packedGroup 6 0x1194776844c9aef35dc2264e7d80560adc7374e7b80620c9c1274e75895e00e41488ed49ca301641a8826a9c9f214c3d04e4d8d0a098271cc311082a0dc2713c3ed1c15383e33d84a71c131a8435e4de1827a37826fcc167023137ce148803900c635d26e8c5111d59372e01986731b360c9c6d0c8370f1a093a6cdc51f089d35ee52787d69aef38a46bb4d5b892235ea165cda11ab604146e5425d859609726bec6690d6109a62a8847f04d135ee3398e6f1c46113a6bcce351aef22043584d758d4619ec6b9cf1304f60984176825e9ae31a1c1304d6f80ca129c04747dd8c52082a3d6c7ad0fb935b601d84ad011d35ae1bc837306a22a426b4c13507de359e3068dcc9acb00cc33486b1110238a471a844d1cde13241588ed29ac31f5c127486d8d2221b268bc6ab09d7203c1ae44e789ce1774275486f8d36017416f884c84ff0bbc354827e90970bbc425486790de219a29ec05b0a792fc61cc84268d8b0f5c164c2c90d8a2fc2682c40f08511ab63f986ac99e70c441a04cd1855a198264dc2f707a20aac01081190bc2179c27d4c7f8bca17ac27b46999dda1a62628c53f08bd2fc604e82ae939f1a6c4e74bef899639a23a3c0590e8d2ad619e854090db21b43204ab390fe293e73885aa939f16ac738887f10d1219e01688668cdf19bc22749cd807619e422d49b780ca023245bc3e91b99227637e81fa91330c4c08c489785162256031808e91271a7c39f488f8c460822446c53f1bd9222e032881e91131a7478744c38986029243ecbef0bd921e61e8837690e318a4104486f9c3a21a2436ce7b10d121ae434866700622204714844e8c83015432048698cce1ac22b3c56702b9219e2668e68909b21342d548658bc2179c27b485180ae16ac34d82dd109b210c1b1823a90971aa413d4847908e35c423b8d6c908f122c23f8d689083060c0c38839882e20ae3148de290431abc239481f8d4211ca0cac1951e4d045e6ff8116824b1284092481d80ce3b3a40dc3e31ba1206634888388d2f017434b416180ba058211cc2391c9907960e781e483fb07440fe420383a2080a233c60d1c1d092e11c824a849308e4124424f8472093a0f3c1cf03cd07a60e781e883c3073c0f041e3839e078a228c43308a108160e882048403074410041ff83a207fa134c43508cd08ee11d826884cf08ec133477b8ed21dea3afc4910ebd1f5641587d48f9320ac3e447bd90561ef23a7c8790e9d203643c884c8d4f2084353479f90421e7a001c8710005201e43888408f6b21c43da4801911e212a3d3c88f0f4d1fae44988068e9322643a446ab91321aaa3f3c899108d1e2644e87888133227404c47b3913a2032187c895061d191e43e86468baf21bc2eb47a190d2175a3c5c86b0bad1e2643285d68e9f21b42eb474990ce175a1e0c81f07811bce40d83c08d5b20741e046ab90320f02187c801061d02663d0809880071e2400146a78f16000a34cc0571e350dd621e83748bfb08fc75b424d8cda09322d5c05d1d1915d60178c7e8a7710ec6cd411983b20462157c243055d09ee120827a83df07540f741f183aa07c20fbc1d503ed098e11f826284c308fc130425f847e097a22cc43b08b1117e21d845e88e710f4239431b848a0c6a28cc4410a31097611f825c8413075c104420f83ae083a103c1d7040d116e21d845a88af10ec22b44fd8d5616aa1b4c06d1c9d0d9e21d8e38833f182c70440e787a20f341b740a98152039c6b786ad00ba35840cf875285b3058c01040e78ea602a407387491ae5039e07380a90ece1d3c3ad8d671afa35ec2ba836881cf039c6b387531a0a02a427e805b06ce35ba169c2d3078e0b62298c5dd09f513f6356875301ce359c054836786ce17f46b9436781ce3cba092c03b087a1a0c2bf845b0a7614c41b5410f8dfa1c1a073c10f1ae622243a9810f1ae6070c07382871a0a016c6b784a50125043e3a980e710a23bfa073cd051ac20d9c34c875300b21ab403284a501ce049427e40e78ea6016435688871afa0d5c0e180a91aca3b1c3f587e71042222c44687b30d4e057c087811119e600dc77480e68d4f02a43a988871afa1294032843d0d22153423986a71af20b7c39686f286cf02a46b383671a0a35846b380a900b21ab43a985fd910e17f23afc0310ebd22460a28017017d22263a986ad01521d263a48887894a10f42b48374833f067c6b388510e91220e2ec85dd09ed1f1e33f8f1e85db10546fc42eb8f8e0f0443c881e84fb0a1c03182411d0a1aa417582ed04f9218e43a863690a3018c14382ba86c720843f5427d84fa0d8c1eb46ad81521d846b78753015235cc356847b1ad639dc775483f897e13a2356cd73015235bc77587531cee1ab46b54839847620e2356c0a90cce1a3c35686b090730b7c73e47859cf61ac2356c0a90d1e1e121b3c7671ae509e612083670d5a09e241ac629106712fc27a48158c1a37ca15dc24105751f8e43a87ab913221423afc4330cce3b6a378c7c108491a663788d728a7b10d434c41179cca17b408b85188a6714f4299444f8866113a135c23b04d51d1e11d86911e491d161f883d68e2b1a3c23246f18ec202a2361c025034e01ea069c0d300411a662a884668cc708ec77046418d2220ca2fec7511af911a6333868b0d610aee3568f06833f1d8c05440e78e8a35ea054cd650152))) (q (ReplayFast.packedGroup 6 0x17940ed8a0500722fd2502cfcd1f8e2f847f682411fde3ee401180371fa203f45d28b9d091a28127dcc5eb03b217940ed8bf580422e8e21e84f490fb0ac45d1887d1fcd2e8e01c8fb890fb09047f78fbd10fa12345d282b717e921f61208fef1f7a07640ed846110fa10f40108023006e03f4502c1d5172a2e945d38b8d0ce61a2c43584690a3e22045d18e35094a093c0918a049fdb17ac7e38be11f7e179433a828b0d463fb427a4fe797420adc0544fbd9fce2e725f0c3d5079e076c0eb8be11f7a0bcc06e4fed894e1af27decfbd17c121f62f585e50bbe17a45cf82b710f92f865f08fcd01fa3fb27f7c1d903b610ec01d80209fdb2f847e68feb81e22e2a611c47718453fa6559866e9fcf0adc5f64905917e238c10889049fcb1bf427a4fe381c62ed27f0c3d5079e076c0eb80dd09e60bca5f0cba11f9a03e45f0446188c23f427efc3a1052930867ef8c21091e30a27efc493093230727eecb5d0efe2ce25ebc9a317ad3f6e4d18b909fb30f3c1e98e4700de0dc27d2c0431f492f9e4d18be69faf075c7e94fd596fa11ec5bd4fc19faa12547e04fd596fe12345bd4fc98a6a1d545c34fc79f9a3f1c7e48fcc9fa7268c5b74fd18bd6179427a4ab583b207542ef85e9028e2ad40a24fcf8cce19a4602804717d5219e24688669f9b30245cb80fb179d06a60d4807a9f97075c4d18bce9bd7123c6044a0d9bd609320efc1d5141a077c07e8be09f932d9c07e8b7e9f8f040c07a8ba09f8b01443314fc38d4609ea7e0c49b18393efe1e485df0ee93ee60ec81db1f713ef60ed81d70dfa03727ddc6bb09693ee612f823f0c9e00827dbc0ad124d3ba60aa81fe9cbf181c1f88e5e8d5f1abc0388ee89f1b08dc7c64fb58162079a7d9c26d07360a7236ac6d50dba198244ec46b01b622727d8c24304820bc27d7c5f51e3d3eb670d803d15913eae0bb817d00413ea62be85810a2217127d3c5110b5a150a7d2c33f1f0d3e8e15582f69f431b6c36986609f3f1c8439286609f3b105c313817f04153e6e30986151689194e32986490e513e662fa822d1f1d3e5e20b816b040d3e56313816d04113e4e313816d04150ebe341888d1e6202e40fb42c78bce178c2bd42c3858e0ebc1614f7b8b5e3dea7c8c0cb09fd3e3e1f180ab03cd3e36116822113e93e2e11688d698db36d4636847d1b7d3d9613682f49e9f142c2c585269347268c7b28f67043e3d3a564c60f15913e0e1ed82fb1f053e2630783f70ee53d8e3078f629f0f1a141314f858c1e37d217cc39b04e60a5217ac2f9079a0bd26edc3ef1bb53e0e15182c49f031b842714f7f84da0dca7bec6030c753dee09b854294b71cb452d4ac987ee37324d1c9a3153f3d9c7848a9d953a1df454f4ac7958e1df45644f798a2e04627bbc3eb17e13dd61f48bf09ee70fac3ba4ddb826a07ba68bc4111c2128861b2806d1c61268e7b28a21134618045108f650312268a4f2c77b1bb608124d1c9e51346278c56383e916aa10343b481d10c1e1dcc7888095085a37345778379067a103c1518b0b163e0f7c3978153060e345a4f2c21d0efa27924d1cf731346085c4f14f73842208745154ea187d23a827b8c26d05e510ae1f4842a9edf0e7404a4f6d8d0a1a043bb4f6b87d63da637084309ecb3d945328f678c0206227b2c77d14cd3d8e1fb87749ec312fc2714f5f87ee07ca7a1c2c506621fac3f84f3d8236149252dc50b0b12156a510ca5b14420fd479e823714c91b5e36f86d70cc1296e5108a6714b61df45324a5b94423d0c52d4f5d872e109a7adc60f1eb30f9c79d4f3f873e0252510cf3f043e3d3c79a8a211eaf0fd479e4f558cfe3cc27a9c27306d93d46712835c9e9f08845994f4d90221f3a797c06905ed215e37e82f28a27144c08c479590ae1e5419947c98f92215a510cf2f1442088c5154f4b87ce10b27a4c3e71e213d1628885789e7f3d0c7a28f3e9e8f11c43304f45844202541d18a9c9e870f9c79e4e678b62399a7a0c06900413cfe10c82130442268c79a89e29e7b180479dc6e30ee93ce6207842c9e6f1cbc1ae4f358c060622799c6231bdd3cbe10b821516653cb61f58f109e571dd4793c6c909a93c9673287289e3f04740f24f1d86920f4416845418a22150278dc4271e330f341684f1582863732788c41108593c3e18388169e1b048c0f44f09874602526ebc40f0722375a783c26d05e12fc62078bf09cbb02bc06682fd04063974781c7a70fa13c063398e7c9dff222c25381730121222e253888a9bcb019c6f24ef98d3608ea3a2c72906221d1277bc84f0a5509fe034827e8cdf1a446be45218a4219ba425c06910953bd640183309de7205c3f682c49ddf00942498d9a84930c9c1244edb8d0e3b6a767c0431d9d3bb63138de29dd71c4c18d4ee98d0e011c6b94ee580861a1419f82609dc719a473e4ee1855e0f5a32cc6590c961ca276ec6690d1635e473e4edb808e3cc276ac5650ac217b2093c127049d3ade339844d1cde132415887409aeb011c142488d808a2232142c2851ae9170633c8eb689db13b42e046638d2a198a767c28f0cf60ce41304ec786523b1a766c67308993b1e338824e8f5b0c9c54444c189821b1a093c7ad024d3b16089820a9d8719e425486bc8d431a8425186bc9d6f127c22d43378d5e09ea12ec33704b93a3624086b09cdb06e47364e858992) (q (ReplayFast.packedGroup 6 0x3f84144804c86730134035828982061e3200ac0151d1d01360268289057717ac2f2875309e90a26144806b175e03ac6044289887a01dc5058bf900a201347df81d903aa076c0a6802117ee3c8411f8c0517d619cc6f5828918160aec19c8bc5033a01ec3cd8e291c6a3b3473784c918450ce66058c09047e01cc1e485e5079e177c19c8295084e2f3c31c863310510ce66058c090bca177c2f483390366150c5d08bcf0c7218cc4c44339981607642ef81d703062ad47d38bbb1742069c45c42bb809a3efc0a68f21180a37ac7e5428997f20f3c1e98e4700de128c60a8377178a0d5c4ae4077800a05340208077180a37ac002814d007a01dc5dd803f17d601046028023009a3efc15d8c0706720a246008dcb0f5e302c027806f17890ce603b82bb180e001419c8c0885773efc026870108c10a2614482bb0e851ebe57f81a51dae1f7a03bc07704f23f42111c22f044626723bcc21713411d4e3808fbe84f33efc380804c818f1a6c4264077800a01347df85eb0bca01dc13287011fc213ea03bc0c700ee0134002814d007e00f40208fbf0bbe17a43a98543020630745e08c290f5e147c144870104f230b46178779154d2bfe3398e7a8f5f30745e080a9182e372c6144753800a19d41e483d31c8e01bc25186a106823f640818bc1015230bc5e48c17064e0d5457f40c782062ff203bc04d000a053401f803d0082031c2478fbf0cea2ff45e0807700f2123c23a881f0a9a30840548e4700de19cc6178bc902221a8460b8e7b06aa1f5c3d7815e8d430a2435040c7800a05340208103183901360398fbf01c2013423a87c71f82031a177c23f007e0082026c04d018f30340818c2a809b03840398fbf03aa076c063804d004600a40138752809b031c0268bbf01c2013406382ef087a2eb4505804118392eb602680c705de2eb40ec81db176238fc0548c2d18122ff43348bb297633f8460280e917610bbe063804d05de2eb60358bb485df031c0268bbf05de199c063804d18123f840748bad185a2ece028881885df031c02680e1177e10f4505803f1f7e075417788811c5238d45d980c5056208e40544bbf89e62ed6604878d81d22ed2177c4691859031e02680e1018e0bbc020878c976f0484127478d9f7e075408180eb180a2ebc2798c0f0d1621a44408e291c6a35e463f80c4867303ac7f08bae85df031c07082ef1f7e07540ed8103184d0bbe63980e0818f013421e80e100e63efc0ea81db004600a4013802514160bbc33f84df0f8e117c063849d059a2fcc5f08bb685df2fb45df868104be0b3413183390539013607080731f7e075c7e88c25009a008c0148027004a1e3426f82ee8f1b07540ed80c7059a2fb45db867f0f8e117c29b84b68ea7304406382cd0ea501360398fbf03aa076c0268103018202fc5d982b1059a20dc3c68752976713245fa8c1085df12d45eb404d9f7e00141778e63099201347148bf502063042177c03f000a0ac40268e35047203fc5e5404d809a20ec07f871517b901360ed81d700a601440268bfb17660bbc06e4e6383aa0312612cc25180d35e626484df181239a46024c7f9f7e0ac4166823917d52fde0ea81db17ed30960298fbf03aa076c5fb8fbf03aa076c61280c1184f02fc26484df18120ac41668c051cd22fac41b878d8f1a08e2612c68f03aa00fc5f58c25008230147e7868f1d09309606282b1047239cc2324c238562031a608c4df18392fde0118029004e30145f584df059a031a5fac6670899097e01f825e84f30f541e782791e5e0aea3a1cc1517ea1d0c6084bf5982a1a8c76887011fa2128c3a58c0a97c314fc3ad8bf6973b2e746154ba782e607225d2c1b10115097e34082cd04bd2e865dd851f18092e7e0ea81d71f192e766118c269737001401a814c972f19d43504b9583ae075431f4b8d80be31fa5c5ce7f0d85049e338832d024d2d9e14786a0941707640ed824100e20082502c5eb03aa177c0ed80c5017e010427148878c3a080a414c1d503ae2a5c503821514851d4654b877f15590cde038833681e71fcc41440e18ea205344438b9701e603845ba805f175d221e07f80f901da2d9c02f8b8a8ea305345e78b9101c603d45d5805f16dd077e0198673110e3c020a6cfbf0ea205340ef87011855077e5f0814d17421d447e681df10963f8a0efcfc717c209047f7814d183a199c5d085eb0bbe13947e683d503b20f240ed828705060b3c7f380a91cfa38d444081df004210f4612847b14031a3c43441df8152305c1e481d507a600dc5e0834103be0c9c0568a0a829b3f3407e814c910f388c226487d9dc619a46bc414d9f9a2f843a8814d10963faa0a6cfc717c209047f78b9d03ae0a2c1438283174a2e6c5ca848d029a021c7ed414d8066199c24681d903aa076c010843d173e1a3c74688811c5238d4227824f1cc6146c18e814d17191d467e38be104823fbc7e681d903aa3fb443e828705061d444438b95174a2e9c5ce8b9b006619a42468469110238a471a844f049e398c28d831d171a00dc0a648879f9a3f1c5f082411fde3fb443e8287050603f43a8cba1183a30b46158c1701523b74248847b185230944438751185d21f67f685eb0bbe3f1c5f082411fde13947e683d503b20f240ea81db10fa28145d08fd1087a008401c82cf140202b453e4a059f8e2f8412085eb03b2) (ReplayFast.packedGroup 6 0x82a60bc0790b5206ba55ac6091569305630e8e5a982321942bc4643815a190a607c7f30fa117561ed85d4981b0cec1684c0b8dfa38ba368cbe11bc51b3e37881e08c871b4432186ce981318940384c018e561bac3bd495d84a20b4a09ec77f027924560b18be08bab0d041eb824705420afa09ecf85027903ce0798f828a1b11ac25943bd9bfe053a0e9c257068104f648a8395027a0bb451d8ad907e23da40558301018a321a09ec91506220d3418e8c09077a0fc409e8f6914762bec56c8b6316ba073c1ee8c0107fa02ac15185f90c721efc3e287c30eca1d643f98853057e0b14123866d0682046c293852d0baa14342878033102e074c6b043bd87da3da41de8aac85db012c1764915965e0fec48a83f11ed228ec56c8b5d07060f741808638922b0fec1f68a3b12ba1b8c1c183dd0f52209448a842498132da45c083ed1ed20ef61f882510dc63a641de8c0782720d02602c42509720f745074c0187ba2dc41b184a315952ff61ee836292bb28ec371843107ba25720ddc1bb04152fee23581fa97f31f340fe4bf7848a2e325f9c16d041d2fb63728d8c96e718745b942d982d20b625f5c05f011d1e463c887d097cf058c2894be181ae3aca5eec4090405034e06c80d297af07641898df6973b03545ce4bcf84b204e41a34bcb8ada16fa505c0cd0812282a5e4c7f30f892f1612c8d8c978304bc09f8020977f03145918a31070602ac6444bbb871a0e0c4ec4bb582d6083a598c6051661288635d8a2089cf114c2734bb3937a2ec61c68c88975f0e344dc4bad871a27125d1c15703552e864f7815b13612e76067802097372764595815514ad1b1e26286c6971b0c4c0104b8986562cfa5c3c26f01aa0bd25c2c12f004128161808a7e8bd7177c2f58a0509d12e0e7068cd107ad2e0617f8301155d2dfe01f8eb496f70ff45bd433982a2099419c4b7d83ea373401e874081cb39846438d2501ca33025bdc3fb15c92dde07b8c8696eb0c541eb4b73819a080a5b8ca3706c62d5a5b7c43f17452db66ef842496d7010422f4b6985fe2a12598c45309c52ad60a181f68bd318242f44a2184da022414e44c185521302505c61b040527361ff82029343105c1eb432b87de0caa4cec15b0c3608024aec36316b9245617f8301155a2bec56c8251054a375245dc4530a8d22e637a86f90cc121b61f78dcc84b70fb412d884d854a0b4237bc6f70df61982414c4091cb906a602881a8904300cc6ad48158d1e3a323f0c48d10d91ebe0038814875f1a0c1d742f980fa0be23c6c5111ef51e2e1148fae8f0b186c774475787c23c7a124c02f04910c3e0188d9a83a708f4187409983a60262346c3e30d191d4e0198ecc8e87017477c452180621482349c1b314410cae3048f1484bb00fc12e42e18d260b84195446783aa119a374c3e903e5083e314820e86bf1a041af42798d0609e2350c43d141501c603888208bfb011c2fe469788263e4a346c5fb1f6918e62fd86f11f6918ce0fa8fad018517a66e681f5013604c209ec3f1027a1c9c1a245e584da3ac225cc3db060210921d7c4570c1a0eba251c5f91f1d0d8e2fd8362841f106406d820e88c309c437d8e18884f395c100410b84063c0c08543d38c36055410043cf882a3c1a1dfc16b082e0db21dec3d1078a094416843b385e60bdc04d8f40876301142998f5486d71ba42184363815a079a1b0c59916610d3e1fd82fb054610941e0834f05c90d7e01f82cd04c50ce61b083b506bd0cb61df83bd0f150bbe1d983b10f1509e60228c5084d3222c31284a70cf215fc4e686050a220daa11dc605097e374210ac061022606c40c341db83b2076c17740e18f0a08ea026c06701b9012e026833916fe2dd402580f116d1012e026833901c201ac5be82791702019c5b6806916e61a6c2f285e90af2012c5ba8b7f08fe21bc1348697170a210c5c483630d4a05741a687e10eae2e1a070c279009a0ce45c080e10bca177c0eb8b7f16de18e4319821516f6122c4d184b9065a0ce40268b6f07920f3c2168828865b075c5c08b7b09161aec4d142bb87460a5210ac1d903aa076c0eb843b008238fc0108241122a237c4808295042a08444b683a3117509e67df82bb065a2e6c032827902990dde046808f03860a5a196c2bb087a01347df81d501c20ddc23a84a3093a2dfc5c18b7b0cce0f4c5058023007a00fc5b58b71065a2e1c33e8427110211a43588b850d1a1b04743870f1711109e7148e351cd20a2426482b101890f4e24e8b7b09462e0c3338b7508ea2dcc348886d10d22da443f8de909e601ac5b9869108ea2dd40ec81d7170a206416f805904ce11ac5b6834d03150dde1bb804d01c23efc3e382bb07a63f045c143d381c209e433a80e1000a1c0401e803f103e391c5c48b7116d601bc5b685eb079217941e98b7f09f63f843508b771fb20d040c98355064e272428385b116050dde0268fd6857701347df81d706ee0aec21380e10f8e3f547e94427971a109c2f585e51fc9109e0eb85eb0bca076c06e84f685770aec0268b8306ee3efc2f585e51cf2075c0a687c7173a2f9a063c05d018d0cb6290832d1b410dde026833905762e0c0708fbf096a19fc02084df1f92117a19cc0e11f7e00d413c4289806619cc737427983aa076c05f80778dca0302026c5eb0bca013413c84f4809b01dc21e8a0b0672)))) (q (q (ReplayFast.packedGroup 6 0x2ebc2f2826d190e0dbc74b8421167e16845e58c90827b0824796813d0ea21bb41ca8f1f12da25c420a831107e23da40628ee917221d8c77d87590e9a324c64b869f19311bb6104820d0dd91a7e34f8f9e985b221c6f58b2e910f1cbc3988b648ddb345c41f8887185a345c70d8751177e321c74b86ed158629845138b1b168e2ce460a8efd0d193c7e56180ab144d345e4438c2d17763c7c564811b06561d4468b8e7b1a413c860758c429a2f3a5c68b86ed86021bb268bcbbb14c22c6c5a38b3f1a2e30542d085709a2f29844ee81531635301664987611921221e3a88f851e42345c09e8ac314c2289c0558887074232243a88ac3015630143ac8c96980b1d4456180ab16362d1c3978c990e421cec34f87631925221e3a88ac3015608247438df716721a343df87c51bba1e9c37e8c8f163610145a3872f110e32640758c050e793c867c28f1f8ea237dc0624f1b801e00140614c0784ae301a78ac61d081a0802789c3f10e4e181c3bb4f07881a221a76ec6b308da12d25ddcbbb1db93c0e01c8340969b3c0c2d485a116993c0e4f5859d13c530b61f28f1104112eee5dd8c2c9df30e0425c4ee9818a2efc6444edd97762c6a68bcd170411130e15580b509853b5e1fd84249d9b11ac608c625182138fe06d8e3e9d2f277418089bc9d0f281454b4e8582ae054c5394e7981960bd26ffc24304820bca069c0d31bfd38f62628dd09c2309c417a4bf98e661dea0bdc6ab17f105d60bd8175004137fe17a8fa304ea0082613c6051c7920fe30586e1107d08263a88209184e39ec6fb80c5177e321a6fbc3f11ed135a60558c86977f2efc50780ad1595309e742839d06192d7e2d08b5e980b0434083850301962fec5994bc9823e31f25dfc0ab1d2d2ece35d870a970b145c2f641d387de04fc0e946d18c5237fc368486d9bba1fdc0fe82e502a22106132836c8ae31f3c27dc7bb03550b0e19583ef03aa18346b484670f5e2e14436423d89f607ec2628f4684131d4404a823d07de3d8c3648209168e2bec56c813d07fa27cc1c684b9104a1fbc7c180af1ed22d72104c77f012a2bac3a88ac312da25c411e8f890e423d8c33e86c90c1e0c341f781d51ed23e8459c80af11720b0c530862915923e1470d8fad0c6604bc3a0800f013e082442085ed0ae213fa161c2a3081603345b987cd0fa21fbc3d387fb0586041c172824700e6099454b86b505351bd625f84fb0dea3a1a5c0c417184d268618889a096e32dc45b9430d97020c345754bb182362b225d6c61b0b1637da5b8c7d3078109ae7818106847b1d4411e83f104d60254513813d134e283c55780c5146202bc5d84aaf8c162dc2186c2ff05fa2b0a135c26b012a0fc411e8e5f0ee21dcc364860b155e0c325b8c6e10eed09ae04a875107e208f43b9860b018a09aa557c3e301560bf41518b7110f72f24162406780ce060241cc05f0115175641f84e300823ad22adc4131c2108f604a823d0947289c3bf8a3a861b1d440628ac3159604f40568bb284d71d445758aaf027a02ac5d68c88847b1c9c1f880950ea20c74186887b01560bf42ad88391cf20ff45df8311047a30145e98c89198609ac4128eb5082e1fbc01e85d4847b39e405583e3039e3b34251823d071a27ca766c38d13d539e605583e3039e27745a38b3f047a39a241cc30d05fa0f8c06580cd1cf20ff47598839177f0f8c5dd86391ed22efa759c77f14ed39e64ee8e79167e29842d08e690c5221c43e18de302a21eec20b81ab070a2c6a2adc0ab07c61c9c0e7831d027a2d1c59f84a30f7e08f442c80cb019a29843148def1f2a21c458d8b4302a21cbc28585890c32156a43dc75115861bb63bf8ad8861b2bac173c77f15f509ae6448cc3049f3abc0028eb4847b102c3b482a305fa1efc3e287a91ba61fdc40b87a70fe6209417382e5047a041c16282bf0dde1bb4028866d004e093c3eb8de904d60c341a7896f10f53a662fc811f0b4214b2747c6291bdd2dc61f184a316e13a36398850b0b12056c2ad4e8789f61be433086d50d06138a742ca8505fa29fa3a8c6e31ec61b8c3a8495d8fce1e9c26a810909763e423a8ce850dc60fb41b587510e4a1c8412883ed12ba0b4474c82430552003401a8f9f0d6a0a6474387049d0b0fb43b84e7f8e62142c213c61b084d39e64ee8e79144d39a62fc8e689cfb3abc0028d8c9cf72b2419e8f889cf3047c59f416982d221c2739c5f907ba39a608f81e49cc731140818d2e981b017c03182f08ea330343a8433587a20cd41684baf975e2a5a5b4cb69152d39863718f1a981b30344424e5d823e3d3a606c095079a1b8c1f68c0d0ee11b9e1f687250dce1dc272bc6e30e09178e2f18e478166029271fc6fd05e938be5f088709bf711b40fd46c78dae1b1c3304df78a16109a6f5c72d1655377e23d8c649b430c441b641ad80f216a40d6407780ee0b3a6cdc20b00ce378a6bcc3ed027e02dc0f74d618116358401b81ee9ac300d40454d5b97c2081a66cc5d90bba13fa668c0a11d5e0b52663c73d197532fe0818cc698ff00d40464c73819a32fa62bc00701b931463d987be922b18a410589151bc530be0308186985b0e144ee4c2b806a0b3a3dcc7ab0f7130a60318f1281bf328462b80df19b1309e0bd8f52984b0a94605425b8dbe096a605c4191815308e2c58dfa9843054c1ae4c1d82a2) (q (ReplayFast.packedGroup 6 0xe5619d83948f0f018401b87868607017416f86630ffe0c0a6d3c05f01191a6e34d8e8a9b47369c23c8da29c473f2c21244519c4611427a3c1e31db3217c31b4eb787d61dc2746c5f10c263d3c3f1863697bb01a47e140ef8c363a32072c0ef01c928861cd8a208f5f07543d7421b84362f726b5c4052019326e1cd8f4697cf04b45f3478b87c21e2a3fecfb119350d3e3fe834e9a4f00cc75b43b39bfe0eca692c1511ad5065621981948c730f8c31c4cbf8c9e1af2570ced9096a1712464c8ff0b22229a454c40715c1229645288c9045222a2452c217043a22924ddc5a7137531de1f181e69887140459a431382560c4a61fc6150c2e184c53a4c3b8d06117a61bcd27188612546914bdd87fe0f4a5b5c0cd17b915e6312857889ff178427f40df81be30dc61f80f518ed27d626f8b6a8d8f34944fa8cbf18750aa633082a90d8d30de07180e9186d409617e8ac486870f2c1e18342a047005c00480c2a04313446474b37847e2cda5e2c3ed05a22f1416a501f8c1e1dda55ac3ef156926860eb89a0a03b1b8c789501b978237325e7c3ed04b22f3c19a8340966f090c1684a3f8be617c459b4a3d947a28fa189c51706253c763078b7c9cd719e47984d1182ae1cc46884a2d8bea17cc2f88a2c94371cbc50d4a6d8b1e16645364c3588122b9a19ac3ed066930ce2c7859916c12e361f88f9f0eed2dde3be8aa281f72ddc61a8e6b01f604146194b77971a2dda271c60b09c52fde1f78bf7068a0d0c11f8bc0935708fc4d54df986020bfc48e4313862637e24facd2501d203c46254007800e001406e49ab84820a523bcc3ed1e39088e1118779044626ac11489f4844708d41114779843a1de280cc67f08ad2dae33f8b6aa02f04e402449e98b4e27a280ac0650072023a790c141040134966608f211a49404e05780ab13ed27a62c789e8a02300e45f54c31827204ac5f04b8d971a323c07a8c4a971b03f40818c3096ef34945bb8c42967b163c2cc8b3c94f705b42d98578947b0c0451e4a7994f229ea541c3ef03aa38345c683d694f72a0c17e8a7a9fbf09447ef43618b460d82807c62b1d3926ee2c789ba89ff179c27f49e98b3227a253cc30105fe29e27ddc46b1f75155e309855686b310641ac500d8c36056c102500b88020ffc53b50098c0e39643b946ff84ee1bfc17a48418e3a2102803c40710213a1618386aa98af087c52843bd83aa0ef25d0c13703ed2e6e5d08b9a877b183c1de478d8c121e323ecc07b0fb239ba00ac3bb002a198262ac05f18ae0232033d00100cd2e867428ba083df2a4c545837b152d02de05b813303dd30d67358c3501f23152802c8df045625b2801c1b70415400600b801101b9005600a801b01b93ffe50b822b160d0c6e38b831a8ea310143a840d981b20bd2786c3e11e193fce56481291fe63e5a786c5f91e190ce644983389ffb1cbc5494ffb87be3bca7fac60d02663fd27a3c1651e8d3cbe797822b043e27f2797ca270426298260ec62918390c860e78f2f064207a2085c0cd02152dce2058b72946f047451b4ff9814e386a7fbc30710813fd605c81f09fe73eb45ce4ff18c1237420b4cbe102d200827f7c503021930860908f4e902330543e788110e5e3082355c2a307be1aaa610c30706fa30827f6c37d06613fae003801702953f9e5648fad02950c961fb8eaa85831fbc35583250581380e31481d51c1a183423384bf1c061b427f2c3f507ad3f8e136839b077d345e0538d169fc3095414b484187c21bb46b843bb8032004c06e42e587760c1442082e486bb0df41ae4f0f88063c3a5d1c59517453f6e1f081cf1006202440b8dd30b961d5a7ecc11d07c2073c5df832f0b961bca70fce1f0ead2efe1f0811d177e1d5a7ebc03d02891c6638c851706353f56371869f0ee13e9e7ea8fa7160d3f561c4837f16353f4e18c836e8a6317642984bf984da105470c48a1880e2fe43998157114137ae3978dea9fa3005c00480c09f9f0df4197436b87ea0daa5fcc61917f13f3635d8704946f048451b4fcb8f8235c27e4c25301060a7a7e3c23f04820a5a376c1230dd93f0601a80c09c27104c7094fbf88263d2a3b7c6e10edd3ef61fd8401165d3c7e0aa81aa9d0f1b847434339852e3c7c14e420f841e0ce471f4fb98c0e1dca7dace1f03c13ebe3bf8b169ebb103c7ae45d58c161b8425f85d49f4f0e0c5814fa387121092356c3c31bc50c8619383210d5a0afa797c3df1e5d3e4638786530e751bce3f586f29f0f0c8c15f4f7b881a1874208826d072e3dec3e988a308520f141e3836f18020bca7bdc397081a18747838201019605447a6cf4d079d0bc606582f09ea70bcc1cd8f4d87a2179227dc4fb0f85224601e88909e8f0c5c2f24f41872e0252797c7bf0f8a205c3f983c09e3f00e47c343c187760c7c15f43598f66205c150820f01b60544178826506b10ace15983c09df700fc774c67b04c13a5e33d82d29d0f1bf43844d7187c217e409181e4933b10144ce4d1785420b525e5c0471ae12efe3e187eb065d1d460ad861b06ba3d3410046ed9c3e0cc234fc2d505a20e5601f8e4c8413006400580c0827b1d441f8813d0c1e08243768415062207541eb82ab1bee18ca09ec2091e5a1bb41f887511ed203145df813d07263a1c643413d8ea20824376813d07e23da45df80c51cbe3cb420a83111dd2) (ReplayFast.packedGroup 6 0x320facde3078607d2352c6a50eea1b040a74c6b8756348202ac0550cc52ede0178e291c6a2edc81544e59aa233340758c4e88ab115405c84e48fb308a43ec463b8bfe18ea633c6171e4218da62ec04113ea117c3418776801b00346f24c31801a406a5fbc00d17ed0aa600682a8971b00345c64be1801a30c2541c00d15052f060069008977b00345e04175801a05d20b4c00d02d10b6600682d8973b00347174b8b801a3fca069c00d01a51bd600686f485870034161423d801a08f245cc00d11712e0e0068d5a922b003448a4b71801a2f825b7c00d173926360068b828bd300342f443b3801a0eca36bc00d0dad1bde00686f6930f00347d5413b801a04ea4bac00d1f411b5600686d4929700347cf4131801a04c23fec00d0ff924d60068e9491d3003472c414f801a053a330c00d0cc1008600680208f972e2c777465d92e218f232dc0630516117232ac6ab104913a6143902c83c7047c0f143b189d20ec4719464f801a0b54168809b0f9510fe152841503b7012c1eb414d801a076c0a6443d80123b2221dc77d0f062cea00fc85310910036006843b131a007a00ac1d10ed210345b8400d887a00340fd843f09ea18a432d86550c9e19747968014916b120424d8c5c887700345b74303837e3732006c00d1ece007a00dc413110900363be8303130e003400d843b12ea22d40ee80ad018224d245ac8b511d124d618189870a0a327c21d86e3126a0bf44a54975930e1414006801b12ea1b8c49a80c3060202bc64f443b931a0c0c4c38505001a10ec00d88b511d20304116896297730f94755499b9e323d2a4a5c6fd129512162cd8484931b1e0c3be897492f313342658c9492e33e2429c8ac892c734f48108d4e8c3f17d430f49559db235c24a3c48918bd24be38d86f28c3f08a430f49198bea08b440d48e38dc23d8a45fc6bb0119187e31b885f0f1505060a0863682171024085401f8c3e25c400f88e3116b25e470d48478bf21c746fe48098c1e0fdc7b184419ed21102379c3f50dc61dc2300c3f51e750c0e305830288831b8c31941e99ae21f24293405d904a12e200fc095108e077421e801f001a10ec0f48145037a070402e41e9812a211c4aa844112c60c1c4cd81e888830e5c48c422f8c0e3d620f4c09506f2211c4aa83e10c0207a4220833083d320246e988bf03d2211c4aa81dd0de608bc3ab85ef1ee51bce37181e9812a0de47968947108e25541f081dd039e1804327801f001a24bc13182a312320e8c1cb814512c60c1c20186f308820cc44018809102e374c2e58bbd056e07a2220c43b08821c6c38e88b513191bce5dc86f3065d2136371884c908f3dbc48c4601908e22fc08d8bb111c6180408e8c6712a925e6006801b1ed6030c259c6e31ec5017602e84b312f10e461c88d0498cf10ec2208727116b181c2a44847916a211a53dc30706fe1cc43a8499b8746246245acf09123122963138a7a8a87181c2a1484792e2187e3bf899a845f229411788bf044e3efc4b8422f845e08a47df88b48c03263408f88be8933354c69883291a311216114811f1e8d11e61168636860710fc21d8f808153104c776405d80ba10f418180a908f212442458dbe8607126402e8485091631ac21e843b0605121621e843b090a36ac6c881051a75121602e843d087611fc24c8c6b06070a4c3b28da2815310f421d80a91b5e125c6d540a9890a11fc6da405d893210ec4238d47197e0a4c67f8d95084210ec6a38cbf108e017424c82931b2a02a418186550cba25d439c877d12e2180430f4303908e126421d8d47197e0a4c04a40a988761d346dd405d9a8e11dc02e8dc50932211c21d8cbf0516360c14880a90526365467f800d00361c04633842106060ac415b8ca90dc2030a02ecd470932211c21d8cbf051611dc6c1805d0526365414880a919fe195432e8d930fae37a40ae8e93069a1cec6e44d959b4a11dc6d44d9385720a22482c5d91b99229645289049a8f10f46ca843d1a8e04146de484788ea1954327843d108e364c35e8dc09b2710f4423843b1b5a12346de4cff9b2e11dc6c9484788ea195432786bd19fd02a621e843b108e02a267fc43b197f32fc6d9847b1b8532fe24084771b6d31ae23a8655197d319e6e384771b71126624c843d087633fc6308c6708ee31aa67fc43d087633fc241848f1b5933fe21e843b1b6611f46de4b6f8c422dba3ecc11f19d5126624c843d08761f62632c4951bbd1f663ec8c5d08fe317a3ecc48b08f2319224cc4930931133e2678d42893310f421d8499090e36aa2a9c66d0fb1107e031841e8aa30fa478841df899a077a0d2c66b0349153e2a78cff0aa6352a2a7c5510a9e340a813c66d204d40be3348814a05700cc22746af8c0240aa350c0470d421aba816c1c301212e960308ba481c3014407044d180ae1c520d2c02d09a1014e0298025034a01ea785cf0b0a413876119863689f313e4365469b9c3a1a6a782c33f06bd1a6e33384951e09159e2b3869a89a313442264ae395c61cb45734f2f9f1a3cba40ec4a50ad606e440e502b87d61dca814c063050e023a813c2b91cdd403602a82dd01c13f2e03180390506023a232c477099619ac23280010899038634880e09cd3047c27d8e689f6317fc0c44e8b84560d8a71dc6230826082a2b8c1531cb60df42b847ff897e38ea3ecc2b90fb1))) (q (q (ReplayFast.packedGroup 6 0xf0c1b7856d06d9060e11f81ff063e051c1dd834105e205cc38d80890026007422d81eb03f2060c14d445b895e3f1a14dc6570482197c39c837283d7002c00c80bf0186075411f84991d52116c0f58e0d082e0a6a22dc0190016030c25f80bf0c1a07541208013003a197c122832307860db40c186290bda22ec28c43bb99060ca4644417380260c7c12082450682002c04683bf028e13f473681b102e60eec20a8472877708fc38d84990ca2002c1dd856f0a8e033447c88ff0b0e163447e845b1201151e328800b127a25042c3858d127e250c22dc5471d52116a27ec3410016004c046823f063e051c1208245077e3ac41dd856f06da103c0ff800b00321c742ae80cd11ea13f447e456f99860ca465e455d8016006449d893f09fb0e247af80bf19110d06178831f1355051e18f82f103fe157427e840f082e10540a343238016006405f8d6701850a6e4648900828f0eec1e1814711a2195c3288241047e0c8c2b7829a864709040058013003202340f98322828f0eec1e183410ca2090400580130cbe006439481471356023409a8323817e321463882498646321a0a3c241047e092400c800b003a02240a38e1b11b2030a1a0c3bb0016091411f801906822b2405f8c83191231c463c8327085513f62ae831f03fe1944120800b0486197c122823f00320d341b7836d0c8602fc6418c85172232243a2851b0cde14e429a8c79191615d43398aff0fae1f7c6f48e3702ba113c646847509f919be0ff800b0032190c05f831f19121d94648464383aa090c12283f707ad1576005801903fe325c05f80c307ee2aba215c8f1019a24da191cdf905ba24ea18fc00b003207fc1788393072e0e6c18f80bf11c6030a18fce1b001600740a28c7906461574215831f1165157618f894c8857047418f88d68647247c456811d11990bc648581ff048609141788b910646244c20783eb07ad0c8e0ff82f1063f0c0464342f185e2002c00c80bf06463484180831f12250c8e0058019017e075417886570ca2090c009865f048a08fc18f89130602344c215855d064610544c68a8303d6243c1938ce28abb002c12180130032105c0b58a8311560e1c487442b848209141b68eb1082e0c8e48683bb1bce23aa18fc40f08550bc60ff831f17220bc432b86510cbe09144868415131a0fac489877f12350c7e0058019017e0fdc0058019017e075417886570ca2197c122890d082a2632178c1ff0016090c122801905fa321c05f81d505e2103c1f483d685e3002c00c81ff05fa321c05f81d505460de41218245179a2f4448983db07fa12e44118ddd102e0bc41eb841712362dcc47542f1847e344c0f583ef19c60c8c487424d85fa379a0ffc1ff015602bc053824d1e82386c46d88e511ae182c3c0818911bd09360538e1b119507fe48581ff072e248c3bf893083ff07fc178891d049a105c47683bb019a330a126c24103fe347411f8d1517a6242c122834d06de0db4706824d0fae38d46f4888102ba34b427e84750d7619bc699424d805609347378d350ce21db469b42f1847e07fc68a82411a3a242c122834d05b610542f2836f05e21f9471a824d0aba34d2178c15d04ce34b43488e4b09fa34cc2538c4483ff0de418f890b03fe0bc420a855d8482090c7e3870105e50bc618f83790482091417888ed1f3a105c239c36f0cae197c39c42f1863e247406681f907762eac1788923081e0fac70642f19bf233020ffc31f06f2029c1208245047e23741df88ed03fe0dbc20a891d077603346658cbd049a386c3ed88cd1016190a0ffc31f06f2090446e890b047e07fc04482498d760a6a0ffc31f06f2090412288dd077e23b468c89290c361cac0ff8249123a0eec639424984820de412283bf11da242c12184150bca36440a883ff04021f4c45182f30dd61dec49841ff8026195c1bc831f11ba34642398241048a0efc121834d141a10541788379048a0c7c485834d048223741df80130cae34642398a0d0bca054449288ed1252186c39581ff0f9e1e3c124815d0b261572124c65100161f9471a8d911b0600ac126828904923b1c6a18cef1ab214fc7984d9186f202544914d83847e10846894a0d91da08fc48e83bb019a332c6628cbd141a057268cc241048a05cc498836d081e1dfc49148dd863e242c45688dd081e0e2c6ec891e91bb22b41c68922863f0c7c05380fb0016004c046808b06f2234635d8fc6863f02ac057837904823fe446d831f11a2368446cc3c31ed123464658245047e0fc41a081b113550c7e7fc88cb01560de41208245077e08fc4688d830112236418f81b102e606e446e85931a320c9c675431f87be23141bc8241048a08fc75883bb119e239406682a3197a0c7c00a4d839ff2232c1bc89aa9197242c05588ca86bb0c1c1ae4d818e4e37826adc26d1c81354e05780ad14210bde17b8dff16dd353e00780050181351e312846b1d79341e0ad837f0e6210146f84d058b1239fa67fc5fb023e078c22287c50f86200442984d30ba6149231dc6230c75303e60782c4997f02346224ca98c52378c6cd85e8985f145c0bb857a801330bc0048e6c993f02ac43d8f98992b104c7014bad88d615e23f1c5850a1618dc3f185268d8311ac27b41e98bf2048c0f4435582aa2eb21a9c35506a23602042cd0d06a6341a03fc08500fe0082006c09b007a) (ReplayFast.packedGroup 6 0x11fc6aa8e6d069639dc1c78d031a72357c678802f0222064c093402b8aba00ac627455d82063542194cd571fd2355c2408d50805700ac7f48d5684972acc40a402b90a2333402f802b193200d452787d7105a349c6a284ad0f8e35b416582930cda409c15c8d39005e092c6788329111a357a015c86f1aba35ec01590270a8f1c04165454181e233320d8c86f1a96040c62780650d2a03c407e8ccd193200d428c8d451aca355c2538d6f011a0a4c69c81b11a0639443f28e291c6a349a0d8c06f036235546e58cf08a330194123826517d209a42508d57011e02343348819052e06dc02c8d0280ab0a0c1668d291a3e3b4c02a8ccc89f31d7469c446589961afc34586670a32119427c883a8a331afc418880b0d9513f63b38d3889a312bc260c103189d12662fc81230a4d11ce1fb901e88b70e6439e445586763932069c41501a5114e3068454888316bc6c041db880a076a0f1c5f903c510ae0918846883f123463242d78c2e0b5a1e0c03717490efe3138c2e844f089c73943bb895e196a1dac287083d0e4e24084d086df0f7474543578db21302160c3df05810c861f1832085cb0ed4172435383ae1b42069cdff01a508f6312823c869f0994692434782722f3a1a0c3ef18610aa645c82a8864f0e145d14323875a0f0217dc3f51cc10b5e110882884930e846034243881e22120b9c1730be62dda0c1c5110b5a2eb20b9c5f50f06238c7b58a0280ef1f1c00e401985fa0bea009c6c91ec5002e00c800b1c360d041fb860f0881002e0098f670016401411b8f8a8017004c7b3800b047e006403b80c3017e05cc1218183190e002c00c80bf03060c8c18089670a0a323a121c077047e030c0058019017e20fa0b9c00b003202fc4b688df12560c046b440c387ea213203bc173002601dc061883f030609041248c84818701dc06180131ece20fc0c18243064e0b5c4a1893b0f022522193c32712f90b5e5c98b8f05ae237c46b878111c90b5e17e85fb07c61a3440d87a91ba61414412896d069e257a121c1831256247446689271246141417f8dcf17f901de121823f07ea1b8c16b401380320d1c03b8012868f3dac1f5860f1eb218ca1a1c0ad05f50d067b18172864f259c3c089828647248c3c0893085bb0f841b1418385ba060a18fc7631aad0bee17880cd0f210b760558fb6856f142c0f442b38726356a135c2b71041091630b8e5a84230bec21241db82b634120c0c60b0edd05ee2d08e68828f02ac0f040dd9ba60aca042c78316f5007630781f08027051c06e81db0822103c20986570026007432f873b02f624c44a482fd010a3cfc0c04085848202141ce891a82f7197c0ed840f0cae1cec0a380dd0822104c1fc82410026007404a839d073e06040bd88eb0c3a2434455872f02a6342416e82df13c905ee47588ab0e5e054c686408582f608440428d0a84230d5c1a98d7e82f7363c1a98d0c828f03740ed840f1ede244206ec24503b61044207841307f2004c00e80dd11da23c448388f311de0a8c18383df11d63c240c088a706fa05ec397814710060cc408d811d159223120a3c76911361ecc40b835b0ba2051a0bdc413081e23cc1be89070ed20c1c1fc86570cbe1cec3978c131a52343440b818f1de903760ed8411081e104c1208013047e006418f8957126225944a4817b123609ac1d180dd019a0bf46678cd319aa0d4465c8327036232d20bdc1db0822252449882a312ae0f7c2078965060e0744122841307f2004c00e81811182054c1918341019608445e1817a868310444a4840f12ca23040a9801d0026104c0c08241042233e416e8cb68423230400e821d0422265c472865d1fcd0c8e207896511820df40a9801d0026104c0c0830703a20fe45e38817100633ec198821102362b24472431f848a076c208832306820c7c48e4341864600740ed840f0026104c0c08411003203741fc86570cbe1cec1a0892111620bf4066821919810d0612080cd06820bf448f88ad043220421a0ccd319ba0d5c65c43238646076c20880130032104c06e8245081e194432f834112420bf40668cc119b6084c39486e911a50d0632f81db081e195c39d83230822004c00c841301ba03341a082fd1e12242a1a0c72f19b90c8e0ed84111e12243218fc40f082224e449b830707f222bc0a9837d063e203c79b431f881e104449c837d060e0f7c40283310236047456488ce85e3185c1108b6a848b076c38d86af078609143b986070efa255c38e898e848b1c6c4a8871d1f7226220edc243048a0fac0ed42bb891a35da14dc0bf01f509ae120823f057508262cd87d880ef0f9c0058243047e006403b8b3683ff1ccc1ae41eb8e360cc20c1c8cd015e236a0b9c00b003202fc1b58208828f0b7c3bd40c38482002c0098245047e00640ff82f1063e051c38d834102e60db40618bf7068e02fc0d88c89011a1aec3ae8c928187090418f824502e6030c1a0807305e207fc0058013123e060c1df88d10119060e0c182410486215a0c1c8f1048a24dc21582a308120bf4083886d0f4505ce061834100e6051c38d831f03fe08fc2078417082a0d0c4a6895711e210ac49b891f060209ac5b940c38682051c38d831f05e207fc005801d047e006418e817301120eec05f80c30c1a060c0f5864307860c8c0a584530a8107ae120800b003a09142d6814b0646)) (q (ReplayFast.packedGroup 6 0x14402b8d1b1d9e33c436187991bd203aa027c0271a3e01b40378d0300a634e40138d1f00a200946a280291d9e0a3c67881911a5201ec3cd8e290a42357c1ca804e80df014c69c8d55004e347c03780571a3619ec1478d291f8a357434e86bd09a23542037cd5500de352c0138edf1a3d014e0138d1f00a200946a2802902c2014c3f4879d100e06a403d8d550336340c037808a82c300940c98d4480b300946a2844d061e132c2668cf105963c1464c405380a60162089c7cb0cd6151a029c0531a96009c68f84f31aba03ae7e28d2880a7015c68d823f004e347c02880251a8a00a40b0874302ba340c16d834d01d6210c3cf805300f633c40c68043022601645b8806681d7009c24d408b8b56352a02bc057004f009c145837680a711f4029402786ee009c64c8d2901fa3542013c0251a8a2fa46f98d1b0ce6018c7e186a3185210541a6802719e200d4075884b05d20ecc6b788970116352c23a84af02ca3554681805b030d03ae01a80631f861a8c6148415004e354407586fd0ff9061e2a7819481d700d40128d4517d237cc68d86a31852018c0138cf106d234e477f8d4b08ee061c0dc80ea830f00d40128d45012212bc075cdcb1aa9009e013854d034e313c1dd888b1aaa0f042a74027804e2f747e1806309c9009e0128d45004e3b3c68d867300660da468181a7189e0eec1da81bd1aaa11d42538d4b00b6118c41d8e29089e147428d8d5f067a0eac2a88148804f0ddc1e080631f861a8c614841517d237cc68d8037048200946a28371062e008401384751aa211fc666809b1a52077c64c4027806e225a012c1a7189e009c6ab80251e52347a012cd2901d600940138d57071e35540d38c4f095a061c3c3854f0afa340c0158d1b1d9e0d3c69c4187804e355c0d38c4f017b0a440364027817a346c0d38c4f004e35442558d5508ea03ac6a5868f004a061c43f8e710a7a0e4c6818ccd0576347c120800d1a5221f464c4187817a346c6a880eb205e352a05ec027034e313c01281871abe14fc13c8fa5067e3b9405e80890291061e01381a7189e12ac09240eb834e313c5f482690942009c6ab406d8576346a02ccccd01d63542027c0f51931009e012888d1abe1d74012888d1abe009c68d8edb0a6e0492013cd39004a22346af8665008a01640d882bb1a3e0a1c6948c4f004e013c29b853b1eaa1324165902705721f6c71a880b11021b3432286b0809f01641438c4f004e34a40d8802517d235540368d03009e067407a8553069501b6120804502261a4c0d9806d06ca061c01086270472131c2994239808a14ec3d780c88363016402b82870472313a02cc059189e08e415d8d1f048200944468d5f008a06c41b385370a763cc47aa8a9b0c92192c2e285ff0e3a2e345444367804a22340928d5e83630704092c75b1aa9016601283b500af0aec68f4025804a34a2023c7611aad009602c8d4b004a355c6a88481004a355c17083671cee357c33280591a961a3c35881b11a360b841b384ab00ae333402f804710fe023c17081b11a3601640928d4a86cf00946ab82e11aaa06c468d848b085e0d9a24dc5ab1a3d122e2548d56824b0a0c5278d1e80b30b840d88d1b00ae33340128d5717d201646aa84f1024a0d9e3ad8d5e80b31a1c5f4857f09420d9c3028058890f1d8c69c41b180ae33340128cf1005e06c4170c55d189d08e624d8d50836300ac68f8d57036238d444082391a9640bc6a842399aae2fa42508c09024a1d546af41b19dc608e48138c9905620b2c26f8ed280af00946ab80571a3619a40d880e9189e12846a58d5107263b9c40a41b180ae346c0128d5719e200bc243802b1a3e2fa401d80e3193206c46a58c09024a357c81484f883631f1c16590270fae39c424540578d0e011c0128d5717d203a462781b10506018c3508d731a961aa402b8d5d1f9611d438a80e3107a32642a5825f05c20b2a0d8c0e9189e00946ab8d1f0c821fa4403849f004a355c25081b1051a4052254c4fd1aa9127e6a5848b87263542243c0e9189d00966a88025199a11fe0788d28804b009402f8377989e069e2ae8d28804b0ddc68d80251aaa12a476d85351abe069c14787591a71069e1bb8d1b008e00946aa84a91db60d9c2978be91aea069c6a58ee908fe354468f8d291aba2fa424386210ffd121e4378507027911fe34e8ec2804b2fa41bb8d1b034e00946a541a7808e127c40f85c104763b6a012c3771a3611fc6278be91aea347c67881a7004a01442438ef088ff2fa46ba8d1f052209a46a58d291aa211fc5f482691a9621bc4448d5c86ef354415d8d1f1a523ca426042bb805634a20d8cd390ece355473b875d1abd016674084ec805701646a2855d189e00ac6a5856f199a13cc6ae8d5117d209a46ab803b09420194123826506ee146424b8d5480b315bc666867300661574627802b1a962fa46a880fd193200d402c902705120b2c15887410992138426d85751aba1a540d882bb0916355c6aa8ed5111515d62b78ccd005613cc6a540598ade33340158d4b0fae37a402c82df89e6357202ccd510ade33342ae8c4f0056352c34a82df0362198c133848b00b20d346aa881d1a0515be0788d50869732643e382ca8327123c6a8402b8056064c62784831aa1064e01581930653351423b8d5083270ca433c802b08ea00ec798851b1aa2) (ReplayFast.packedGroup 6 0x63e7b3828b0696240c470830f0a36153421984350322065c16c8dad18c201940c785f712fe0fdc0d082151ac2343c1188157033225bc4b083971b49063e30c8769086610e419f82e1109e14940c78d3e85b3153428d8340842b0fdc56487af08ce05d410a41979ece10cc21a8c1f1836065c5bc41a19ece10cc21a8d3f1a76311c0cbc4a50b7906467b3828b0696240c470830f032217dc4bf851b0a9a3d9c0cb823104d225ba0cbcf67086616fc69f41918c32146c2a68191067a10cc21c8435032e068416c8558832318643b4843308720cfc170884f03210d2e3be830e8323064429243419ece16fa19ecf67086610d45f18bdb067a2f52187c30f11cd0cf624e85bc861f10cc21c860f07ee0cf42f8830f10aa20047b186c90682238c4c24341886610dc7fc84d6867b3d9c4cc42b982420cf2145cf67087210dc0e8821b0c36055415c885b10c21e3c3d587d5051608041dc87a10be217dc470896f12fe0fa47b4428b9ece10cc10e88e11592046c7c4871b0515007e2198439086e007a19fc439086e1da430c8788803f17dc269801f0a490b8621c843505c10cf638e828a866f18743c443299c9e149210dc61b0572395410d431f825205a2187cf3d1b990ba638e81e885c309bc42d855885bf200426b42d990b61eac29242cb887210d4399855e8587074421c84370bae1f5410042bb9e2a08041ff8972857310e421a81550ab10aa61f28e88851714a42e4852c850f0a941e2831705a2382c01f802084fb1d5c628835c84df10dc21c874880d70e0c1c2837f139500ce035881e806300c4019426b82ea082a134c3e91929097e3728e2084bb0fdc78e424b827a2c2a120c6211065002e0058ca8801b002c006407f801601fa11fc00b0d4908f6005864e8473002c1a041df80160aa20d9c00b17c106c60058bc08353002c5de41a780160ef20bac00b02e905a60058168834b002c16c419d80162e720cdc00b1715065600586f48327002c1614187801608f20b0c00b1171053e0058b828277002c48a413180160d4a092c00b16e1044e0058b6e81d7002c2f440d980161b5a05ec00b0ded024600589868117002c09d407b801625d2037c00b0da901b6005894a80c7002c0984059801623a202bc00b029d015600586608043002c01040519e2e1dca027c6231ef9011e3988000806725e4645403192c625e4267402d88323f92013c26f01b1009630587768003009c6ab80251a8a00042468d5080030004694402b920a082a000c2e11aa200041658d29005a347c0158d1b007208fc0138d570d2200946a2886700aa1f8464c8d4b199a026c1af82cd00ca3b4c75a84e1068100060138d57005a347c3488d29004a351433386b1201a220443f8ccd1c52293c6a58d5117de000440c82de805b009c6ab804f005a1a3c6a584a51aaa009c023402d805a013c0128d45004e355c33386b11aee21fc2648e711aa2132c43382cb193200c42528d4b072633346b28ed3059a346a018c0251a8a009c6ab802d0cce1ac46a88867193222047148d291aaa1d6c6af80591a3635942a0402d804e355c0128d45005a00c40198c9919e2346c1418ee504be357c16584f9085e357c02780271aae2fa412e827d1aba01446a584a5024901466a880271aae00942328d44809f009c6ab80251a8a013c627802900a238a45fa84c91c6a35442668bef19320b2c3b187551a72357c02b8d1b05120ac43b5876d09ca2df4062405786760d7a028cd29110200946a2804f189e009c6ab846901d2357466684f31402352a027c0251a8a009c6ab806d1a961a3c027888110d1013e0128d4500ae014468f806300de117467880271aae199c71485211abe013c69c81c3085e26d45db8d1a80db014468f806d1f96346a036c05700a2347c031806f08ba33c419b882f00e215ac694806d193200d42748d391c721eb2037c0511a3e009c6ab8287090d01b60128d4503be354202bcd5500ae014468f828700dd015e6948d5500ae014444a8d1e80af009c6ab80251a8a00d401b8039193233c468d851f04d5014e18b8f7880a3014c0288d4a80ab009c6ab80251a8a199c12540538576346c6948055199a014c80a4055804a35140138d570fc23542029c2bb1a36014c1658d29004e355c34880251a8a199c2798d5d103211a4000887f1aee37a426480551932219c6a840538576346c01c823f004e355c34880251a8a199c358888110fe38a46f481a5193201446a59015051a34a469c86410e8e3334681800d1cda33c43af8d5480a300946a28027139e355a027c027063d00260dc8008804f009c68f806d00a2014c0278c4f004a351433d80391c1e352c02b8d55095e022c678807b038610bc04886bd1abe017c34e8521199a1a646ae407b809e313c02b8d551cea340c257805100a6009c03d8d1e8117013c62780571aaa39d468184af00a2014c0138d1f1d9e01ee69c837306a22a3a02bc04f189e014c7078d4b00a2009c68f80251a8a01bc767842f00ae33c2037c7651a71015e7858d5e80a30144029c04f189e009c05e8d1e80a311d402b8d1b0cf601447048d4a80a30094194404f804e347c0128d4500a634e4027847d0926352c6aa8d290056346c33d8b66809f00946a280271a3e013c03d8cf100de0144089407b80a634e40138d1f1d9e01b2037cd5d009e014c69c80271a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e10d8f6b00ee1df44c28013042a3dcc30381f7026d004e10d80770026085c00d8908842b004c03b85f5086610dc36486e3042904de03b877d04363dac75b8f730e36181c13789911e9604dc04a83cd12b20cec6ea41f780ee1df40fb426f802601dc2fa8433087226144c889330a461f24346425f87d606c210dc0770f0601dc3be8972842b24cc058868d05be1f120d0c2ab02e901de7b3899900ee086a05ac0a7107d01de7b3801300ee17ec7b5897e80ef3d9c4cc87690026073c21c843703421e2413787bf10b602d445e807713260854109825e842b3d9c03b8993086e10e44cc87690026073c0d087890f7e02d445e826f10b6085412fc9031ece26642098629041637bc0a882cb12c1085621b84391ece26643b48013039e06843c487bf027a254c1f081e7014e0b744bf8f8f125a175c3ea8b7304be251203bcf67086e10e44cc87690026073c0d087890f7e02d445e85d70faa1d3c45180771316144434b85af120610341098b7305863c1c7c7894502a2032c4968e2d0c4a30042bd40b580263d9c112813d016906867b380771316266400986110c3a186448189930d2e144445e8225027a254c3ab811d0f861eec1c58c1712ee16b42358ec11e8a1cac0a8817f12c2101c13e40779ece004c21984390bf201dc45e811f044a04f44a98d710f86214c2d0852480ef3d9c03b8f3f12a501de00985f91ece26640e7871d024601dc16c884f12060cfc34b8992826f004c21c82e8816b1d5c4a94077802610cc21c81230a55004e7b38215133208547b388e1002601dc48183f7016a07cc45e85950516264a05acf67042a23847c48f630cfa01dc48180130b06262c2d08589117a264c7c28f9d0e523e443888ebe80ef3d9c10a82e1117a23840098f63016a25dc2c9859d1326262c3c6813700ed02d67b3821511c23e2438d8f6307ee183c17088bd002610cc21a877f12de1ba46fa898b1c362b245f8858913ea046c09489611f22264c16c872f034236c423780b485c33d9c10a80130b42262c72f895311c23e2438f8f630b2a264c28885a912ee160c10c807b200e258439b8ec085b310cc21c8ef703a210e421b8769066d0aee31381d5097e351c2f684530a2e049213cc083193601f40104215842a1df415d81f70025007e1fb801f075e09e400e40b5816a02e401042bb80261df47af85a7118501060208ea483ef16644c8401f808a22347aa84728027004c3be81f6802707dc00f80131ece264c15d82e1117a0b644b7821f12063e545648fad0252049216ccf67003e07dc009899305763d9c17088bd0d2e240c30e81d10dd21da4564811b1ed60b62170cf6705c208c44b742e19ece02a410c890285b33d9c2198439086e262c0d0832885773d9c4c982bb05c222f41c68385071625bc16c896085c3183c15d8f6705c237d44a942e19ece0e244b78f09122d0b666eb895285773d9c15d821b8efe25ba0a1c5110c12086c3938f1302862ad43e3854885773d9c0ea843307d20aec45e86e90c1e2b2470d82d91a7e27d47b142d9886610d40e08d2d1a5615842b284dd18b90aee7b382bb12060b8416c898a85c33a847b382bb1206187408d82d91316050c4a9857112c20b8429b8d31072e245a170cf670866245c1cb8d2a85b33d9c21982d9027a0ae44a942d98c3a3d9c4278ddd1cb625845b989451ef6245a15dcf6705171dfc054896e84f327d423941f79ece26640fb801f0f060a2c304843312e63e2405486e91ed62424461821d116e25c413c8d3e85171e0c0fb801f086610e421b897313223e2405485f10e362424145852303a2185c42787890c1e075421984351c362b245f28bd917be14dc76a84d9093a14ea054c6270152104c70d8ac9001a082a145c28b0466230a145c6970442242210dc60f0a221c9c0a185ad0a8907de0098994831f145c0bb812f1131004e009801f9ece08544704013831e238c00f80131ebe0682009cf6712fe10cc0098ac9026604dc094819103ee074460f8903036a06720fbcf67067e2662009c60f086610dc422884f043607dc009421b9ece10cc21c811b026e14944c5401f831e238c00f8ac90c2610cc21c8435023604cc09b8129034206444bd8525109e21642ac8151086610e421b819d11f607441108bd90f11007e0c78613086610e421a84370a0a17cc564811b026e04d470d80a709a6007c42288491002253c42c87eb05de0cb42ab8f890e361d3419841f79ece029c05781f707e624b2103c1a5040d06867b381a1131617dc4bf41a18be217cc4bd40138026135a0cbc4190226081a0c7c18f11863d9c3be88bc831f063c0aa8197118e055c46a84171839065e0c7815702aa065c0d0878302a223dc4ad84170fb906860aa821a831f065c0d08215031e086e192877d1211063e0c78197042a08cc2198ac904363e244b489710a7e34fa10dc4350872184c2ac88610f7a2b2408d81ab1f5a3e241fb84330842238c7528d22842b1df447341a1886a10e4309855910c21f540e8821d04020ee417085f3043a3c5415d8f6b1309065e0c78f6711c2262c4cc8f670656254c0cb89610342240c10d896f081e38aa0d0cf670656254c0cb896107ee105c00541978c32101c399815705960df41838f50831f3d9c1a588e1031e146c1fb81911c3627d4218419187ee183c62e801d008a09e422f867f08e5) (q (ReplayFast.packedGroup 6 0x343c18275087602bc4ef8439059e0ece0628c8e859f02bc7c48f630d920b3408682c3153201cc59a846b0d7612d425b853503210b362f987a50f4e1f9c43b84d50b9e18da13ac77d1589098643a895d10ed07d68128aec814b378c1e680a503e905c605b89b682cf03d4622414d84c6010c01f801c816f00d41d940a18c4a118c792408f9c362b2478d8e3080630a940a6400d80623d241b5800d0062023c1f3842d0826001c7ad8e7d016d00360068bfb0062023c00680a0811f00c404a83e7085a0f3400683e70dc6023c72b40b787ce1b8c37982d505a60f3422a842881433d643798e5719b219dc23886bc811f0a3c168408d9ef20492030c167089d0036030803107ce003434b80071e12023402f8e831d5e02842268f3f04c102360188061001a1a5c00384f307ce02342d984b70a1a1c0435b845f19a205c40c1408d806201840068f090d2e0f9c05b869d0e021af4047867b05a239f41e68e2a801b00c41378095011a003403b83a8801b00c404a803107ce3ce4030808d0c561b8c1d486f909e6189438686bd1da21934047867b0ef238540068fa8811b023435d80b78dc61c32050c0a11d5e0b3a046c061011a00c41f38eab18a90236018809500620f9c046828f0e02266a046c06100620f9c7ae827f05321c3416680fa80c302340188275016e0f9c04a81b703863b340304275811a3c24018408d84ea02dc0728d4f0c4a3f0401a84c70d82023213acf5b0061086e2358580829b09d410d814d07ad086e18c82770435119604581cc88c7181c6e843038bea1212049c5110a85023e33a8e9680cb193470b4061812618940728035011e003c03080651d7a220c60883031f8111860448eda82f311ac441405382f2014a1decb0f0e5e2c02033c06717590c6e49a83d7077a0c6c2bd445d896212dc01d8c3a80d301a402f829c80730a94606808f007230aa05bc0b70d8d050630b814105e1113616a8681059d0ef638c83d683bf1ae47f0403186d600c437386f30e4218040b081df08e23a8a018c0b707ea1b8c37986011ec61c6c303878300620a9434f843b0a0a113437e8fcc80631e0c30086070bba17642ed86f30e361b8c7b180b708761414226846b09ee0ef40038e7d187600c21dec8a5077911361b0877d14522d045848b3503d21734226444f8b662eb2226c5f50b2e2552220c307023a3fb221cc5a713bd096605e8258850b181c2204259854a0fb471382d1178a1c146a78259050910de0b08471106510d62d389e688672d6408f89e6877b3e741de402d854a00b2218c1d9170910be01d8045038d0aee30682ba878321942c042898fae0a221dec06b074e34ba035c3bd00d60f02210c6b90e090ffe1288dd487cb03a462243c1871a0e244e443bd80d627541c58afc877731b420f89471b550ee6200840b11510ed62838505169502962ee80a4876700dc00e43af89da16020b3c17102cd0e5e3718e0a872b1bf45fc43938b32169c4f6438f8be20e3a0bbc3171fc9044e31384191bc6082c0bb8112871f17cc5ac40b7816e12cc116822106ef1df44ff416782ce008205bcfbf016e0ca611b823304fb1df44ef417d831e35e40ce812502fa024449a827c816f0ca405b81699f260f2c7ca816d01a205a418f8f7886530ca41b4c237045a0d2e3be8a2886531a5c116823305c31df44d4426f881e3d2a134c2690efa2aaa134c3531eb2181c371824d06d60d2c1f58f5d1e960f34168825104de1df45ad8c3304d109be3be8a3884d3141413484790c2a2d84596833f162909a643a87a905ba1df458a424d86a60fac3078369049a1ba46fa8f731f122fc433e87290e1e3cb47b58f591e120624520826904422aa2134c0eb000209a419482ef05ae0b82126c35307d63ce430783531eb20da47b5825d1e5a0ddc39e826f000209a4194824d05dd0dde0c480eb13de086453943718efa27c208ac017022a3b821b4c60f06a6104c45b8fad02610d9e4f48b5f13dd04c63148ec502610d96136839b1fa50d4e7b3835283531c8403681611dba37ec2368ed300be13d400e84c703510d761c3811d0d9d0d5e1eb8eeb1f110d4e1a98b430efe2d920cac4bf1cca06521a9c783033d0a1614282f4833f1df45a240bb8b322b3a02ac19f01861a141fa86e11c1600fc15281d7017610647268fe508c21c4c05e835700a90d463f783d907fa0a8c7c386aa869f28e46b88b60869717d42f98a2e86873aec6724341968a1cbc58c433f860e0dfc420432986522b5a19eca910e5e2aaa19bc419054a0fcc05b802b032e044c0d285e31bc500ae0b181290055079e1f081e6865b0884282834285bf1ae413c8fb2816f0fcc05b400380060b7a194c72f15790c3e50d8a3885ef2dac77e8f9885df2be43978ae284d309a453a42e196b61cbc590401380261a9a16fc0130c8d000e009800285b30f9478842cb8b421262018c03112c5096e05682250a06167c67f40bb8832075c37283ed054a096c7138b75017602f45eb82f6858701e47f7400b87e6002a145c40306b90a1e08984c284fb131c72340eb96561cf4443800081ab0354075426f844208cc4d742698e5e295210dc0d9050d085673d809483ef104c314826904ba378a09bc6e30c52075c0cf860b107e12fc2718e650d06391405d816103be3cc4236883480ef1bcc37186e70e4205840ef86b30e05) (ReplayFast.packedGroup 6 0x1eac00e85bf0e521c3c1118f5d030a344458283031651088e5468303154d0076009824d0b2214142f98c3f0c6e21cc3d98ddd1ec61b6c0a683f70da63e2402c81e91eba00741918a53149a0a2c52c401d9ec61b4c7c483f7003a3a420f4c591148a05044ce8785150e2a5406586fe81933d8c36986db03d23e2200cc019019208a43be801b1451032600c8013015217cc3be80c90c26164400d82448193006c0cf40198032004c05480c90b2230fc2f982230efa091608387a910ea141431b4223802602a406485910c560fac3be8d53018a32442df85c30a36181c23a8f730ee61b4c724853500b231e464586890d6621ac649420983ee2b4c0ed8ac083d31c7c23c80588193097c0cf83eb0efa2b5c51c8a750d1a1efc6ee8245165a3d7455540a981521b8c7b180c904523efc1a540c9802602a406486010c0e27a4379871b0dc63d8c7df877d14522d04285811f03d2117c584850100ef01dc59a40c99f7e067a054c6010c0e1b8c7b180130c5627a42df83450152088c08681551a0210f4064877d145208245a040a98c02181c009862b0b7e27a43718f630efa02a424c86e31ec602a4009815504de06146804345833e1b8c7b1825f0c02181c31585bf13d21bcc38d8c3f0be63cb43be8a3914ea2d8457c811f08120d142808b5300ee2c540a4834f19ee1f0c26588531d310d16633861f02a62c546eb8b2c8647396c61a83d28517055c398828a86071c7461042ad87ee0f3c0f182ad03610bce1e883c7068906860d089a0859b0c8c355400b882e002a15fc4170263183c7d68131159105d6068817484eb164410e8f1e84bf08a410e89fa80bf3eb463a8ac88027004c02f843a84073b4c14c414b8efa279a009c013041a004c0a5900f0aa2394a0a5c14b00be04320fbc77d1491052e02f85050c2e00342f9801300c602bc0c3877d03ee183c7b18f891c3609747d68ac90da6408c0f1844f00b2052a0fbc063018a037c6438f8f06021ea421c886283c71bec70841878efa05ce3c18a9880c71df43c18ac480bf3cb4009401d882201640b986fb0d6a0a6417a82f300be3b4c1558063003905e60a48c7882e7397c12f827704e20ea20a1c26d10f20f3a086c77d02171e0c5314107889228a206fc783145102a6114821d13fd026604c89ad042e269204cc229043a27da033c77d138d004e13a801b002618ac729800d172a0974404860f1ec63e2470d809f0db61b4c014c625014239942f6844f02c211c427f4019845208741bb4013802600a42f9801880531df45794019802609d41f5800d0efa271c23f8ab10a0a00a450a80a9149a185c70e801910e500a6057850507d61a3401487c50f522bdc40088750c0e38743ba85cf1e4d00666ee8e5b15ce3d745434013802617cc006804d04ea0bf404c80a907d617bc3b981070a2218c431785c70efa279c53580190216029c0b9807300f200747ae8b4b0a72019c06f41078efa0e3a04cc5f30bea01d63be8a32809b1df456640298a0a02b408f830303c6173c2e687c50f86200442984d5090e149a009c77d001a043456682a305fa279c13a8435030e0ed43168507002628cc0ea80a90c1e3d8c7c481f702861b2436d8b6b161e02843e687cf07160f7c26387ef0f7601341628b5901ee04840d740139302279c0558f8f07c611543df87c50f861b243d387f310a63dcc75b82bf0c0e05e438d8b590866032c2938e99020e174c2878753005201d404c8013106d061e15182fd028229ac0548a331f1e11543e187a90d92214c43a8f731d6e18dc303871b0b9a2d642198526821b1df413a849f05ae080c08689b3015226a2086c2750efa127c05782fd05ae1414315839301523d8c7c484850d920b34161810d0212299c03980cb148a061c35d819115c2365a1c9c2750efa127c0578505001a0eca101c49f05fa0a8c00681dd08aa03143648f730c0e14141c98919019602bc31581790b8a3282026c183009a061a100c46b0812080c10080cb02a207ec0bc823f0351128625d80a0893f00344df800d0a0a0fac2d381411492104c0548a111aa6127c560842915020e7455c8757067e187c3e28ad30b9e20043038f2a893f3d74540449d964a3d74551449b9bae2c92243c6c9090d126600d83eb1eb608bc37986e3092627fc5388a53067e29647ae8a4489271b9c39081610e1102c634680b110f50bae0e782eb1f1d122e20587691d09028e30384631c7a028a23cc16108f107de0fb8a6a890f1c6c75b44858b4e26ca23fc5a7138d053e0bf8053029d11e6359870a888f169c2d1859913c10c7e2cf8446828308840a042cb8e3a0b2a099c133063d119e309846688431b7c210446f83aa3fc2220c3e108810d9620a83648573168415c42a9881e0aa20ffc40703fd0e5e1fa839684d300341344469854a0f3a159c4150565119e2f887e288bf16447464019844200620ffc15703fd049e017812688ab0f8c64f43c18bea11e20d3c3f7034d0abe1fa86e30eed061e38f8723030d028e05182ae835318941e041439ec61b4c36d860f0c023e243128143032206a213ac43b0a0a09d2227c3f100da1dca224c68d1589111e22282b8800711242238002830f05840c343298efa2bb213ac32904e911361f887250ee110b60b08530859f1df45314275801a1e0c13a877d03e909d63be82748587169416682c284eb))) (q (ReplayFast.packedGroup 6 0x215bc585056d07ae40281ea87a71df452943d18efa28221e0c77d148909f63c1827c875f1cb43988b1c86af1df45a0421d8dc60872030c51700c103ae1f080ea81470f540514239865608e2143c5f91cb9085e30c8a5a829f105c0a74201888e2d320ecc3eb1d2106962a6820082ef07640bb402d83ae00b20cdc01915b9065e18e8216820f0c740834099831a02620b2c625075d058e1fa8fd4822b076408a412d9e5a006200ac2a3002904660b2812c805700ac20c81d71592183c0cd83f7025218cc155835680573fd40158163050e0692015c419032e082c094802b0bc204621dac39b1efd0dc63968731143d0a167ce83528177163c05d4185815a06120edcdf70132004c14287831cbe076c6eb827c83b70dc40ed8328875b12fc59842398c1a1ebc11c438f8e5a2a5217bc3d107810a1618e820d0509085e03b828505ee3a7c1948217042a0b8217bc3ad201d0a16083807705ee0a1472f83291bae076e3be89ed03b6276a194c77d136502c61f180b085ef1e0c13e82859bee0262083c1071e7e08040838f6b01320dc2100c2011e7e041a122c0750efa185c17b8acc8403041c7b58012833f0bf475c41078f06067c3c183291bee004c00c82850026041c10b838e820f0ed41228a3f08760fc430b877d1682041c2cc87bf0f52377443a8201188618da1dacf8500250ca63c18077059d00661e980191e7e0e7200cc329003227041d6cf6b01310ca600c878315b500661da8df70f06006203bc78300ee0eb419483d38efa2b7a194c55b06510f4642f8f988033270c00c8ae8875b01dc1d683b59ed6026403343ad80ee0e763c1832886831e0c1a040778f0601dc00d834087271df455c43918efa28621bfcb7f01f50d163be89d286831df4584427f84fe1c1a0fac72d068101de1bf87830ab60e442fa822d0efa07d400682691f36163c1b5901d0de610ec5a0871b0a0a142c31b88750f56148c222807683eb1df41c88ac503ea0d1436483f11ed21dc43ba844d08761c840b085051232032c29843918ab60e3e7c2834a86ff1e0c1f8801b06db3da404c827c85df1cf40008ae30e620bba1b3c58f0b3228d21aac60b032a2aba1a8c5a30b322d3a1a7c0351d690d161518454865f16bc2324323860e100c35584ea862f16bc5d3426b882e09aa08cc3c502310c0e2fd8bbe857b063415e42f9800a0512174c3cd07a20e6c1b642e38c0e1802161c6070e3e0aba10ec607043907a6206872d06a904b618b812d0a2506ae2ce8b32815318640ff873302ae02a20a1c40d1bba226c7838f15019605447b28c010285034e08e81ab03d2034a160ca8b060e2a4a075c1230e3a1e54215404781d60b0439e8047165d07a60f487b685831cf46f58000857b16541b342a987f60f6c2128825039e047418382a8856b1ea463b81e10b960d42154c8050f5207940f0832f0662172c15e82b505810a2e1c38e0102e509d61d68750828710540a1414d87ee183c7b6814c80430be41538020848b1b8c24986f2846b03bc72a8d6a839b07142b681cc82730f84786871d0dd904ae78687c90855008609581390041088e285858905d1023e7b3808e813b17dc6fe408f848a088c11a863f172a26c40e88f2d1eb6097470d860f138a20247b18f89137a029c20482a3019a027404f86db0da60bf413a89d9011e27cc39780291736331a13acf630d923d6c4de83e9081e0aa41eb89f313a20c143b48ffa84c31c243858b971d4508d67b3823484bf01ec3ba4235844608d4379871b045e27ac7ad89a7012a09bc09e837913b23fdc4e8423584463cb411a89b1048b006c1114235937a088c11a813d13a108d64e2840903a208d44ec837f060e27cc397861d0916227c3e6880f0ef63c1c171835a846b0fac7ae89b884530ff41bd83070caa0432111c9dd0efe27ca10ec3f50eee3c4c34f4177854a10540bb4211815e02b44cf40d381a61d5a0f4c5c90f2d026600c877d03d2006404c8211003210ec3be801914d6004c5ad821d161e397c5ac81db093508763be80190132004c5ad8a6b07ee29ec24e4211864a10ea0f4c235043a2cec00d8a6a8133026400c801b087506160558aba8133061400c809908760fac03a820903d2397c3be8b5903b60e4459242098efa29aa0f4c1550b221df4587878b023a0e2c27d4185802600643be8b5a82e70e1c1ec8424821b0f6c1fe821080331e0c00c40d3823a13ea064c505028101ae03583a719f902a67128c22803b1bf406940198152004c00c801d064a08cc7cd80630b4e3d8c36d86c91f12183c0ea85f30efa1414057863710ea1f9c0b984d5097618a4732807b02c201b40fa82c304c211b459a406d84e238fa00ec01300323e24315801d043a18d4564810d1c9238ac20781850e7a1df453a8d1114b100760098c3f015200643be801d021a004c0cf85a700323d8c3698f890c5603245848e5f00da16fc0f48501166a1acc236845c83d32d047c4871b1762119a064c5f3071603245a0812106061ee413a40c99f123d8c36985f300b207a428080c9166907a60aa863718ce21cc2048ddd15da05cc3c280cb03c500760098c3f1ec61b4c7c483f70be618ac1268591003a397c03685bf0a0a18dc4398ddd03d20e747ae86b51d221cf410483231b160bf4526401d80260fdc7b1824d0b2230fc36d8f890be618ac282863710ea) (q (ReplayFast.packedGroup 6 0x3d4a018c003006200ae19b802a806300340018031168e29dc56c83892016186c10f8a7b09722cbc4118ddd139a032c37e8f65155900c6006800303aa0fcc1528b4714ee3e2410f86e301860e5c53d869f04aa02cc0188b2e80073cd400180511f0a066a028c051064a000c0994051800605040288f85019105060018f750267045c7c2809d801a3eba028c00d00a21ba47c28b1080a3045c7c2800d160629447d380510e6209d404e412d801a2e22064c00d160603245284117801a3e145834051801a315a001c0030c1e2b247af8e1b1f5a01447c44099801a30b2001cf350132000c083c00d05cd027617f83fd043e2db450540999e6a000c00680990966238c5238a691f123d8c057871b0d923e0c3f88853001a3d7c564809d14dd026617f83fd07b2087c5058ddd10463e8a001c09900063c240838f350217003454241079e6a0034564812907d22fc42a68e1b1ed63d6c78d818b1e12290c7b58f5b0c1e0fa45be8f0917e20334006854d1bd61cf465d815b1525000e4718002812f1fbc166400381323d7c7b3800d1592046c70d80a70c1e18643b4896b14c22ce45758b3f03a21034066850b0bee3e247b188090c021c6c364809715860f7c17e82a31de60b1418583090fda1fc46ee87f70f12214c102819f097a14ac0ac86ef0005032606682348133026478480c88133003404c409d82360272064cf350177003455640999ece2d1a03acf3f00e901de39180bc80cf16fc6754063897e3ab2018c2a5082a390c05e82a5082a390c70c82770062036416840578dc60abc1528bf90d3d01361c58c16805b18a40eb81370baa1ab41aa40198dca0eb2009c6250329003600987830019004e02b8df7013201347c2827c801b015c009800d005a013400c8062805b1bcc37183350059006600c8505009a015c72f83f1001a0db4009806717e60842006c7830019004e3c1801300ee0036006804d059d003600685050033013400983411bee10ea006c0571bee397c0268013087617cc05d8063001a1bcc37186010dce08443908f630bbe050412c8018817702ec02b82211f0a076a05dc04d00ae37dc21d80af056208841d94057809a004c1a0404d9ed6013402b8e5f00260b6403b8197073e3e140838613034a29b4104850506ee0bdc0fb82fb04a20f0202bc04d00260f4c7968076809b3dac02b8e5f05b2065c7c2839f002600640d2810707d6013437386f30dc618043908429079a2f14216404d844228b419682fd009a02ec06440579ed60264009834504423dac00980571e5a1804134858f003217bc0a085050efa2c3a02bc22107d63dac009805702161ba47c48f2d17e23e4400c800105ae0ef2085c05700260e447cc87bf1bba0bc4096405780260e4a028c12903ae18a40ce813302d2027c08b401380ae0144085805100ae0754009831d046e08843078f891ec620247af8e1b0cfa1ca404f8e650c520b3a028c057002608841198051064a0ca2028c01300ae0fa40f982210aa2075418e860f1f123d8c70d8f090cfa1ca4164805108260f0202bc01300ae0da203acf4b1e120f340b140578026015c04c822d05c2004c11682210efa0fac4ff8cd70746282202bc18100263dac7c6836b173e037a009c01300ea015c13e8e870131042e47181bc80af01d402b806304d21bcc37186010e363d8c30387830295015e03a8013063a0ac40f3843b015e061c02582450c1e0fdc7c48f63029a00ac33e86c90da606c4329872900ae0d9408586fd17660d443c08360821701d408585f30a0a0c7431b88750fce080c25084d48217185c30a810a840717cc2828353187e18dc4398ddd0efa042c4ce8783163906c67b186d307ee10240d881e304e21ad4101424580ea079c21d80af0a0a0ac41d94211967a1e04619406780ce0bdc30b8615041a042a0c3c075030d079e743801280eb3cb4009c78300ea09a400986f30dc6180438d8f630c0e052e3be8a29056e2d02084c37b07b5037e305814a80eb004c1ce801300c60f7c17e82a300ea238c7b1809908761b2436d85050be602bc16b82c50fea20343c984d5021212ec065827d0efa3e241fb860f03aa0c7408580a10c5221c40f9811680eb004c03180670bea3e3c3df8ddd05e2037c03a81bd813209f20a5c6290baa065206fc01300c6019c05582a305fa17d47c787bf1bba0bc422a86c900ea10ec28281e701961df40858f9701be1e0c58e833f06ad037e31486070d5a1dd203ac77d1ed20f2430581810baa0654314810a80cf0d2c3c080de8027004c7b5809900ce3c241ea80139ed601d40de8f6b02960c94784801301320dc20a5c3eb1eba02640628f0900260b840a581cf07c2084416e87bf048a1df44df42458e7a0bf41518b9919463c3c75389d6837b3dac0de8075845e3d647ad86f30bde1c6c1348613001a3efc03a8505048a0b741b3814106ed09163df87a91bba21d41788a6d0c6d01d603a82b70efa2d620decf6b013209140de8013064a0dc60a583290a0a17cc16b89bb028106f61228f6b1592097404a81bd0d8d052e04c814a848b3dac1f58eab07820bc412287cd05fa1ea41e882dd14f90c3e1b8830e848b09141e8432d848a0cb42f98074865b091403a85050b1e0502122c32d0489103e1518f0e881318245d041e79b9e079a175c2a305d50f6e1ec8ed687ab1df4543433d867a) (ReplayFast.packedGroup 6 0xd404f8418838f1a5c01a809f17e605b406880d706423e747c981cb038e0e941fc808b0712082410382e704aa0e441b280eb0ed20c1c12c82b6871308ac04f83838efe0942190c0d701a21a5c01a809f02da3e740e3808b06420ba21aec0350d2e00ac0308bf301260c5a1a5c1e50bf20dc2190c41906331a5c01a80d101ae022c0158bf3062f1dfc1ee820305c60d5c17f83fd1c4500d601a816d1f2a06cc0e340359f2a0c4c34b8125010600d46ed813d02521a5c115841880c305b42178060862309441b7820485d30b9c12a8391067e0d920f2c3dd06de0794184812306e101860b68f9501a2049428b80610af211c47ce83bf1e460efc5f380651e61037e09b80de85bf0c54184837b073909661f081cf054602ac40b87bf1e1909260948269045a0a9c11983d3085635c411cc7c107b505f609e817d085a367a10bc2a10546302c10441d583aa0eec20f88b483eb1cc41c741d587760754247847718d1075663184831b5d074e7aa84591bda00920d1c3dd06b9068660c8322833307d41d78b4483273d9c12c4117845a0c9413a40f3845a084c13a40d9841a0b2204bc225023a3ed404b40298052090c1d4402987d2183c3ba86d30ee619f47b581d50006386c014824c812f0c1c08e8fce805700ac04b8383019f1dfc1bb40978056064c1bc809707a2023c1c482fb062204f474e8d9f170208e204bc02b01e604f47c281a0805704a40c9832900560fb418e811701b20adc12a80ab012e0fc401680c5019e0c4c7ca8f93024a0f2c12440cf840e0e44397873d069604f4067830d0b2632bc72f85ba819f022461c81011955025e09e831d022e3cba015c20703260ca41bc8199012e02f4797802a817b1054136816b1fc63d341748319019e3dc416f80bc8057066412a802b056e02ac510830d03460b9c1f0832d0c3a10340a187bf06c631dc6b881e1062a17241b2811b062e0d2c3968593084e05442f283c51ed100ae015831907ea10fa04bc1930652081c0cc81a305ce025c0e981931d1e0ca20e9c20904aa0f841038f2f065a2dcc3e687a906c60dac18a40978412102c12a81cf0ed20adc09980ab0546025c19087cd0bf60c542ea8f971e5e2dcc19641a3827a06867478f2e8333027c18e811683270de40c683d507a20e341c582e70622081c09e8d9f1d3606640d181d503a60fbc096841717023e740c9834b062a085c2fb885b0f563d3c38d842903421792216c0d9085507361898f951f26073409283cb1e0510ae094822b045910a623983f70d8a386a006c00d146d106600684a285830034160408f801a023a208c00d1551011e0068046849700341254409801a3f720f7c00d03dd0ffe006900a87e700347de43ed801a3e9a1eac00d177504f6006813c87a700345b443d1801a2eba1e4c00d16550f0600689bc877b003452543b3801a2b921d6c00d14390e7e0068b02873b00345914393801a2c7a1c8c00d16350dde0068b2e86e300345ab436d801a29ba1b4c00d13d50d9e0068b2686cb003459f4361801a2bd21abc00d16c50d560068ad486a300345a8434b801a2d0a1a3c00d14c90d1600689fc868300345344337801a295a19ac00d14a10cb60068a60865300344ee4315801a2ce2186c00d16650c2e0068ab68613003458642fb801a274217bc00d16210bc60068b1285cf003458342e3801a2c5a170c00d13b10b6600689f285af00344d342cf801a278a166c00d157d0b260068a46858b003456542b7801a2b0a158c00d15a10a9e0068a8a84fb003453f4275801a290a134c00d152509660068a0e84ab00345134251801a28ea122c00d145508de0068a30846b003450b4233801a2a92116c00d140d089e0068aa0844300345784211801a284a104c00d15d5081e0068b46840b00345ae4203801a2bea0fbc00d15b107ce0068b5483cf00345a441df801a2c2a0edc00d15dd051e1f1814683a3026c7e040d38716034a0d2c3dd0de2089a010c25107da38140108cf282cf34840b38c8882770034575822b142503ae25980eb034a04ec1e183cd0dc60b5409b8d8c834b12cc78481a5032d06f60068a1d04562c6a0d8c00d1ffd069612980d91e1212cc0d28f9307860f340d5c6e305a1069612983530dc60b4c05382e3034903ae00680d91e1212cc7ca8f97008e03ac1e6882a81d700341a98fa70dc60fd4168824701d50696006877f167e289c0958b0681d700343008607094608ac59f80eb160d03660068f09096604f479780d9034a06ac37183fe83570f341538206834b069406cc3ed07423f241a382490d6a0c5406c41a583160f3409d4197801a28ec1158b46832b3abc363418b87fe2fb47024187801a2afc3998ad482d30a4c1d2409f800609342598f891ec619f47af86591c36183c0ea88e30053202412e809f0051056e0068eb282b300340d58b3e829700345024141801a2c1c38e8b3e81ef314c6c480f7193904ce006830c8253003454b410d98a636142478d88819300340648b3281e700341c48fae81df03cc08640c9801a1dfc5aa40b3801a3ff455640318c06000c733824c80073e1479a8002803b1c5c37d87388007003400e8003013a1544583401d8006154400e402b97f209b41cd81df01790076001802b00620fdc00e877f001a2c6c5308d07102607cc42e80ef167d00760018ac91f5a04a400e405184da)))) (q (q (ReplayFast.packedGroup 6 0xe741d9839f059a2dcc15182fd015e0f7c60740f7821a0e1407b407380d63cb409e8115012a0de47b5807301ef187472d87d311461f3c3dd8153081a401c39781ad01ee1dea039c39d07660e7c1b38b73024216840f487cd0f9e0f243d587bb05720c7c0d78443072601cc7dd411584d2043680382a681ef092c3758bb280d73cb405d821900d6054c1bb406b86ee1014035810d03f901ae1c28405027a3dac3e687d10f9e1ea43fd87bb035a0814101810d05c607cc16e8bb304a21bac7ad819f03ed003e07b8153031a07e474e813d0056063403583a71d96027408a841910122b240078e30822b06340ee811d0685027604e82e6821b033410140f786ee1dfc1c840dd803e0d4a06bc1cf07b2035a056c0ad08a1035e05582b48193101c04b876901ba0782063c11d0156338c4488c86814704f416e82e68143367c6f78f2e810b04f4174406f813e00ac0948419060208ac31c84010175019605780ab046d018e751818880bf017c104840b040d017e20083fd0405007e00f81d708c6131c404807e803f007c03f832500ca00d4313860f0322018c235805f00de02141d586bb096a02dc092843109de1c2a02fc07f00ca00d402f408580fe0c94031889d08d611d400f8191005601942a6806f01ae021476e84b50d760f4c13d8bff1b1236146c38c0301ee314c6bf8efb0202031c5278d6302520a9c2b3822905110216037807f00c6227430783f700ca00d431381d7016e049441c85170862059426284ef1f123e443878417029e1ca4210811480df01fc031846b0c1e0fdc0d4823f17f5018e03f860f064a00d400f808f0056019431381d70b8a08040648f891ec601e432986590db6069c05082c70aee05fc0b883a718b5007e03f81d704760aec03f860d0c4e075c0318515097e01bc00f84e280df1b7421b806e80ff01fc042802d046d021601a8085044a05b2042c07f00ca028c042810d06123e74117839d067e0dc2086c36b0145021603f820d010a00b4086415983360bfc173410d862a0bfc1104085806a3e7410680a300fe019408683e106d6023c18a839d023a1bcc04283070e360a2a086c36b0611028e03f8065006a189c0eb80a301560c2c1e082c50c1612fc6138063056214240868d70814701fc03280350c4e075c051830b07820b1430583e1023a12fc613806303c20564158417b823e0bda051c035014605b6016808e814700b405141598a1204363e188530595028e1f181cf00fe0194184811d040a07843df87a9104a028c1068f9d062a0ee416f84b8814708143b483eb044e3d741ce830706fa101c40b835905460882048c0ad015e064a03fc0350992023c032807f046a08941718091184a3e740cd839f08163efc17383dd06de0e0417f86f0812301940488f9d073d02460328235006a1324047822506161a343d4882505c6101c0488ef905cd02461f5841300ca0b8c2038235006a1324047822506161a343df87b307c603143b480ad039e075c04a83790116205c18283d701221cbc1074091861608d40cd80a305fa05245e482f681170a841518c0b033501fe03f808b01223e74106810c827f2b1c17e81da821b13240628035011e08941f083630f7e02b40e7801b0722082415b8b93081d034608580a585fa09f2048cf9d006a1324047808b044a0f841b187c30fd601fc0488391012724bc2204091806a022c03286270992023c11283e106c61f0c3f5822f1eb21bcc04a85db0e363e441bc844106ce096c0bd839302a2086a045c07f0036095203fc0350992023c032841d04620e1c1068f9d010a01fc10882ff1c0d01fe11880ad03460bfc08340659772083403280350c4e075c09e8d9f00c23e740be818f027e04cc0ce812501221ebc26380a5011e07b411885630bda081c1b283910ae616843978d9c80cb00d409e8ac91b3d01861958d9e8093066c1088d7106c1010e0158316806b1a5c01a85b10b66010c06440459f0a027a021c69717e600d42d885b31f3a01847c983f9079a0f0c7ca85af02da019404f807f0116011476d8049026602340498043038a0a3c61b4049813e094c55786e31b1a0b52022c69717e600d42d885af0b663e747c983c3079a0184032809f00fe022c04980450356027c55780c5009240643b8408d813e06c41c4813b032e06f4183825506ca0adc3b48258808b00ac0e080450119024e34b8bf3006a16c42d785b31f3a3e547c983c300c2019404f807f01160f2c015816d024a3de40e081d3011b1bcc099810c81173e4c1e58f95006a05b404181bf011901fe015824880cb1a5c01a85b100c23e4c1e183cb1f2a0c4c0d98349027a049412b803f1bb610aa030c1d71f2a00d4030856109e613b43b5870880c301847c983c302da189c2c085db0bce145427a86f904bd01867c983c31f2a3e7401a85b30b5e16c434b81d700ca3e4418981b31f0a037c09281cd08ae070c19d901702fa031201ac63d0d2e00d47ca80d101ae01847ce808b07120b9c1c8830700fd022e7c983cb1f3a3e540e3803502da1a5c0e48f79074a020c092407f813e0954173802b01160d940168139015a0c52030cf9501ae034434b8035013e072c030808b1f3a0ba2030c697039600d404f825505ce3e540e380d100560184313809305d20d9420b80530246400c03f815919e9072e0e5835d03960c647ca41cb8d2e) (q (ReplayFast.packedGroup 6 0x4c00a8075003e004c02280150966023401483d3054a058a046c08d05ce0f7411a408d87b20f8412a4029803e004c00a8045096607bc1538269044e10ac116812904720d8a00ac045054e09f4160822707be02bc03783eb0052023466b81d9017603cc13a80150215023611683eb04d20b0415383791d5604e4079827504660d8c20286070f7e3dcc3b98ddd0f6602ec05986db0e3e0d6c5b98f0702c2099473c810a805300a404a40459e7e04f47c2842a802701140468f6b1e5e004a00fc01f00960236022802c80db037c0c040558406035c0fb404b803e012c09e809f00271b84305836b030217542f58013008d012e0228f091e5d007e00f805507460e8404f8f2f008e1894025806d07ea02346a78fd10126106c04881c3036e020c18d40938dc60fd437e80c3054a0a0411e82f481230e8c1d0809f1e5e02346a78194811b1b8c169828d01f501b61d183a1013e031403280fb038605a46024055803e025402a806b808a3cba02ac02b027a027c02183f50dc6348402a8c8902ce0b540718e8319850156015813d013e010c02a8d211a9e3abc66180f11a5d015669086fd01860e5c1298d8d05ea330c14183e4808703140328c88803f015401a83530006010c0cb81bd01d61ccc062806b012201b41d0801e80db015401a8353000603ac0358091041a04cc09d80c5037a065c39984070ed218a40d8830700da0de439e808d17521dfc3038255056e0f8415183231de60544364820b07861dd2036c055006a0d4c00180eb00d6024406281bd032e1ccc00fc02b003d01ae18a822b046d010e02a803506a6000c0358383027a015401a806d00e617e40f287bf0f6604f401580990086083c06740738efe0d5a036c05507e604f4303860100da046c185802b0c721022036c60700aa00d43008409019e0dbc1bd83f30f7e1ea43d98825021212e409981f7030e083a035c13d00aa00d41a9800307220c541738255040e0c1c0e783e101461da420387bf102e01ac1b286070c02085c15b406b80aa00d41a980030a36021202ac3eb1c25007e39e8ca4801f01ac00780b700da01543078601031a01cc1c8832d040e024c173813d00c204b42d08ac91f5a1cbc097801f024a1cf42df8cde81270c741c8837d065a0adc0c683a70126082406d8cd481270e44103872f031a0c741d3837d0ed2007c1a9873d02ae0682039c073070e08c409e818d074e238c12e8cc280e708c409e809680ab01b4035800f031a367c09e8055012601cc11a833506160e7c1c083fb0c7200b41844073812606346cf8073075a0b3405583f3034501ce0538345005a06346cf8072814f06346cf80930212209c3dd88250f520fec1c382a9034604740d2836f014e0ac416286e109ce013408a4093831a367c09e82b704aa031c173405580aa06346cf813d0126025e0868334812706346cf813d070e0634703406d80d6003c0c6806d1b3e032402a82ff01b2024c19b83b3012e09a206cc13d066a0564153809781b2030a049c3fb0dc60fd40498247012e0d14116821101b3094c089804681270c1c1fd86e307ea030c16880930421015637183f5031a367c09e8391065a0954173837d060e01541048403012e091c168809385423f6c0494097860e0df41f08fd91a2e025a02ac05501860c541238302819306346cf813d026603dc08d830701b20adc12a83df039e02ac08e80c9040d036618080d880db12cc036830101531dfc0fb406d8266022c0548f891ec601b419640a99ec61b4c471860f089e09740f1406d82661b4c07b808b029a046c06e830706fa081c0c680a911420d943758059170e0e9c138806c82370b9c180830a816f01ac00780b70dc63d8c0c68d9f008e007c08bc15b065902de035800f016d0456122830d04960e4c1548ac6821b007c02340b7831a02dc164832d066e3a6c1c08301027a381a05bc18d003e02dc6cf8046816f02dc02340f787220c0416640b786a608c40768ac9040e0e4415b811b0e6602dc173837d060e07fc1ef880f03d63e2205bc18d06561cf415e85bf1b39022e0a5812880e70314643806581220194162406d852a0a5c05b88be80d7003c035813d001e01ac0368f5b0de63d6438d85ef00e63efc1a283351c3e1102039c06d1eb63d642f7822f0de61c6c7b5800f00d60cdc1ce839f075a0d9c16e811d0f86214c7a7801f079101b6036800f00363dac79680f680db003c0358f6b07d6073c0ee80c500da0b2419a83370682404c1f182dd1e222e4c3df840f077901b6007806b00e60e7c7b5839d05ba1f0c42987bb023a06140ee80c5003e0f24045871b050e0d9c13486070e461c7c7b9873d013201ec0b08ca3009a01b45d9813e81170fac3b9860702560d9a039c00f00d63dac039830b058a0b743df87b3003e07dc0ff835480e7003c0358073054e3dac184868d0f861eec1f5810d023e0bdc3038f730ee61b24369805900da022c0cd82fd01610436193801f05e101ce1f18f6b03ba019406283eb031a0c1c1be811d03c21f0c3f583310e361dcc303817880d701ac0c6807307d63c447b582251d5603de1648345066a0cdc1a083bd05460bf405783df1ec63e24564830706fa1b2438d811b1e8501ae112806a80e73d6c7df863e80d701ac10a834480d7104c6ec8116801f003c10c813d1e5a01ac7b58073045e181c7b986c901ee) (ReplayFast.packedGroup 6 0x9e419783388043010c2ea83ce803b005404582a5043900560158009027a027c0468015003a0cb4042836502820b9c6b881230f7e1f0c3f58333048e081c06180c50115007605d8045060200040b78c9b0152001e152800708d1005609e809f000209541808193045a0a9400783cf02de05dc003c3f50dc608f2000c0010b7216cc00a8007083200042dc85b3002a001c0048f2f027a027400085b90b6e16cc00a800706a60024797801d044608cc06f8a2114f60d9a00ec13d02b2006c17f821104460d8200dc25504460d92003c0010b7202da000c0011eee003c00080950b620054003800107460e6400d845b01a1006e04a845b1eee0e8c19e401580060932003c001000e070c04a4007820a03b407f80010012001c07d8c3d0e1a1f1c02c40078b6a30f408580068003000401c805b0b6a16c400a8009020a03b407f801b187a00c437e801d1f661cf4014401d803a1ae40198241006a115c03a8c5e803700c400480eb0736006c00380691d5e03ea003c0071cd603ec73e803f049d006e08280ed01fe30f200ac05b0b6216d400080150062002400d808300f9006e36380330dfa018a00ac01500b616c42da80390002012c1d0802100e20a6400d80fb06be043a010c0211db60a6402880f501d2046c03c87c704fd01466268c4901b2312a00ac05b0b6216d401c800107360054025c29d053e01c476d802180a2012a00ac03900b600c40008009002a008403e805b000200e400a85b500120084018808381f61b1c0038e7d1cd600fe2ff80e280431ae41cd826d052a00841ca8262804300fc07d40158d6a0e6c2d880310012008403e8015056609b40da873f052a0bcc1bf83ce80fb03ec12786c680433f7c176802104e6065203cccc501b6332202dc03900020024035802b1cc60e6c007404b988e31340678c48808f01fc04f4039801200e4023802f805e3cbc09a809e808f00e42118031008e00247ab8a3c808f084c50140399ece0f4c04582a5027a058a000cf67000100be0048ac91e5d0006000808b07a60fd401c8415001d00060048f67005e0d4c0018f2f00560002017c02b0a9a070c0dc81bf001206345648f2f19fa33940228111069a014c02387370ad21cd4696805b00f6057c69a87b10f6a38d43f4815d1a3a0a0c68a802f204d011e041807d076a0dcc099828307ea1b8c49a82d0808b00240254001838606fc67281b919fa04447b3818d06a601e40008555008a01c41b9804680f316ec28d83751a5a01e469982911a2a049c4498d3680f3036469740459ece070c0158d2c806b042408980a2803b03dc0804015808a0ed400e85e48013083400a80310c463ccc01a811f0b7216d42d880090e7a223c71d820b003604541e183cd01f204140928cab0106074475a85ff0dca062c16880791ec1049653c8beb202230aa01ac11f006a00547998623006208342d881bb082603aa08fc63d002900d600a80951e6600c4106803501d71cf400d8029822a00a200dc73d05de000417f8198802b083400d801507a603ac06e854d1d1e011a00dc20d003604ca068c1f5000101460288d4101a23522028c0db00a234ea08dcc8d01b6324a08ac19904560c3a089c113006208c40474113843e27da086c10d0efe3d5c102410d8efe2b32085c1890c7a1bf4784826081c71b947b040df9ece0db2064c0c901be038c6a640c99a7e032469e40f7842603da084c22b01450406512821f13f103de1158a5e81e704a405dc77f0175014624a805081c7124402840e18b3a014206fc48d00a1036e244805081b3120402840d188fa0142067c47b00a1032624b805080af0bb402b402187420082062c61d0285004600882f8814b3a7409e40a394ba084c511407988c22f2a032c07900a1016605184f30e1501360ee80c500ca089405e811d07160fac7ae826f07c207843e187bb009a01443f586071ee61dcc369871b00b20ccc35980cf18fa320405280d1019219a413b81af01c231ea067c689017a0e2c1f0811d044a07843e187eb0e360ccc28d87bb009a14e429f80c9035e32b4653869b1af903262ca87610e9632c439b8410817b02dc112813d013902de121800e80c3018409e402980520002059c39b0179029e0fb877f056d002e005800e814712d40ea805081270afc007407f801e01fc09e80931bae3a72049c13d00fe024c7d68dd71b3d024e20b86291bc605d4105407f80fe3a3c007407f801e04f47c28dd71e5d01d62228051812601447b3830c80a301fc02880a300ea2a7c11282ce80ff01444d1863b00a2028c03a8a9f044a023a028cf67153e028c16780b303be07cc05387bf016e37743d98051182a07fc03f40a7814601d405981df07c2029a05bcf41153902ce6eb800e81633f447eb407f86a201fc1a340a786c63dac0f340a39e6a024c18683e9001e3d7454e40938efe024a04cc639076e02c204bcfb1011d024e7b381f28123367c63c400d801a0b5c17d812306d10036006817b046901d67b3824480a33d9c1c94045882a0142014c02901fe04046cc402998b20414637401587ce2fc40074013869a0b6c23a86bb04da324c642869104ce37a443f8d7d10d2320c2fe8c8a801f003c009808f1bee005200fc77f05b100560478f6b06520054180836b07810056047801511c60b5a00ac08f1ed60ca417082fb06f608ac7034013803e))) (q (q (ReplayFast.packedGroup 5 0x2e0018e1b0c1e0fdc004808f04ba18cc78d84c708de1dcc7b1897100821c8c38f807b02c207ec6fd8171103e03240328c4c80133cbc014809f1d39001e0048325005e001c0058e8f1ed60134047400b84de0026003802b001200341038231001607dc00e801b0d921b8410280af013203bc0188203002a0fdc06a82ac80370034005801d03ee00241038231027a0b8c0c68f63018e00c2005c01b000e007c0058030803f00240068207046204f4171805f04060bfc0b988250f52077401683108037001c30382af05860fd403b8056801b00240c68417012600c46cf80bd1f3a0d4c30c85950e5a30740694009801a00243bf81288013003400386070c02397c04e877f06523d7c1cd80b300be082401a82b70546001c7af80310156073c1ef80090ed2006c3fc87a90fde1aac7c3814680370adc0038f5f006200240b58769082e3e5c06585d505ca0c542fd82ea801b001c30386011cbe00ac012820703ee00747af8031032e006c059805f001a017200dc6070c0207dc72f81d700de01b4102400d80aa0b8a003c003082e2212001c07f013a001c00f800f0006003400d8284800f000c0078417000e04c46cf401f8006003c00381d7003e367c118808f0f5e183425f862904d602e422983b103e1007e003801f00e6003c003807f0006048400681491f3a0d4c2c58066801b024c0014007801e001c03f809f00060274006801b01b90036001807f0012027c0468007001a0274015805f0062109441287a906de0d2c0248d7101ae04dc158400d976a000a003c07f0006003c04f80348007000c014813c800700e40468f2f0062000c1a9800f0056001c004800d007e04a2006c3ff084a20943d4809d1ae201ca003c00f011a00c4006814900a633941d5803f02b60ffc003836f028e078405a8020800f003c3df87a9104a109417f8107018a007437e8027000d00fe1738365065a081c6b8861d0f7e37740628b6b041100e604f803e800700e4001803f95923fac40440399e5e00e400d82e680733cbc018809d044601ca014c06b014900560278029027a0c940278015013e00a40158c6a80530c940238028806700cc01840358c520282019c11d017900c620c800f005f3d0411640298126367a012c09705b100860868314803b081c18081f6802b08341e98f5714f100260008f77001d0006007801d002a0f4c1cd8009000205bc099802105fe0fd4371802b19a234c466180e9188a022407086010c0e0d82010c32d0412033400783f50dc605bc1cd802b19a2330a00ec009005d00560078015005604f404f8001023200740b7839b04da001c02186e100420f1c15580e7004a) (ReplayFast.packedGroup 3 0x31e4659809b01820d3c75786e5021d00160008015001e0eac0068033000e002400d8005010e33a4620801d8206338a002c0030a3600040068007001200c400a800f0756006c011800500660194620828d052631fc01d8ce119da338c0488ce70cd202b4780401b806e00f407d400f800200340198007001200ac672800f007a00dc0b3400f800200540038009005600340198ce500223aec67e800f00360d4c0aa81168037060c001400f80ca32fa000c001005603cc0038009001e0e6c6904007800e003a00ac0610005003616c808f1ed61dfc194400b801204f404f800309662b2430783f700161b84557853f1ec1)) (q (ReplayFast.packedGroup 2 0x1bf45fc829a8007000400a8005001a001c0048033001e0eac00d8145002e00441d380310896000c80086fd17f202fc05380ab0025000e000800d000e0024019800f002a0eac002801b0022112c00180e511220064058401b803601946208da719c632cc0788ce880371aec674801d1882020467180fd01e2) (ReplayFast.packedGroup 1 0x7b380b7000e002c003800900061b1c0018001002a00140068007001200cc00783ab0036051400b83a72002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23588 : (runProg 6 (evenMask 217) (s23588,get4 s23588 0) p23588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  intro h8 h20 h60 h64 h80 h88 h103 h104 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z747,(R Z5073 u20 20),Z747,Z747⟩,⟨(R u29 Z1557 29),(R Z6450 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u126 (R u109 Z2358 109) 126)⟩,⟨⟨Z177,Z3794,Z177,Z177⟩,⟨Z1017,(R (R Z5326 u20 20) u127 127),Z1017,Z1017⟩,⟨Z1824,Z6911,Z1824,Z1824⟩,(R u113 Z2555 113)⟩,⟨⟨(R u8 Z371 8),Z4234,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u8 Z1215 8),Z5589,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2041,(R Z7300 u80 80),Z2041,Z2041⟩,(R u120 Z2867 120)⟩,⟨⟨Z559,(R Z4617 u127 127),Z559,Z559⟩,⟨Z1419,Z6002,Z1419,Z1419⟩,⟨Z2241,(R Z7576 u88 88),Z2241,Z2241⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z786 8),Z5138,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u64 Z1624 64),Z6542,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u109 (R u103 Z2410 103) 109)⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,(R Z5385 u20 20),Z1042,Z1042⟩,⟨Z1848,(R Z6975 u88 88),Z1848,Z1848⟩,(R u113 Z2604 113)⟩,⟨⟨Z475,Z4322,Z475,Z475⟩,⟨Z1310,Z5674,Z1310,Z1310⟩,⟨Z2156,(R (R Z7423 u80 80) u88 88),Z2156,Z2156⟩,(R u126 Z2979 126)⟩,⟨⟨Z576,Z4910,Z576,Z576⟩,⟨Z1453,(R Z6070 u104 104),Z1453,Z1453⟩,⟨(R u60 Z2258 60),(R Z7680 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3361⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5202 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6749 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2490 49)⟩,⟨⟨(R Z295 u72 72),(R Z4118 u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1117,(R Z5453 u127 127),Z1117,Z1117⟩,⟨(R u109 Z1905 109),(R (R Z7070 u80 80) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z503,Z4398,Z503,Z503⟩,⟨Z1354,(R Z5737 u127 127),Z1354,Z1354⟩,⟨Z2183,(R Z7447 u80 80),Z2183,Z2183⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z607,Z4966,Z607,Z607⟩,⟨(R u29 Z1483 29),(R Z6202 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2292 u124 124),Z7776,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z933,Z5263,Z933,Z933⟩,⟨Z1765,Z6841,Z1765,Z1765⟩,(R u113 Z2521 113)⟩,⟨⟨(R u8 Z355 8),Z4171,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1158,Z5521,Z1158,Z1158⟩,⟨Z1970,(R Z7188 u80 80),Z1970,Z1970⟩,(R u126 (R u120 Z2774 120) 126)⟩,⟨⟨Z537,Z4495,Z537,Z537⟩,⟨Z1385,(R Z5842 u127 127),Z1385,Z1385⟩,⟨Z2217,(R Z7493 u104 104),Z2217,Z2217⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z692,Z5014,Z692,Z692⟩,⟨(R u29 Z1506 29),(R (R Z6318 u80 80) u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2318 109),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R (R Z5087 u20 20) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z6462 u88 88) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 Z2362 109)⟩,⟨⟨Z187,Z3821,Z187,Z187⟩,⟨Z1024,(R Z5342 u20 20),Z1024,Z1024⟩,⟨Z1828,(R Z6935 u80 80),Z1828,Z1828⟩,Z2575⟩,⟨⟨(R u8 Z377 8),(R Z4251 u127 127),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R u29 Z1260 29),(R Z5607 u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2083,Z7330,Z2083,Z2083⟩,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z563,Z4654,Z563,Z563⟩,⟨(R u60 Z1426 60),Z6022,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2245 60),(R (R Z7635 u88 88) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z790,(R Z5147 u127 127),Z790,Z790⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6602 u104 104),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u109 (R u103 Z2423 103) 109)⟩,⟨⟨Z256,Z4056,Z256,Z256⟩,⟨(R u93 Z1077 93),(R Z5403 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,(R Z7009 u104 104),Z1858,Z1858⟩,(R u113 Z2614 113)⟩,⟨⟨Z486,Z4346,Z486,Z486⟩,⟨Z1322,(R Z5692 u127 127),Z1322,Z1322⟩,⟨Z2160,(R (R Z7432 u80 80) u88 88),Z2160,Z2160⟩,(R Z2996 u124 124)⟩,⟨⟨Z585,(R Z4920 u127 127),Z585,Z585⟩,⟨(R Z1463 u124 124),Z6093,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2262 60),(R Z7705 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3397⟩⟩,⟨⟨⟨Z87,Z3674,Z87,Z87⟩,⟨(R Z904 u20 20),(R Z5221 u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1730,(R Z6784 u80 80),Z1730,Z1730⟩,(R u113 Z2506 113)⟩,⟨⟨(R Z299 u72 72),Z4124,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1131,(R Z5472 u127 127),Z1131,Z1131⟩,⟨Z1924,(R Z7076 u80 80),Z1924,Z1924⟩,Z2734⟩,⟨⟨Z508,(R Z4418 u127 127),Z508,Z508⟩,⟨Z1358,Z5756,Z1358,Z1358⟩,⟨Z2187,(R Z7455 u80 80),Z2187,Z2187⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R Z614 u80 80),Z4979,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1487 93),(R Z6262 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),(R Z7801 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z959 u20 20),Z5280,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1791 u39 39),Z6850,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u49 Z2526 49)⟩,⟨⟨(R u8 Z359 8),(R Z4188 u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1186,Z5533,Z1186,Z1186⟩,⟨(R Z1974 u104 104),(R (R Z7194 u80 80) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z2780 126)⟩,⟨⟨Z543,Z4527,Z543,Z543⟩,⟨Z1396,Z5958,Z1396,Z1396⟩,⟨Z2223,Z7522,Z2223,Z2223⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z696,Z5036,Z696,Z696⟩,⟨(R u93 Z1529 93),(R Z6342 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2324 109),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z778,(R Z5101 u127 127),Z778,Z778⟩,⟨(R u93 Z1581 93),(R Z6482 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2382⟩,⟨⟨Z191,Z3854,Z191,Z191⟩,⟨Z1031,(R Z5357 u20 20),Z1031,Z1031⟩,⟨Z1832,(R Z6939 u80 80),Z1832,Z1832⟩,(R u49 Z2579 49)⟩,⟨⟨(R u1 Z408 1),(R Z4266 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z5633,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z7381,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z567,(R Z4671 u127 127),Z567,Z567⟩,⟨Z1440,(R Z6042 u80 80),Z1440,Z1440⟩,⟨Z2249,(R Z7643 u88 88),Z2249,Z2249⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z794 8),Z5160,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6716 u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u64 Z2449 64)⟩,⟨⟨Z267,Z4074,Z267,Z267⟩,⟨Z1095,(R Z5430 u127 127),Z1095,Z1095⟩,⟨(R Z1865 u104 104),Z7025,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z492,(R Z4366 u127 127),Z492,Z492⟩,⟨Z1330,Z5710,Z1330,Z1330⟩,⟨Z2170,(R Z7437 u80 80),Z2170,Z2170⟩,(R u60 Z3009 60)⟩,⟨⟨Z593,Z4932,Z593,Z593⟩,⟨(R u29 Z1471 29),Z6130,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2275,Z7739,Z2275,Z2275⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z920,Z5242,Z920,Z920⟩,⟨Z1737,(R Z6798 u104 104),Z1737,Z1737⟩,(R u113 Z2510 113)⟩,⟨⟨(R u103 Z341 103),Z4138,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1143 u88 88),Z5489,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,(R Z7087 u104 104),Z1943,Z1943⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z512,Z4450,Z512,Z512⟩,⟨Z1368,Z5774,Z1368,Z1368⟩,⟨Z2198,(R (R Z7466 u80 80) u104 104),Z2198,Z2198⟩,(R u60 Z3061 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4986,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z6303 u80 80) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2305 45),Z3464⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,(R Z5297 u127 127),Z969,Z969⟩,⟨(R u103 Z1808 103),(R Z6886 u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2531 49)⟩,⟨⟨(R u8 Z363 8),Z4202,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1195 u88 88),Z5554,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2021 103),(R Z7200 u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z547,Z4536,Z547,Z547⟩,⟨Z1409,Z5974,Z1409,Z1409⟩,⟨Z2230,Z7532,Z2230,Z2230⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨(R Z719 u80 80),(R Z5046 u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6370 u104 104),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u45 Z2330 45),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z782 8),(R Z5126 u127 127),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u93 Z1593 93),Z6525,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u45 Z2394 45)⟩,⟨⟨Z218,Z3875,Z218,Z218⟩,⟨(R Z1038 u88 88),(R (R Z5372 u20 20) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1836,(R Z6944 u80 80),Z1836,Z1836⟩,(R u49 Z2590 49)⟩,⟨⟨Z455,(R Z4296 u20 20),Z455,Z455⟩,⟨(R u93 Z1293 93),Z5657,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,(R Z7404 u80 80),Z2133,Z2133⟩,(R u113 Z2939 113)⟩,⟨⟨Z571,(R Z4707 u127 127),Z571,Z571⟩,⟨Z1445,(R Z6055 u88 88),Z1445,Z1445⟩,⟨(R u60 Z2254 60),(R (R Z7665 u88 88) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5182 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6729,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2483 u80 80) u104 104)⟩,⟨⟨Z291,Z4094,Z291,Z291⟩,⟨Z1108,(R Z5442 u127 127),Z1108,Z1108⟩,⟨(R Z1870 u104 104),(R Z7056 u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u120 Z2667 120)⟩,⟨⟨Z499,Z4374,Z499,Z499⟩,⟨Z1347,Z5720,Z1347,Z1347⟩,⟨Z2178,(R Z7442 u80 80),Z2178,Z2178⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z600,(R Z4947 u20 20),Z600,Z600⟩,⟨(R u29 Z1476 29),Z6179,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2286,Z7750,Z2286,Z2286⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z926,(R Z5257 u127 127),Z926,Z926⟩,⟨Z1760,(R Z6827 u88 88),Z1760,Z1760⟩,(R u113 Z2515 113)⟩,⟨⟨(R u103 Z345 103),Z4150,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1147 u88 88),(R Z5502 u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,(R Z7111 u88 88),Z1957,Z1957⟩,Z2770⟩,⟨⟨Z530,(R Z4467 u127 127),Z530,Z530⟩,⟨Z1381,(R Z5801 u127 127),Z1381,Z1381⟩,⟨Z2211,(R Z7480 u80 80),Z2211,Z2211⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4997,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R Z6311 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2313 109),Z3489⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3763,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z984,(R Z5313 u20 20),Z984,Z984⟩,⟨Z1820,(R Z6902 u80 80),Z1820,Z1820⟩,(R u113 Z2551 113)⟩,⟨⟨(R u8 Z367 8),Z4214,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R Z1199 u88 88),(R Z5576 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7294 u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨Z554,Z4572,Z554,Z554⟩,⟨Z1413,Z5989,Z1413,Z1413⟩,⟨Z2237,(R Z7542 u104 104),Z2237,Z2237⟩,(R u64 Z3216 64)⟩,⟨⟨Z724,Z5066,Z724,Z724⟩,⟨Z1553,(R Z6402 u88 88),Z1553,Z1553⟩,(R u45 Z2336 45),Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z748,(R Z5077 u20 20),Z748,Z748⟩,⟨(R u29 Z1564 29),(R Z6451 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2359 109)⟩,⟨⟨Z181,Z3811,Z181,Z181⟩,⟨Z1018,(R Z5329 u20 20),Z1018,Z1018⟩,⟨Z1825,(R Z6932 u80 80),Z1825,Z1825⟩,(R u113 Z2556 113)⟩,⟨⟨(R u8 Z372 8),Z4235,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5593,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u8 Z2043 8),(R Z7305 u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,⟨⟨Z560,(R Z4618 u127 127),Z560,Z560⟩,⟨(R u60 Z1420 60),Z6006,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,(R Z7605 u104 104),Z2242,Z2242⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨Z787,Z5139,Z787,Z787⟩,⟨(R u64 Z1626 64),Z6546,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u109 Z2412 109)⟩,⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1044 29),(R (R Z5389 u20 20) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,(R Z6980 u88 88),Z1852,Z1852⟩,(R u113 Z2605 113)⟩,⟨⟨Z478,Z4326,Z478,Z478⟩,⟨Z1315,Z5675,Z1315,Z1315⟩,⟨Z2157,(R (R Z7424 u80 80) u88 88),Z2157,Z2157⟩,(R u126 Z2989 126)⟩,⟨⟨Z577,Z4911,Z577,Z577⟩,⟨Z1456,Z6074,Z1456,Z1456⟩,⟨(R u60 Z2259 60),(R Z7689 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5203 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R (R Z6781 u80 80) u88 88),Z1712,Z1712⟩,(R u49 Z2491 49)⟩,⟨⟨(R Z296 u72 72),(R Z4119 u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1118,Z5459,Z1118,Z1118⟩,⟨(R u109 Z1906 109),(R Z7071 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z504,Z4402,Z504,Z504⟩,⟨Z1355,Z5738,Z1355,Z1355⟩,⟨Z2184,(R Z7448 u80 80),Z2184,Z2184⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨Z611,Z4968,Z611,Z611⟩,⟨(R u93 Z1484 93),(R Z6235 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u124 124),(R Z7797 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,(R Z5267 u127 127),Z934,Z934⟩,⟨(R Z1787 u39 39),Z6842,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2522⟩,⟨⟨(R u8 Z356 8),Z4172,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1167,Z5526,Z1167,Z1167⟩,⟨(R Z1971 u104 104),(R (R Z7190 u80 80) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 (R u120 Z2775 120) 126)⟩,⟨⟨Z539,Z4496,Z539,Z539⟩,⟨Z1388,(R Z5846 u127 127),Z1388,Z1388⟩,⟨Z2219,(R Z7501 u88 88),Z2219,Z2219⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z693,Z5016,Z693,Z693⟩,⟨(R u29 Z1508 29),(R Z6321 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2319 109),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),Z5089,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1568 29),(R Z6466 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u126 (R u109 Z2363 109) 126)⟩,⟨⟨(R Z188 u72 72),Z3823,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1025,(R Z5347 u20 20),Z1025,Z1025⟩,⟨Z1829,(R Z6936 u80 80),Z1829,Z1829⟩,(R u49 Z2576 49)⟩,⟨⟨(R u8 Z378 8),(R Z4254 u20 20),(R u8 Z378 8),(R u8 Z378 8)⟩,⟨(R u29 Z1261 29),Z5612,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2084 45),(R Z7332 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z564,Z4655,Z564,Z564⟩,⟨(R u60 Z1429 60),Z6030,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2246,(R Z7636 u88 88),Z2246,Z2246⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z791 8),Z5152,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6606 u104 104),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2435⟩,⟨⟨(R u8 Z261 8),(R Z4058 u20 20),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1082 93),(R (R Z5407 u20 20) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,(R Z7014 u104 104),Z1859,Z1859⟩,(R u113 Z2615 113)⟩,⟨⟨Z488,Z4350,Z488,Z488⟩,⟨Z1323,Z5693,Z1323,Z1323⟩,⟨Z2161,(R Z7434 u80 80),Z2161,Z2161⟩,Z2999⟩,⟨⟨Z588,Z4926,Z588,Z588⟩,⟨(R Z1465 u124 124),(R Z6110 u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2264,(R Z7733 u104 104),Z2264,Z2264⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨(R Z905 u20 20),Z5230,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1734,(R (R Z6785 u80 80) u104 104),Z1734,Z1734⟩,(R u113 Z2507 113)⟩,⟨⟨Z300,(R Z4126 u20 20),Z300,Z300⟩,⟨Z1138,Z5476,Z1138,Z1138⟩,⟨Z1936,(R Z7077 u80 80),Z1936,Z1936⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z509,(R Z4420 u127 127),Z509,Z509⟩,⟨Z1359,(R Z5760 u127 127),Z1359,Z1359⟩,⟨Z2188,(R Z7459 u80 80),Z2188,Z2188⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨(R Z616 u80 80),Z4980,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1489 93),(R Z6294 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),(R Z7810 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u20 20),(R Z5284 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1796 103),(R Z6856 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u8 Z360 8),(R Z4190 u20 20),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1187,Z5537,Z1187,Z1187⟩,⟨(R Z1976 u104 104),(R Z7195 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2787⟩,⟨⟨Z544,Z4533,Z544,Z544⟩,⟨Z1406,Z5962,Z1406,Z1406⟩,⟨Z2224,(R Z7523 u104 104),Z2224,Z2224⟩,(R u126 Z3201 126)⟩,⟨⟨Z714,Z5037,Z714,Z714⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6354 u88 88),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u109 Z2326 109),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z779 8),Z5110,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u93 Z1582 93),(R Z6485 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u45 Z2383 45)⟩,⟨⟨(R Z192 u72 72),Z3861,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1035,(R Z5358 u20 20),Z1035,Z1035⟩,⟨Z1833,(R Z6940 u80 80),Z1833,Z1833⟩,(R u49 Z2587 49)⟩,⟨⟨(R u65 Z434 65),(R Z4270 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z5638,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R (R Z7399 u80 80) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z568,Z4675,Z568,Z568⟩,⟨Z1441,(R Z6043 u80 80),Z1441,Z1441⟩,⟨(R u60 Z2250 60),(R Z7645 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z795 8),(R Z5164 u127 127),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6719 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2453⟩,⟨⟨Z281,Z4078,Z281,Z281⟩,⟨Z1096,Z5434,Z1096,Z1096⟩,⟨(R Z1866 u104 104),(R Z7038 u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u120 Z2660 120)⟩,⟨⟨Z496,(R Z4367 u127 127),Z496,Z496⟩,⟨Z1333,Z5712,Z1333,Z1333⟩,⟨Z2171,(R Z7438 u80 80),Z2171,Z2171⟩,Z3018⟩,⟨⟨Z594,(R Z4936 u127 127),Z594,Z594⟩,⟨(R u29 Z1472 29),Z6134,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2277,(R Z7741 u104 104),Z2277,Z2277⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z921,(R Z5246 u127 127),Z921,Z921⟩,⟨Z1749,(R Z6818 u88 88),Z1749,Z1749⟩,(R u113 Z2512 113)⟩,⟨⟨(R u103 Z342 103),Z4142,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1144 u88 88),(R Z5493 u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,(R Z7095 u88 88),Z1946,Z1946⟩,(R u126 (R u120 Z2762 120) 126)⟩,⟨⟨Z518,Z4451,Z518,Z518⟩,⟨Z1369,(R Z5778 u127 127),Z1369,Z1369⟩,⟨Z2199,(R Z7471 u80 80),Z2199,Z2199⟩,(R u60 Z3062 60)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4990 u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1494 93),(R Z6306 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2306 45),Z3465⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z970,Z5298,Z970,Z970⟩,⟨Z1815,(R Z6889 u88 88),Z1815,Z1815⟩,(R u49 Z2532 49)⟩,⟨⟨(R u8 Z364 8),Z4206,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R Z1196 u88 88),(R Z5558 u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2022 103),(R Z7207 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2812 u39 39) u56 56)⟩,⟨⟨Z548,(R Z4551 u127 127),Z548,Z548⟩,⟨Z1410,Z5978,Z1410,Z1410⟩,⟨Z2231,(R Z7539 u104 104),Z2231,Z2231⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R Z720 u80 80),(R Z5050 u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z6374,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2331 45),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z783,Z5132,Z783,Z783⟩,⟨(R Z1604 u127 127),Z6533,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u45 Z2395 45)⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1039,(R Z5375 u20 20),Z1039,Z1039⟩,⟨Z1837,(R Z6951 u104 104),Z1837,Z1837⟩,(R u49 Z2591 49)⟩,⟨⟨Z459,(R (R Z4310 u20 20) u127 127),Z459,Z459⟩,⟨Z1304,Z5658,Z1304,Z1304⟩,⟨Z2136,(R Z7409 u80 80),Z2136,Z2136⟩,Z2946⟩,⟨⟨Z573,(R Z4708 u127 127),Z573,Z573⟩,⟨Z1447,Z6058,Z1447,Z1447⟩,⟨Z2255,(R Z7667 u88 88),Z2255,Z2255⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5186 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6733 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨⟨Z292,Z4102,Z292,Z292⟩,⟨Z1111,Z5445,Z1111,Z1111⟩,⟨Z1871,Z7066,Z1871,Z1871⟩,(R u120 Z2673 120)⟩,⟨⟨Z500,Z4378,Z500,Z500⟩,⟨Z1348,(R Z5724 u127 127),Z1348,Z1348⟩,⟨Z2179,(R Z7444 u80 80),Z2179,Z2179⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z601,Z4960,Z601,Z601⟩,⟨(R u29 Z1477 29),(R Z6186 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2289 u124 124),Z7752,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,Z5258,Z927,Z927⟩,⟨Z1761,Z6832,Z1761,Z1761⟩,(R u113 Z2516 113)⟩,⟨⟨(R u103 Z346 103),Z4154,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1148,Z5510,Z1148,Z1148⟩,⟨Z1960,(R Z7115 u88 88),Z1960,Z1960⟩,(R u126 (R u120 Z2771 120) 126)⟩,⟨⟨Z531,Z4471,Z531,Z531⟩,⟨Z1382,(R Z5806 u127 127),Z1382,Z1382⟩,⟨Z2212,(R Z7481 u80 80),Z2212,Z2212⟩,(R u60 Z3066 60)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5001 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R Z6313 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2314 109),Z3491⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3765,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z985,(R Z5316 u20 20),Z985,Z985⟩,⟨Z1821,Z6904,Z1821,Z1821⟩,(R u113 Z2552 113)⟩,⟨⟨(R u8 Z368 8),Z4219,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1203,(R Z5580 u127 127),Z1203,Z1203⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7295 u80 80) u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u120 Z2820 120)⟩,⟨⟨Z555,Z4595,Z555,Z555⟩,⟨Z1414,Z5990,Z1414,Z1414⟩,⟨Z2238,(R Z7543 u104 104),Z2238,Z2238⟩,Z3237⟩,⟨⟨Z729,Z5067,Z729,Z729⟩,⟨(R u29 Z1554 29),Z6414,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 Z2338 45),Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z750,(R Z5078 u20 20),Z750,Z750⟩,⟨(R u29 Z1565 29),(R Z6454 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2360 109)⟩,⟨⟨Z182,Z3813,Z182,Z182⟩,⟨Z1019,(R Z5335 u20 20),Z1019,Z1019⟩,⟨Z1826,(R Z6933 u80 80),Z1826,Z1826⟩,(R u113 Z2557 113)⟩,⟨⟨(R u8 Z373 8),Z4236,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1254,(R Z5597 u127 127),Z1254,Z1254⟩,⟨(R u8 Z2045 8),(R Z7312 u104 104),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨Z561,(R Z4619 u127 127),Z561,Z561⟩,⟨(R u60 Z1423 60),Z6014,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2243,(R Z7633 u88 88),Z2243,Z2243⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z788 8),Z5141,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1627,(R Z6570 u104 104),Z1627,Z1627⟩,(R u109 (R u103 Z2419 103) 109)⟩,⟨⟨Z244,Z4052,Z244,Z244⟩,⟨(R u93 Z1070 93),(R Z5398 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z6990,Z1853,Z1853⟩,(R u113 Z2612 113)⟩,⟨⟨Z481,Z4330,Z481,Z481⟩,⟨Z1316,(R Z5679 u127 127),Z1316,Z1316⟩,⟨Z2158,(R (R (R Z7426 u80 80) u88 88) u104 104),Z2158,Z2158⟩,(R u126 Z2990 126)⟩,⟨⟨Z579,Z4912,Z579,Z579⟩,⟨(R Z1461 u124 124),Z6078,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2260,Z7690,Z2260,Z2260⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5207 u20 20) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R Z6782 u80 80),Z1723,Z1723⟩,(R u49 Z2495 49)⟩,⟨⟨(R Z297 u72 72),Z4122,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1119,(R Z5463 u127 127),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7073 u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z506,Z4403,Z506,Z506⟩,⟨Z1356,(R Z5742 u127 127),Z1356,Z1356⟩,⟨Z2185,(R Z7451 u80 80),Z2185,Z2185⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z612 u80 80),Z4974,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),(R Z6246 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2294 u124 124),(R Z7798 u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z5272,Z936,Z936⟩,⟨(R Z1788 u39 39),(R Z6848 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u8 Z357 8),(R Z4186 u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1169,Z5527,Z1169,Z1169⟩,⟨(R Z1972 u104 104),(R Z7191 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u120 Z2776 120)⟩,⟨⟨Z541,(R Z4510 u127 127),Z541,Z541⟩,⟨Z1394,(R Z5856 u127 127),Z1394,Z1394⟩,⟨Z2220,(R (R Z7504 u88 88) u104 104),Z2220,Z2220⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z694,(R Z5020 u127 127),Z694,Z694⟩,⟨(R u93 Z1527 93),(R Z6323 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2321 109),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z774 u80 80),Z5093,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1569 29),(R Z6470 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u109 Z2364 109)⟩,⟨⟨(R Z189 u72 72),Z3825,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1029,(R (R Z5351 u20 20) u127 127),Z1029,Z1029⟩,⟨Z1830,(R Z6937 u80 80),Z1830,Z1830⟩,(R u49 Z2577 49)⟩,⟨⟨(R u8 Z379 8),(R Z4258 u20 20),(R u8 Z379 8),(R u8 Z379 8)⟩,⟨(R u29 Z1267 29),Z5620,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2089 45),(R Z7341 u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z565,Z4656,Z565,Z565⟩,⟨(R u60 Z1432 60),Z6034,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2247,(R Z7637 u88 88),Z2247,Z2247⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z792 8),Z5158,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6614 u104 104),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u64 Z2443 64)⟩,⟨⟨(R u8 Z262 8),Z4062,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1083 93),(R (R Z5411 u20 20) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z7016,Z1860,Z1860⟩,(R u113 Z2616 113)⟩,⟨⟨Z489,Z4351,Z489,Z489⟩,⟨Z1327,(R Z5697 u127 127),Z1327,Z1327⟩,⟨Z2162,(R Z7435 u80 80),Z2162,Z2162⟩,(R u60 Z3005 60)⟩,⟨⟨Z590,Z4928,Z590,Z590⟩,⟨(R u29 Z1469 29),Z6118,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2270,Z7734,Z2270,Z2270⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z906 u20 20),(R Z5234 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1735,(R Z6787 u80 80),Z1735,Z1735⟩,(R u113 Z2508 113)⟩,⟨⟨(R u8 Z308 8),Z4130,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1140,(R Z5480 u127 127),Z1140,Z1140⟩,⟨Z1937,(R Z7080 u80 80),Z1937,Z1937⟩,(R Z2757 u56 56)⟩,⟨⟨Z510,Z4426,Z510,Z510⟩,⟨Z1360,Z5769,Z1360,Z1360⟩,⟨Z2189,(R (R Z7461 u80 80) u104 104),Z2189,Z2189⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨(R Z617 u80 80),Z4982,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z6301 u80 80) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2302 45),Z3462⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z967,Z5292,Z967,Z967⟩,⟨(R u103 Z1797 103),(R Z6857 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u8 Z361 8),Z4194,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1192,(R Z5541 u127 127),Z1192,Z1192⟩,⟨(R u103 Z2016 103),(R Z7196 u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2802⟩,⟨⟨Z545,Z4534,Z545,Z545⟩,⟨Z1407,Z5966,Z1407,Z1407⟩,⟨Z2225,Z7524,Z2225,Z2225⟩,(R u126 Z3202 126)⟩,⟨⟨Z715,(R Z5041 u127 127),Z715,Z715⟩,⟨(R u93 Z1531 93),Z6362,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R u109 Z2328 109) u125 125),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z780,(R Z5114 u127 127),Z780,Z780⟩,⟨(R u93 Z1590 93),(R Z6486 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u45 Z2385 45)⟩,⟨⟨(R Z193 u72 72),Z3866,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1036 u88 88),(R (R Z5362 u20 20) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,(R Z6941 u80 80),Z1834,Z1834⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z440 65),(R Z4294 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),(R Z5642 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R Z7400 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z569,(R Z4691 u127 127),Z569,Z569⟩,⟨Z1442,Z6046,Z1442,Z1442⟩,⟨(R u60 Z2252 60),(R Z7653 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z796,Z5172,Z796,Z796⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6723 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u64 Z2454 64)⟩,⟨⟨Z282,Z4080,Z282,Z282⟩,⟨Z1101,Z5436,Z1101,Z1101⟩,⟨(R Z1867 u104 104),(R Z7041 u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u120 Z2661 120)⟩,⟨⟨Z497,(R Z4368 u127 127),Z497,Z497⟩,⟨Z1342,(R Z5716 u127 127),Z1342,Z1342⟩,⟨Z2176,(R Z7439 u80 80),Z2176,Z2176⟩,Z3041⟩,⟨⟨Z595,(R Z4942 u20 20),Z595,Z595⟩,⟨(R u29 Z1473 29),(R Z6138 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2281,(R Z7742 u104 104),Z2281,Z2281⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,Z5252,Z922,Z922⟩,⟨Z1751,(R (R Z6821 u88 88) u104 104),Z1751,Z1751⟩,(R u113 Z2513 113)⟩,⟨⟨Z343,Z4143,Z343,Z343⟩,⟨(R Z1145 u88 88),Z5494,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1948,(R Z7107 u88 88),Z1948,Z1948⟩,(R u120 Z2763 120)⟩,⟨⟨Z519,Z4452,Z519,Z519⟩,⟨Z1370,(R Z5782 u127 127),Z1370,Z1370⟩,⟨Z2209,(R Z7472 u80 80),Z2209,Z2209⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4991,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R Z6309 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2307 45),Z3467⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3759,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z979,(R Z5302 u127 127),Z979,Z979⟩,⟨Z1818,(R Z6893 u104 104),Z1818,Z1818⟩,(R u113 Z2549 113)⟩,⟨⟨(R u8 Z365 8),Z4210,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1197 u88 88),Z5567,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7241,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨Z550,(R Z4552 u127 127),Z550,Z550⟩,⟨Z1411,(R Z5982 u88 88),Z1411,Z1411⟩,⟨Z2235,(R Z7540 u104 104),Z2235,Z2235⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨(R Z721 u80 80),Z5062,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6378,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u45 Z2333 45),Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z784,Z5133,Z784,Z784⟩,⟨Z1606,(R Z6538 u104 104),Z1606,Z1606⟩,(R u45 Z2398 45)⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1040 u88 88),(R Z5377 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1846,(R Z6971 u88 88),Z1846,Z1846⟩,(R u113 Z2602 113)⟩,⟨⟨Z471,Z4314,Z471,Z471⟩,⟨Z1307,(R Z5662 u127 127),Z1307,Z1307⟩,⟨Z2150,(R Z7412 u80 80),Z2150,Z2150⟩,(R u60 Z2962 60)⟩,⟨⟨Z574,Z4904,Z574,Z574⟩,⟨Z1450,Z6062,Z1450,Z1450⟩,⟨(R u60 Z2256 60),(R Z7671 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5193 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6740 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,⟨⟨Z293,Z4103,Z293,Z293⟩,⟨Z1114,Z5448,Z1114,Z1114⟩,⟨(R u45 Z1879 45),(R Z7068 u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R Z2678 u124 124)⟩,⟨⟨Z501,Z4382,Z501,Z501⟩,⟨Z1349,Z5732,Z1349,Z1349⟩,⟨Z2180,(R (R Z7445 u80 80) u104 104),Z2180,Z2180⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z605,Z4961,Z605,Z605⟩,⟨(R u29 Z1478 29),(R Z6187 u88 88),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2290,(R Z7769 u104 104),Z2290,Z2290⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z930,Z5259,Z930,Z930⟩,⟨Z1762,Z6839,Z1762,Z1762⟩,(R u113 Z2518 113)⟩,⟨⟨(R Z347 u72 72),Z4166,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1154,Z5516,Z1154,Z1154⟩,⟨Z1968,(R Z7116 u88 88),Z1968,Z1968⟩,(R u120 Z2772 120)⟩,⟨⟨Z534,Z4474,Z534,Z534⟩,⟨Z1383,(R Z5810 u127 127),Z1383,Z1383⟩,⟨Z2214,(R Z7484 u80 80),Z2214,Z2214⟩,(R u60 Z3067 60)⟩,⟨⟨Z671,Z5007,Z671,Z671⟩,⟨(R u29 Z1503 29),(R Z6314 u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2315 109),Z3493⟩⟩,⟨⟨⟨Z175,Z3773,Z175,Z175⟩,⟨Z986,(R Z5318 u20 20),Z986,Z986⟩,⟨Z1822,(R Z6905 u88 88),Z1822,Z1822⟩,(R u113 Z2553 113)⟩,⟨⟨(R u8 Z369 8),Z4226,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1204 8),Z5587,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7296 u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨Z556,Z4602,Z556,Z556⟩,⟨Z1416,Z5994,Z1416,Z1416⟩,⟨Z2239,(R Z7544 u104 104),Z2239,Z2239⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z745,Z5068,Z745,Z745⟩,⟨(R u29 Z1555 29),(R Z6418 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2356 109),Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R Z5083 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1566 29),(R Z6458 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u126 (R u109 Z2361 109) 126)⟩,⟨⟨Z183,Z3816,Z183,Z183⟩,⟨Z1023,(R (R Z5339 u20 20) u127 127),Z1023,Z1023⟩,⟨Z1827,(R (R Z6934 u80 80) u88 88),Z1827,Z1827⟩,(R u113 Z2558 113)⟩,⟨⟨(R u8 Z374 8),(R Z4250 u127 127),(R u8 Z374 8),(R u8 Z374 8)⟩,⟨(R u29 Z1255 29),Z5603,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2048 8),(R Z7320 u88 88),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨Z562,(R Z4620 u127 127),Z562,Z562⟩,⟨Z1425,Z6018,Z1425,Z1425⟩,⟨Z2244,(R Z7634 u88 88),Z2244,Z2244⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z789,Z5143,Z789,Z789⟩,⟨(R (R Z1653 u80 80) u88 88),Z6578,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u109 Z2421 109)⟩,⟨⟨Z247,Z4054,Z247,Z247⟩,⟨(R u93 Z1076 93),(R (R Z5402 u20 20) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z6994,Z1854,Z1854⟩,(R u113 Z2613 113)⟩,⟨⟨Z483,Z4334,Z483,Z483⟩,⟨Z1321,Z5688,Z1321,Z1321⟩,⟨Z2159,(R (R Z7428 u80 80) u88 88),Z2159,Z2159⟩,(R u126 Z2991 126)⟩,⟨⟨Z580,Z4916,Z580,Z580⟩,⟨(R Z1462 u124 124),Z6086,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2261 60),(R Z7697 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z5217,Z883,Z883⟩,⟨Z1729,(R Z6783 u80 80),Z1729,Z1729⟩,(R u49 Z2505 49)⟩,⟨⟨Z298,Z4123,Z298,Z298⟩,⟨Z1121,Z5468,Z1121,Z1121⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7074 u80 80) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2731 u125 125)⟩,⟨⟨Z507,Z4404,Z507,Z507⟩,⟨Z1357,(R Z5746 u127 127),Z1357,Z1357⟩,⟨Z2186,(R Z7454 u80 80),Z2186,Z2186⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z613 u80 80),(R Z4978 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1486 93),(R Z6247 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),(R Z7799 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z958 u20 20),(R Z5276 u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,Z6849,Z1789,Z1789⟩,(R u49 Z2525 49)⟩,⟨⟨(R u8 Z358 8),(R Z4187 u127 127),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1172,(R Z5531 u127 127),Z1172,Z1172⟩,⟨(R Z1973 u104 104),(R Z7192 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z2778 126)⟩,⟨⟨Z542,Z4518,Z542,Z542⟩,⟨Z1395,Z5954,Z1395,Z1395⟩,⟨Z2222,(R Z7514 u104 104),Z2222,Z2222⟩,(R u60 Z3072 60)⟩,⟨⟨Z695,(R Z5028 u127 127),Z695,Z695⟩,⟨(R u93 Z1528 93),(R Z6326 u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2322 109),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,Z5097,Z776,Z776⟩,⟨(R u93 Z1580 93),(R Z6478 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u126 (R u109 Z2365 109) 126)⟩,⟨⟨(R Z190 u72 72),Z3830,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1030,(R Z5353 u20 20),Z1030,Z1030⟩,⟨Z1831,(R (R Z6938 u80 80) u104 104),Z1831,Z1831⟩,(R u49 Z2578 49)⟩,⟨⟨Z406,(R Z4262 u20 20),Z406,Z406⟩,⟨Z1278,(R Z5624 u127 127),Z1278,Z1278⟩,⟨(R u45 Z2090 45),Z7355,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z566,(R Z4670 u127 127),Z566,Z566⟩,⟨(R Z1434 u20 20),(R Z6041 u80 80),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 Z2248 60),(R Z7641 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z793,Z5159,Z793,Z793⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6622 u104 104),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u64 Z2447 64)⟩,⟨⟨(R u8 Z263 8),Z4066,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1091,Z5426,Z1091,Z1091⟩,⟨Z1864,Z7020,Z1864,Z1864⟩,(R u113 Z2617 113)⟩,⟨⟨Z491,Z4352,Z491,Z491⟩,⟨Z1328,(R Z5701 u127 127),Z1328,Z1328⟩,⟨Z2164,(R (R Z7436 u80 80) u104 104),Z2164,Z2164⟩,(R u60 Z3006 60)⟩,⟨⟨Z591,Z4931,Z591,Z591⟩,⟨(R u29 Z1470 29),(R Z6122 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2272,Z7735,Z2272,Z2272⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z907 u20 20),Z5236,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1736,(R Z6791 u80 80),Z1736,Z1736⟩,(R u113 Z2509 113)⟩,⟨⟨Z340,Z4134,Z340,Z340⟩,⟨(R Z1142 u88 88),Z5488,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,(R Z7083 u88 88),Z1940,Z1940⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨Z511,Z4443,Z511,Z511⟩,⟨Z1362,(R Z5773 u127 127),Z1362,Z1362⟩,⟨Z2197,(R (R Z7463 u80 80) u104 104),Z2197,Z2197⟩,(R u60 Z3060 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4984,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z6302 u80 80) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2303 45),Z3463⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z968,Z5293,Z968,Z968⟩,⟨Z1800,(R Z6861 u104 104),Z1800,Z1800⟩,(R u49 Z2530 49)⟩,⟨⟨(R u8 Z362 8),Z4198,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1193,Z5546,Z1193,Z1193⟩,⟨(R u103 Z2019 103),(R Z7197 u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2805⟩,⟨⟨Z546,Z4535,Z546,Z546⟩,⟨Z1408,(R Z5970 u80 80),Z1408,Z1408⟩,⟨Z2229,(R Z7531 u104 104),Z2229,Z2229⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨(R Z718 u80 80),Z5042,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),Z6366,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2329,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z781,Z5122,Z781,Z781⟩,⟨(R u93 Z1591 93),(R Z6502 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u45 Z2386 45)⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨(R Z1037 u88 88),(R Z5368 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1835,(R Z6943 u80 80),Z1835,Z1835⟩,(R u49 Z2589 49)⟩,⟨⟨(R u65 Z447 65),(R Z4295 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),(R Z5646 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R Z7403 u80 80) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z570,(R Z4706 u127 127),Z570,Z570⟩,⟨Z1444,(R Z6054 u88 88),Z1444,Z1444⟩,⟨Z2253,(R (R Z7660 u88 88) u104 104),Z2253,Z2253⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z797 8),Z5173,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6724,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2457⟩,⟨⟨Z290,Z4083,Z290,Z290⟩,⟨Z1107,Z5438,Z1107,Z1107⟩,⟨(R Z1869 u104 104),(R Z7053 u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u120 Z2666 120)⟩,⟨⟨Z498,Z4370,Z498,Z498⟩,⟨Z1344,Z5718,Z1344,Z1344⟩,⟨Z2177,(R Z7441 u80 80),Z2177,Z2177⟩,Z3045⟩,⟨⟨Z599,(R Z4946 u20 20),Z599,Z599⟩,⟨(R u29 Z1474 29),Z6178,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2283,Z7748,Z2283,Z2283⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z923,Z5253,Z923,Z923⟩,⟨Z1759,(R Z6822 u88 88),Z1759,Z1759⟩,(R u113 Z2514 113)⟩,⟨⟨(R u103 Z344 103),Z4146,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1146,(R Z5498 u127 127),Z1146,Z1146⟩,⟨Z1949,(R (R Z7110 u88 88) u104 104),Z1949,Z1949⟩,(R u120 Z2764 120)⟩,⟨⟨Z522,(R Z4466 u127 127),Z522,Z522⟩,⟨Z1380,Z5797,Z1380,Z1380⟩,⟨Z2210,(R Z7477 u80 80),Z2210,Z2210⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4996,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6310 u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u45 Z2312 45),Z3488⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3761,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z980,(R Z5306 u127 127),Z980,Z980⟩,⟨Z1819,Z6894,Z1819,Z1819⟩,(R u113 Z2550 113)⟩,⟨⟨(R u8 Z366 8),Z4211,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1198 u88 88),(R Z5571 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7273,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u120 Z2817 120)⟩,⟨⟨Z551,Z4571,Z551,Z551⟩,⟨Z1412,Z5986,Z1412,Z1412⟩,⟨Z2236,(R Z7541 u104 104),Z2236,Z2236⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z722,Z5064,Z722,Z722⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6390,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u45 Z2334 45),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z785 8),(R Z5137 u127 127),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1623,Z6541,Z1623,Z1623⟩,(R u109 Z2409 109)⟩,⟨⟨(R u65 Z227 65),Z3882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1041 u88 88),(R (R Z5381 u20 20) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,(R (R Z6974 u88 88) u104 104),Z1847,Z1847⟩,(R u113 Z2603 113)⟩,⟨⟨Z472,Z4318,Z472,Z472⟩,⟨Z1309,Z5667,Z1309,Z1309⟩,⟨Z2151,(R Z7421 u80 80),Z2151,Z2151⟩,(R u126 Z2978 126)⟩,⟨⟨Z575,Z4906,Z575,Z575⟩,⟨Z1451,Z6066,Z1451,Z1451⟩,⟨Z2257,(R Z7676 u88 88),Z2257,Z2257⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5197 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6741,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,⟨⟨(R Z294 u72 72),Z4104,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1116,Z5449,Z1116,Z1116⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7069 u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u49 Z2682 49)⟩,⟨⟨Z502,Z4394,Z502,Z502⟩,⟨Z1353,Z5733,Z1353,Z1353⟩,⟨Z2182,(R Z7446 u80 80),Z2182,Z2182⟩,(R Z3049 u124 124)⟩,⟨⟨Z606,(R Z4965 u127 127),Z606,Z606⟩,⟨(R u29 Z1479 29),Z6194,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2291 u124 124),(R Z7770 u104 104),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z932,Z5261,Z932,Z932⟩,⟨Z1763,(R Z6840 u104 104),Z1763,Z1763⟩,(R u113 Z2519 113)⟩,⟨⟨(R u8 Z354 8),Z4170,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1155,(R Z5520 u127 127),Z1155,Z1155⟩,⟨Z1969,Z7156,Z1969,Z1969⟩,(R u120 Z2773 120)⟩,⟨⟨Z536,Z4494,Z536,Z536⟩,⟨Z1384,Z5838,Z1384,Z1384⟩,⟨Z2215,(R Z7486 u80 80),Z2215,Z2215⟩,(R u60 Z3068 60)⟩,⟨⟨Z682,(R Z5011 u127 127),Z682,Z682⟩,⟨(R u29 Z1505 29),(R Z6315 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2317 109),Z3495⟩⟩,⟨⟨⟨Z176,Z3793,Z176,Z176⟩,⟨Z988,(R Z5322 u20 20),Z988,Z988⟩,⟨Z1823,Z6907,Z1823,Z1823⟩,(R u113 Z2554 113)⟩,⟨⟨(R u8 Z370 8),Z4230,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u8 Z1209 8),Z5588,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2029 103),(R Z7298 u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2832 103)⟩,⟨⟨Z557,Z4603,Z557,Z557⟩,⟨(R u60 Z1417 60),(R Z5998 u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2240,(R Z7567 u88 88),Z2240,Z2240⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z746,(R Z5072 u127 127),Z746,Z746⟩,⟨(R u29 Z1556 29),(R Z6449 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2357 109),Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23588 ok23588)
