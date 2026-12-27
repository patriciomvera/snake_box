import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s30188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 114362363281476) (lf 57349)) (node (lf 1400995) (lf 6715326497336932417564) (lf 1400995) (lf 1400995)) (node (lf 128107668906183) (lf 963882476215304238) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892515) (lf 1130531062973005892) (lf 1892515) (lf 1892515))) (node (node (lf 1122313) (lf 3506557) (lf 9003056033251550101540) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 116558702215196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513262256791076936) (lf 954873077803057216) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1957999) (lf 101164197019656) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1597486) (lf 1153055658179723332) (lf 14161191059)) (node (lf 101717107974297) (lf 117658348077086) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571270) (lf 1130481580922486792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913369) (lf 91268860657676) (lf 7986913369) (lf 7986913369))) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630403) (lf 900818886352863276) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 11141079078) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 101165002326036) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3359063) (lf 129756331606096) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 10469310492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262142083443753096) (lf 819754092523339828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 1098992666072973339) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 1008913529116033048) (lf 1153035864956862502) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 86866653446174) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 14227767360) (lf 16309199059) (lf 16309199059)) (node (lf 1941737) (lf 6789149491433807593480) (lf 1941737) (lf 1941737))) (node (node (lf 117108525670547) (lf 116553870237760) (lf 1153056757825585222) (lf 117108525670547)) (node (lf 1548467) (lf 900818886352863272) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 1130537656016338952) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072827) (lf 8560117989505461846028) (lf 2072827) (lf 2072827))) (node (node (lf 101715094462601) (lf 7379409281792660979736) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670172896167502018) (lf 116553870213164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353237) (lf 16846094424) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 8560226080294565445652) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 135255768875116) (lf 9463472261)) (node (lf 57728185999369) (lf 1134992876326207516) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082885) (lf 112162266251316) (lf 114912724082885) (lf 114912724082885)) (node (lf 6912794663) (lf 1130538761970434152) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472325) (lf 86865713848350) (lf 7969930289725995352120) (lf 13758472325)) (node (lf 101717107859607) (lf 7822230222052832739358) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 116561655005256) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852679253) (lf 7969876220142187741192) (lf 7852679253) (lf 7852679253))) (node (node (lf 1237015) (lf 112163272900684) (lf 8781713156148537688168) (lf 1237015)) (node (lf 4362575901) (lf 117653516058664) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493385) (lf 9530466318) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249042656) (lf 130851414065166) (lf 17249042656) (lf 17249042656))) (node (node (lf 1286299) (lf 954846689523761176) (lf 1286299) (lf 1286299)) (node (lf 963880284776317062) (lf 138546787237932) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1843297) (lf 1130504672546062372) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 7305658333195195957270) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 7969822192339821985828) (lf 1543626759)) (node (lf 11142328850567594852366) (lf 1008892084880932892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523139599) (lf 7822338321638029361206) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449976939) (lf 9076428662987640897544) (lf 7449976939) (lf 7449976939))) (node (node (lf 14026924173) (lf 98960543219756) (lf 7969885260326791331908) (lf 14026924173)) (node (lf 35737953558569) (lf 10603724830) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 963886874261880910) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 8560262102494514708488) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171548823) (lf 639043) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 117653516173352) (lf 4228309023) (lf 4228309023)) (node (lf 680011) (lf 1130504671472320532) (lf 680011) (lf 680011)) (node (lf 3244301) (lf 7674737325460087685134) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 10201071640) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 954863182198259758) (lf 57729796874309) (lf 57729796874309)) (node (lf 1013431976714764496) (lf 140754334040102) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522881) (lf 114360350015526) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548871) (lf 3359055) (lf 130855037943876) (lf 548871)) (node (lf 88255274378863047984037892) (lf 7822131141761518780444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 117653516173358) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 1130538759554515012) (lf 1990851) (lf 1990851))) (node (node (lf 9740205143286557491204) (lf 878287699444989976) (lf 9076870031144286797860) (lf 9740205143286557491204)) (node (lf 134702322573461) (lf 9298167905236374257692) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432137) (lf 954875276826345536) (lf 14027432137) (lf 14027432137)) (node (lf 16040935654) (lf 118756383326216) (lf 16040935654) (lf 16040935654))) (node (node (lf 15944596496403) (lf 963869282075697204) (lf 8707800060372300988486) (lf 15944596496403)) (node (lf 12416614552) (lf 4295327784) (lf 12416614552) (lf 12416614552)) (node (lf 9076798002144061472918) (lf 1130494775062216712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986683961) (lf 127552744914956) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945346057) (lf 702645107706527768) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412161093) (lf 963869282075574316) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321693) (lf 13154607172) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 127553281785876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 17181573200) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 85766202294300) (lf 126455045701766) (lf 126455045701766)) (node (lf 13758980235) (lf 900818886352961588) (lf 13758980235) (lf 13758980235)) (node (lf 15906676933) (lf 1130538760359821392) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 878288799225069596) (lf 1153049059096592422) (lf 7453250302387237781643)) (node (lf 34638441930791) (lf 10603560990) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 1135030259721961536) (lf 1744981) (lf 1744981)) (node (lf 17248886993) (lf 8560036922513145774088) (lf 17248886993) (lf 17248886993))) (node (node (lf 117108525703317) (lf 138546787147840) (lf 1153040265822011472) (lf 117108525703317)) (node (lf 1564851) (lf 1135006070465789992) (lf 1564851) (lf 1564851)) (node (lf 48933972287513) (lf 1130484879725854732) (lf 48933972287513) (lf 48933972287513)) (node (lf 68727329366109) (lf 8560226075896518934540) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 119307280490633) (lf 86871619387416) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670172895966150788) (lf 524332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353181) (lf 16846258284) (lf 16980353181) (lf 16980353181)) (node (lf 3375401) (lf 114359276273686) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 17181868148) (lf 10000375941)) (node (lf 10920940896786378424328) (lf 7822230220953321111580) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 121510062301381) (lf 8265105214304626065460) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577847527) (lf 140754334613612) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 1008893184392585246) (lf 9076734934150581715000) (lf 1171471)) (node (lf 105015642742935) (lf 7527091324072197799966) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510599237781) (lf 954875276826361932) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852433461) (lf 7674737322161552801800) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830433718279) (lf 963882476215304259) (lf 47830433718279) (lf 47830433718279)) (node (lf 8389107765) (lf 918844280247222312) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905638600) (lf 1130512367651176462) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3219847) (lf 7231862345302922264590) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 954846689523777560) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 14227767340) (lf 1646665) (lf 1646665)) (node (lf 1585320401457348696) (lf 1130512369127571492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424567) (lf 91270471270436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3375481) (lf 7305793448880598712356) (lf 4764917767)) (node (lf 12282405043) (lf 918820091125661724) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806735) (lf 112162400469046) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 8559928836122088685576) (lf 1941613) (lf 1941613))) (node (node (lf 1155209) (lf 116553870237740) (lf 7969930296323065118788) (lf 1155209)) (node (lf 3825655849) (lf 7822338308443889827870) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254295) (lf 14362001486) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 9076842994153359736840) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 1008922871206674499) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702584) (lf 1135023662652096552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827037) (lf 1130533258775068692) (lf 1827037) (lf 1827037)) (node (lf 3490067) (lf 7969930266636251168782) (lf 3490067) (lf 3490067))) (node (node (lf 122606218043535) (lf 112160387203096) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259970569) (lf 109955995140142) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153045214430691536) (lf 1130522266074546232) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227973) (lf 130853024677926) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 114362497499206) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 85764994301980) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595131529) (lf 1135023662652096558) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852597349) (lf 1130522267014070342) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205152083657170948) (lf 900803493190197272) (lf 8560118003799113007142) (lf 9740205152083657170948)) (node (lf 134702591025317) (lf 86864505929758) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 13690830912) (lf 15101206729) (lf 15101206729)) (node (lf 1958125) (lf 17180983304) (lf 1958125) (lf 1958125))) (node (node (lf 46732801155093) (lf 12080144436) (lf 8560262136579375169606) (lf 46732801155093)) (node (lf 1007677) (lf 117653515894824) (lf 1007677) (lf 1007677)) (node (lf 48934106603593) (lf 891797947497889800) (lf 48934106603593) (lf 48934106603593)) (node (lf 7047159865) (lf 17181016076) (lf 7047159865) (lf 7047159865))) (node (node (lf 48932092846101) (lf 702645109988229144) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926681115941660810297348) (lf 100060793061420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389369933) (lf 13288824902) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 17181081620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 134154915053656) (lf 2483101701)) (node (lf 22542605918217) (lf 1134992876326191132) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 1008905279020466228) (lf 59928820162629) (lf 59928820162629)) (node (lf 15369543845) (lf 1130534362850115672) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888517) (lf 954848888547205148) (lf 7674728341350577111096) (lf 24740957888517)) (node (lf 34638307581975) (lf 954849988058660894) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135043605) (lf 7822338331533634011208) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153052362330144976) (lf 7674674271766769500168) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 99516339626117) (lf 109956397858851) (lf 8781713142954398154832) (lf 99516339626117)) (node (lf 1466539) (lf 963870381587218472) (lf 1466539) (lf 1466539)) (node (lf 6510288921) (lf 1130504670935449612) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050138345532) (lf 1153052355886694412) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 972861642219094152) (lf 83567179005976) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 98530627489893313900199942) (lf 112155421147180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338079) (lf 16509747227) (lf 6510338079) (lf 6510338079)) (node (lf 3506477) (lf 135249997512726) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 7969741127546529169444) (lf 13221666949)) (node (lf 11068316684945203691532) (lf 7896026204447548293148) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886822541) (lf 918834384642506806) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 1130538762775740532) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448981879698046982) (lf 13087522846) (lf 9076770962947600744504) (lf 9961448981879698046982)) (node (lf 9076653869361651925142) (lf 100066161770526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 13690847308) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706483601589) (lf 9002902895471056437256) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447049751) (lf 1135019264605519939) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 1135017065582231592) (lf 12685058205) (lf 12685058205)) (node (lf 1008925627905540248) (lf 1071941932995690510) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3482023) (lf 8707601871202370748430) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020038606868) (lf 7379508360984463310872) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 40136939708425) (lf 15033172012) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025179345) (lf 1130511269750145062) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 114360215797796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 7969885242734605287460) (lf 11208302727)) (node (lf 1482805) (lf 9298077833243826683932) (lf 1482805) (lf 1482805)) (node (lf 100948774286038799349235726) (lf 7896161326730020814902) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590604) (lf 7305577260705321746440) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114358739894408) (lf 138546787147820) (lf 9076734940747651481668) (lf 114358739894408)) (node (lf 4362543157) (lf 112160789856286) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151126) (lf 117661971955796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805189939383) (lf 1153052355618258952) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 14227767363) (lf 118208171532423) (lf 118208171532423)) (node (lf 175926223028280) (lf 15033172008) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827027) (lf 16845553686) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 1153035863346249742) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459918) (lf 7896161310237346398232) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745161) (lf 117653516058670) (lf 57730333745161) (lf 57730333745161)) (node (lf 106994141370981130044981282) (lf 1130537659237564472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 108863999754296) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 135253218738246) (lf 1597573)) (node (lf 30239724216359) (lf 918820090991149084) (lf 30239724216359) (lf 30239724216359)) (node (lf 7969930299079227113608) (lf 14362001454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 1130522267685158992) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004101) (lf 107212584894488) (lf 9076689888258703278118) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 1134993975837786142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 138546787237952) (lf 1728595) (lf 1728595)) (node (lf 17248936145) (lf 8560027915313891016712) (lf 17248936145) (lf 17248936145))) (node (node (lf 86321931657363) (lf 1135007169977540662) (lf 8781695123058330501190) (lf 86321931657363)) (node (lf 417835) (lf 116553870065704) (lf 417835) (lf 417835)) (node (lf 6510288983) (lf 1130522262853320712) (lf 6510288983) (lf 6510288983)) (node (lf 13872483031964266987576) (lf 9076545758776975998988) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 10330573028832560988168) (lf 711652306961285144) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 112713432342661) (lf 1135007169977434156) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305037) (lf 16846028880) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 7305793440084505690132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 130857453863016) (lf 4630618117)) (node (lf 57727112241161) (lf 918820090991198236) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 7822320306140008218676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927751) (lf 140754334449752) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246859) (lf 1135014318951071772) (lf 1153029269094957112) (lf 10537246859)) (node (lf 93696104703966975552176150) (lf 10603577374) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974708232082422267924) (lf 1135017065582280776) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880275) (lf 9076626821371245559816) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309074) (lf 1135017070347386952) (lf 9003056061838852423768) (lf 7822230220957885309074)) (node (lf 9224227824150015983770) (lf 109955995140136) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311441764505) (lf 1130522263121756172) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445872513900345000124) (lf 91268994875406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878684850651272) (lf 83565971079192) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 118210990497927) (lf 13690830892) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101321431) (lf 2097307) (lf 15101321431) (lf 15101321431)) (node (lf 3522863) (lf 7305649325995941199894) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 9076545771971115532324) (lf 1006706695)) (node (lf 34637770711055) (lf 918820090991345692) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 12214337590) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047028777) (lf 76974940848136) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671480967) (lf 123158389325864) (lf 1153049060304551992) (lf 10671480967)) (node (lf 1515577) (lf 954849988058808350) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 9298122895628379537484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134705544077493) (lf 8707800026287440527368) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615582834835) (lf 116561319460942) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592311) (lf 1008918473160097832) (lf 4362592311) (lf 4362592311)) (node (lf 1007709) (lf 9932333076) (lf 1007709) (lf 1007709)) (node (lf 3211529) (lf 8560036925811680657422) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 100065759117336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745223) (lf 100059853537326) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345474265) (lf 1130533259983028262) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408193) (lf 134151425392676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 8560262117887677497380) (lf 13355835527)) (node (lf 64325255864357) (lf 1134992876326469660) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412361) (lf 117659958689846) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484325) (lf 7305586267904576503816) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 112155286683683) (lf 9003056050843736145988) (lf 5570207763)) (node (lf 35737953443865) (lf 7896161313535881281566) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804250415303) (lf 123159664394326) (lf 135804250415303) (lf 135804250415303)) (node (lf 1112522164304265398) (lf 1152999579327774732) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 581699) (lf 123151745138732) (lf 581699) (lf 581699)) (node (lf 1728715) (lf 1130531059885998102) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 1153051256509267982) (lf 3408153) (lf 3408153))) (node (node (lf 352291) (lf 123155503644696) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 963880277192015918) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163)) (node (lf 3293511) (lf 129754720993336) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 118760409858116) (lf 155653)) (node (lf 1466531) (lf 711654507326717980) (lf 1466531) (lf 1466531)) (node (lf 119310502125705) (lf 1008918473160097838) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 1130533261996294212) (lf 1990891) (lf 1990891))) (node (node (lf 40133852209159) (lf 3539325) (lf 9076843009546522525732) (lf 40133852209159)) (node (lf 93091568025196665124454420) (lf 8265105201110486532124) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1513262256791060552) (lf 963880277192015936) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 61030076637231) (lf 107761266884616) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14161207443) (lf 918833285130903604) (lf 1153056757691367492) (lf 14161207443)) (node (lf 12416630964) (lf 123155906297886) (lf 12416630964) (lf 12416630964)) (node (lf 8191327264458147414166) (lf 1130484879457419272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913337) (lf 107761535320076) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759301653) (lf 16912449603) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 918833285130780716) (lf 1663171) (lf 1663171)) (node (lf 6510321749) (lf 16845684774) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 107762072190996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3408215) (lf 130855843250256) (lf 1204363)) (node (lf 127005875298439) (lf 85764994334748) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 7896026217641687826484) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 1098992666543030352) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 1135014318682636312) (lf 8560262118987189125158) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 963857187447603230) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 1008923970718318656) (lf 14295916691) (lf 14295916691)) (node (lf 17248919761) (lf 7305658325498614562824) (lf 17248919761) (lf 17248919761))) (node (node (lf 117110136283283) (lf 117653516058659) (lf 8560262142076933308496) (lf 117110136283283)) (node (lf 1548459) (lf 918833285130780712) (lf 1548459) (lf 1548459)) (node (lf 6510288981) (lf 1130538755527983112) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 8707691942095406694412) (lf 2056435) (lf 2056435))) (node (node (lf 119307280507017) (lf 711652309242986520) (lf 119307280507017) (lf 119307280507017)) (node (lf 7822338331541218279556) (lf 117653516058668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832803997) (lf 15570526312) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 90170020102166) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 135255903092846) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 10469359644) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130305886871749) (lf 12080234548) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577798375) (lf 140754334580840) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758603405) (lf 918841536971112478) (lf 8560226100085774745656) (lf 13758603405)) (node (lf 135802102669479) (lf 9297969747952281223198) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 117661166649416) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329415253) (lf 8560172030501967134728) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 30238247673875) (lf 954875276826345507) (lf 9076897090125446414440) (lf 30238247673875)) (node (lf 8389140541) (lf 123151745286184) (lf 8389140541) (lf 8389140541)) (node (lf 123709622493337) (lf 16845488142) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 135249460641806) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 1134990677302935576) (lf 1302683) (lf 1302683)) (node (lf 1035937878814244998) (lf 639020) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 53332555800657) (lf 891802890870751259) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522869) (lf 7674674279463350894614) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 8560118002699601379364) (lf 2617368583)) (node (lf 1466419) (lf 1134992876326354972) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 7896125297933001785398) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 6051171642093026263048) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171593) (lf 112161125400620) (lf 8560181070686570725444) (lf 1171593)) (node (lf 35737953558553) (lf 900806792127774750) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106587207) (lf 1135023662652096590) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041811574325428) (lf 1153040260990173192) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100615582834823) (lf 1597518) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228243487) (lf 123151745400872) (lf 4228243487) (lf 4228243487)) (node (lf 1007699) (lf 1130511268542185492) (lf 1007699) (lf 1007699)) (node (lf 3162383) (lf 7969885230639977381902) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777399830) (lf 900803493592891416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120437257) (lf 963870381587218478) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153045214564942040) (lf 1130511270958104632) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 118758396592166) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 134153572876356) (lf 155659)) (node (lf 88255274414891845003001860) (lf 7895918118056491204636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455598217) (lf 639022) (lf 114912455598217) (lf 114912455598217)) (node (lf 8929278100447367282850) (lf 140754334285892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152082650513412) (lf 711652308504789016) (lf 1153052357497307172) (lf 9740205152082650513412)) (node (lf 103916265447589) (lf 123155772080156) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 963882476215304256) (lf 15101206733) (lf 15101206733)) (node (lf 16040960233) (lf 127552476479496) (lf 16040960233) (lf 16040960233))) (node (node (lf 29139004465171) (lf 1008905279020490804) (lf 9002947965552190685254) (lf 29139004465171)) (node (lf 516157) (lf 109955994976296) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 1130504670667014152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597337) (lf 129751768203276) (lf 7852597337) (lf 7852597337))) (node (node (lf 48932092846103) (lf 702645107840745496) (lf 48932092846103) (lf 48932092846103)) (node (lf 97926681115943860034904130) (lf 1135006070465789996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241820749) (lf 13154345028) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 129752305074196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3539287) (lf 127557845188696) (lf 1089541)) (node (lf 1035927981061849222) (lf 918820090991181852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053954476615417994) (lf 918833285130879028) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676901) (lf 140754334384208) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 900827138327379996) (lf 1153051258119880742) (lf 1155085)) (node (lf 31339772698647) (lf 86865713938462) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 15033172032) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105577) (lf 8707610875103090622472) (lf 2105577) (lf 2105577))) (node (node (lf 99516071190661) (lf 548928) (lf 8707908152260916215888) (lf 99516071190661)) (node (lf 1564843) (lf 12080021544) (lf 1564843) (lf 1564843)) (node (lf 5973385241) (lf 9396248588) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050675347548) (lf 9076734909961325903884) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 119309428007061) (lf 83565836828696) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630279) (lf 954873077803057196) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 16846274670) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 118757322850326) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3228003) (lf 17181884534) (lf 11074117765)) (node (lf 3154485291) (lf 7896017197248293535772) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 117659824472116) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911047) (lf 1130537662861443182) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750411) (lf 1134993975838007326) (lf 1153035866164822072) (lf 25840603750411)) (node (lf 135801968320663) (lf 7896026205547059920926) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 963882476215320652) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 7969885227341442498568) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447000599) (lf 963882483530252364) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 109956397858856) (lf 4094009373) (lf 4094009373)) (node (lf 8265118743802991411352) (lf 1130517865209397262) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3260675) (lf 7305649321597894688782) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 1008889885857529880) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120453701) (lf 1135024762163740716) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457348688) (lf 1130534359360454692) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506487) (lf 101166076067876) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3408249) (lf 7969876235535350530084) (lf 4765048839)) (node (lf 12148170899) (lf 7822338307344378200092) (lf 12148170899) (lf 12148170899)) (node (lf 61028197556295) (lf 954863182198456374) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478765) (lf 8707502788712033533960) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14026907785) (lf 117653516083244) (lf 8560226106682844512324) (lf 14026907785)) (node (lf 3825655833) (lf 7896125284738862252062) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 15033172046) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 1153049057083326472) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 1008922877850550356) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 14227767336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643)) (node (lf 3178773) (lf 8560226076996030562318) (lf 3178773) (lf 3178773))) (node (node (lf 855771350710796430) (lf 954846689524039704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333810761) (lf 112155286831150) (lf 57730333810761) (lf 57730333810761)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877)) (node (lf 3260741) (lf 135251071254566) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 118760544075846) (lf 1106053)) (node (lf 1026919682161262724) (lf 810733698323644444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119311039013001) (lf 14227767342) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 1130531063107223622) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778631) (lf 900827138058944536) (lf 9076626837863919976486) (lf 10268778631)) (node (lf 134702591025301) (lf 86865713889310) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 116553870327872) (lf 15101206729) (lf 15101206729)) (node (lf 17248936169) (lf 6125057697579801018376) (lf 17248936169) (lf 17248936169))) (node (node (lf 29139004465157) (lf 13087703092) (lf 8781623065464292442182) (lf 29139004465157)) (node (lf 516147) (lf 123151745122344) (lf 516147) (lf 516147)) (node (lf 5973401685) (lf 1130512367248523272) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825560) (lf 6789140486433576091660) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48932092846089) (lf 8264843990133075312664) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681115943859833552900) (lf 954863182198259756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241755165) (lf 13288562758) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 7305649324896429572116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 135254426697816) (lf 4630585349)) (node (lf 57727112241189) (lf 10469343260) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 1135006070465888308) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944167) (lf 1130537661385048152) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 954870333855924252) (lf 8560172056890246201400) (lf 42334217805837)) (node (lf 65424633159703) (lf 963857187447619614) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 112163608428616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 8560117987306438590472) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670533) (lf 109962102161480) (lf 1153051260938453072) (lf 117108525670533)) (node (lf 2056371) (lf 1008906378532012072) (lf 2056371) (lf 2056371)) (node (lf 5973286937) (lf 1130511268005314572) (lf 5973286937) (lf 5973286937)) (node (lf 114852565098911132447113276) (lf 82472901722126) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 972878684850667668) (lf 900803493189976088) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 98531217785703672605851654) (lf 954875276826345516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6376054863) (lf 16510050422) (lf 6376054863) (lf 6376054863)) (node (lf 3359023) (lf 17181098006) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 8560036937906308562980) (lf 13221798021)) (node (lf 11068532865973856059428) (lf 9297978754052024352796) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898132676) (lf 100060793143350) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 140754334679156) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593097067773902854) (lf 10939121704) (lf 8707908139066776682552) (lf 9961593097067773902854)) (node (lf 9076626847213796245654) (lf 900806791725056030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 7896161338824648720460) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 1153030365385375752) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84023517438318590189256710) (lf 13690830915) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16980091061) (lf 13422362664) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627771322520) (lf 1130534357884059662) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3514795) (lf 8781388847497343172622) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606860) (lf 98966247473176) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933703852103) (lf 16912449580) (lf 48933703852103) (lf 48933703852103)) (node (lf 141302345490649) (lf 1130517866820010022) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506491) (lf 118758262374436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 8560181053094384680996) (lf 13355786375)) (node (lf 29140480991253) (lf 112160655638556) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 8265096208204882935862) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 7674512142180183867400) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1204243) (lf 1335340) (lf 1153035866970128452) (lf 1204243)) (node (lf 31339638497305) (lf 954849988058923038) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038939215052822) (lf 123159530176596) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805928259798) (lf 9076897037348888281096) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782210711) (lf 14228676692) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223011896) (lf 16912449576) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827019) (lf 1130504671606538262) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 8560262105793049591822) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140077751713934) (lf 9298113859841822457880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135164195684672269221896) (lf 123151745286190) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892581) (lf 1130538758749208632) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 114361557975096) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 17181491270) (lf 1138823)) (node (lf 56628003282983) (lf 954848888546983964) (lf 56628003282983) (lf 56628003282983)) (node (lf 8560226109437932765320) (lf 1135030259721961518) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 1130531063778312272) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490135177) (lf 954846689523949592) (lf 8560226090190170095654) (lf 13490135177)) (node (lf 9002857885867424759972) (lf 10603528222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 639040) (lf 5839167571) (lf 5839167571)) (node (lf 2105583) (lf 8707601867903835865096) (lf 2105583) (lf 2105583))) (node (node (lf 99516071190675) (lf 12214362166) (lf 9003056051943247773766) (lf 99516071190675)) (node (lf 1007667) (lf 123151745138728) (lf 1007667) (lf 1007667)) (node (lf 53332287348761) (lf 1130531058946473992) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338057388088) (lf 1153012773467504652) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573028832560971784) (lf 711652307095502872) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 117111478853765) (lf 12214255660) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980386013) (lf 14496235547) (lf 16980386013) (lf 16980386013)) (node (lf 3260709) (lf 7674728321559367811092) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 134155988795496) (lf 2483200005)) (node (lf 31338833158153) (lf 954848888547033116) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344237589254090412032012) (lf 109963242962996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927719) (lf 1130533264412213352) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758472331) (lf 10469531676) (lf 7674737348549831868472) (lf 13758472331)) (node (lf 93696104730989123407757334) (lf 810734798640676894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 13422411848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 1153022668803866632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230218758660702340) (lf 13422362691) (lf 9076843038133824847960) (lf 7822230218758660702340)) (node (lf 1548349) (lf 112155286831144) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 1130531059214909452) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445872513899808129212) (lf 108861181181966) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 237595) (lf 810731499300421656) (lf 237595) (lf 237595)) (node (lf 127007083520135) (lf 116553870327852) (lf 127007083520135) (lf 127007083520135)) (node (lf 15101321375) (lf 2097403) (lf 15101321375) (lf 15101321375)) (node (lf 3375413) (lf 8560027923010472411158) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1153012775078117412) (lf 1543577607)) (node (lf 61026049777679) (lf 85767141982236) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 7527172402059630149686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282128667113555558440) (lf 6789032397843495747592) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86871016292486) (lf 138546787147816) (lf 9076897063737167347768) (lf 86871016292486)) (node (lf 35737953558581) (lf 963857187447767070) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 117661435084876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980628) (lf 9002947931467330224136) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118207768879251) (lf 117660831105102) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592303) (lf 1135019264605519912) (lf 4362592303) (lf 4362592303)) (node (lf 761883) (lf 16845537300) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 7231952417295469838350) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873428) (lf 83568118726680) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933166964745) (lf 900819985864507438) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345474257) (lf 1130534359494672422) (lf 141302345474257) (lf 141302345474257)) (node (lf 3440961) (lf 135250937036836) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 9076770951952484466724) (lf 11208417415)) (node (lf 64325255864341) (lf 10469621788) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 123157516910646) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 7674521149379438624776) (lf 15906676941) (lf 15906676941))) (node (node (lf 82814444134824463330082835) (lf 10939383854) (lf 9076843027138708570180) (lf 82814444134824463330082835)) (node (lf 4362543145) (lf 9298113863140357341214) (lf 4362543145) (lf 4362543145)) (node (lf 119311441649815) (lf 138552827412566) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805122822326) (lf 6051207673089068548108) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7896026202252887867526) (lf 14362894422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 376876) (lf 614467) (lf 614467)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 1153052356020912142) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 138548666662936) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 13422362670) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 936856485035114564) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 135252279214136) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 127556503011396) (lf 286725)) (node (lf 1351717) (lf 7526983236581629083676) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 1135019264605519918) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 1130534361507938372) (lf 1925315) (lf 1925315))) (node (node (lf 40134926082057) (lf 3383707) (lf 8781713118765142343716) (lf 40134926082057)) (node (lf 93091568025198314593222676) (lf 9298122869240100470812) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 1135017065582231616) (lf 123709085556937) (lf 123709085556937)) (node (lf 1648378493627318350) (lf 108860778528776) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7748434236364146507923) (lf 954862082686738484) (lf 7969930297422576746566) (lf 7748434236364146507923)) (node (lf 101717040857240) (lf 138549069316126) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798002144061571222) (lf 1130485978969063432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815065) (lf 108861046964236) (lf 7986815065) (lf 7986815065))) (node (node (lf 48929945346069) (lf 16913031292) (lf 48929945346069) (lf 48929945346069)) (node (lf 1728707) (lf 98961281417260) (lf 1728707) (lf 1728707)) (node (lf 6510321741) (lf 16845832248) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 114359142055956) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3424599) (lf 134154378182736) (lf 1597579)) (node (lf 100066766635142) (lf 810733698323677212) (lf 100066766635142) (lf 100066766635142)) (node (lf 5302231115) (lf 8264961099116549947444) (lf 5302231115) (lf 5302231115)) (node (lf 15638241445) (lf 1130537660848177232) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 10201096216) (lf 8707908129171172032550) (lf 13624254603)) (node (lf 1499191) (lf 1008893184392396830) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1135024762163740736) (lf 14430134419) (lf 14430134419)) (node (lf 2105581) (lf 7674593206973476683784) (lf 2105581) (lf 2105581))) (node (node (lf 86321931657349) (lf 117653516083264) (lf 8707836094666878156880) (lf 86321931657349)) (node (lf 1548443) (lf 954862082686615592) (lf 1548443) (lf 1548443)) (node (lf 53332287332377) (lf 140754333794312) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056427) (lf 1153022669072302092) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007063) (lf 7822131139562495524888) (lf 119309428007063) (lf 119309428007063)) (node (lf 8412634141899923931268) (lf 123151745286188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353229) (lf 16846225512) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 101165136543766) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 17181818990) (lf 11074084997)) (node (lf 10920940896786378440740) (lf 810733699129049116) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 112713566560397) (lf 9298113875234985246772) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257863) (lf 1130534364192292972) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 107212987547678) (lf 8707800052675719594040) (lf 112710479093893)) (node (lf 135802102669463) (lf 98966650126366) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 123158724870216) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 9002893888271801679880) (lf 8389566549) (lf 8389566549))) (node (node (lf 30238650343447) (lf 954875276826345539) (lf 1153052362329145452) (lf 30238650343447)) (node (lf 4094074925) (lf 138546787123240) (lf 4094074925) (lf 4094074925)) (node (lf 119311307448473) (lf 1130494775464869902) (lf 119311307448473) (lf 119311307448473)) (node (lf 3187075) (lf 17181032462) (lf 3187075) (lf 3187075))) (node (node (lf 1269907) (lf 10200907800) (lf 1269907) (lf 1269907)) (node (lf 8486466154191170060422) (lf 963886874261880876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738600517712) (lf 891802896575283236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 8707800033984021921814) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 9076626836764408348708) (lf 4764852231)) (node (lf 3691421747) (lf 10469507100) (lf 3691421747) (lf 3691421747)) (node (lf 44535523106831) (lf 8265060179407863906358) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943787) (lf 6124958618387998687240) (lf 16040943787) (lf 16040943787))) (node (node (lf 14026924169) (lf 112163272884268) (lf 9002902928456405270596) (lf 14026924169)) (node (lf 4362543159) (lf 9298059819944828796958) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254343) (lf 14227767374) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 8707908112678497615880) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879239) (lf 963886874261880899) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819292319) (lf 138546787237928) (lf 12819292319) (lf 12819292319)) (node (lf 679963) (lf 1130517865612050452) (lf 679963) (lf 679963)) (node (lf 3211535) (lf 8560181040999756775438) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613777399822) (lf 109961363914776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333745221) (lf 1008906378532012078) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153045214564942032) (lf 1130512370469748792) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 127554489745446) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 135253084520516) (lf 286739)) (node (lf 98967120789636) (lf 9297870667660967264284) (lf 98967120789636) (lf 98967120789636)) (node (lf 128107668906181) (lf 963886874261880878) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 936857584546742342) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869319544422404) (lf 83567380365336) (lf 1153055656032239652) (lf 79791760605869319544422404)) (node (lf 103916265447573) (lf 138548935098396) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206733) (lf 1008918473160097856) (lf 15101206733) (lf 15101206733)) (node (lf 17248936173) (lf 129751499767816) (lf 17248936173) (lf 17248936173))) (node (node (lf 29139004497941) (lf 1135006070465912884) (lf 9076734941847163109446) (lf 29139004497941)) (node (lf 499763) (lf 5234851880) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 882790748243132424) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 130851279847436) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759285257) (lf 6641530511643681980440) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926090784102505085681668) (lf 12080021548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369941) (lf 16845930564) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 134150351650836) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3359067) (lf 129756868477016) (lf 872488965)) (node (lf 1035927981061849222) (lf 85767141818396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 98961281515572) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 1130531064315183192) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 918820090991370268) (lf 1153052357631524902) (lf 24740957888523)) (node (lf 65424767508519) (lf 918821190502826014) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 16912449600) (lf 48933972254741) (lf 48933972254741)) (node (lf 1908945) (lf 9002758780282980319240) (lf 1908945) (lf 1908945))) (node (node (lf 117108257235077) (lf 1597504) (lf 9003056057440805912656) (lf 117108257235077)) (node (lf 1564827) (lf 100059853537320) (lf 1564827) (lf 1564827)) (node (lf 6510288969) (lf 16845471756) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347516) (lf 1153035863212032012) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119309428007049) (lf 810731499300388888) (lf 119309428007049) (lf 119309428007049)) (node (lf 47834058006599) (lf 1135017065582231596) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338135) (lf 16375832692) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 127553416003606) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 6789149506826970382372) (lf 13221601413)) (node (lf 128654337392778) (lf 98966515908636) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724033677) (lf 123157382692916) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911015) (lf 1130538762373087342) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750407) (lf 1135014319085289502) (lf 8560262128882793775160) (lf 25840603750407)) (node (lf 7010591510958326464662) (lf 8264961087021922041886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 1008918473160114252) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576213) (lf 8560181037701221892104) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650327059) (lf 1008918473160097859) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107757) (lf 954873077803057192) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638552) (lf 1130531059349127182) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326211) (lf 7969732108252646506510) (lf 3326211) (lf 3326211))) (node (node (lf 51129237020685) (lf 10200924184) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964805) (lf 14362001452) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401457315920) (lf 1130537657895387172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522871) (lf 107763145932836) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597689991) (lf 3424633) (lf 8560172045895129923620) (lf 9597689991)) (node (lf 12282388627) (lf 7896125283639350624284) (lf 12282388627) (lf 12282388627)) (node (lf 61028197523471) (lf 1008906378532208694) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792429613) (lf 81372987424776) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1712269) (lf 123151745310764) (lf 8707800059272789360708) (lf 1712269)) (node (lf 35737953542185) (lf 8265060166213724373022) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151174) (lf 16912449614) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798700558169410289718) (lf 8781713103371979554824) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145171) (lf 1135023662652096579) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702584) (lf 14362001448) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810635) (lf 140754333892628) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 8707800029585975410702) (lf 3195157) (lf 3195157))) (node (node (lf 999886538786652302) (lf 963853888912998424) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852041) (lf 5235015726) (lf 48933703852041) (lf 48933703852041)) (node (lf 843843) (lf 1130533261190987832) (lf 843843) (lf 843843)) (node (lf 3293509) (lf 17181229094) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 127556637229126) (lf 1138821)) (node (lf 1026919682161262724) (lf 819740897712603164) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668906121) (lf 1008923970718318638) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258149) (lf 1130534361642156102) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004103) (lf 918817891968114712) (lf 1153022670817132582) (lf 13490004103)) (node (lf 134702859460773) (lf 918821190502776862) (lf 134702859460773) (lf 134702859460773)) (node (lf 1712329) (lf 117653516173376) (lf 1712329) (lf 1712329)) (node (lf 16040927441) (lf 6789140484234552836104) (lf 16040927441) (lf 16040927441))) (node (node (lf 46732801187861) (lf 100059853537315) (lf 9002983994349209714758) (lf 46732801187861)) (node (lf 516123) (lf 360488) (lf 516123) (lf 516123)) (node (lf 48934106603545) (lf 936833943771676680) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338862825528) (lf 7305649320498383061004) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330428896601853558792) (lf 9297861658262689251352) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 117111747322053) (lf 963870381587218476) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 16845946950) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 7674674278363839266836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 17181638744) (lf 1409392645)) (node (lf 31338833174537) (lf 819740897712652316) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 12080119860) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274567) (lf 1108004263844298840) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797112474035109892) (lf 963856087936163868) (lf 8707746009480191049784) (lf 9887797112474035109892)) (node (lf 93696104730989123407855654) (lf 1008893184392413214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 954873077803106376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 8707691939896383438856) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 109964249645128) (lf 1153052360450097232) (lf 117110136348821)) (node (lf 2056363) (lf 1135007169977434152) (lf 2056363) (lf 2056363)) (node (lf 123709622509781) (lf 1130517865075179532) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224719085) (lf 6051207674188580175886) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7969822186296669536392) (lf 1008889885857480728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 98531217821732469624815622) (lf 963882476215304236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376054815) (lf 16509788278) (lf 6376054815) (lf 6376054815)) (node (lf 3408175) (lf 6125057705276382412822) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 8707610890496253411364) (lf 7231862348606289805445)) (node (lf 11068532865973856059404) (lf 100066027552796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8117504253868195217548) (lf 1008906378532094006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 140753998143606) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 109955995164712) (lf 9003056044246666379320) (lf 9961593105863866925062)) (node (lf 9076653869361651826838) (lf 918821190502973470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 9298113888429124780108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461493) (lf 7969930263337716285448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84023517546404981246148614) (lf 13691805772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091037) (lf 112155421147176) (lf 16980091037) (lf 16980091037)) (node (lf 778333) (lf 1130537656418992142) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 9076536752677232869390) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663780156267462668) (lf 819738699360550936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729796874311) (lf 98960341893166) (lf 57729796874311) (lf 57729796874311)) (node (lf 141302345490641) (lf 1130522264866586662) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 9076689887159191650340) (lf 10134610055)) (node (lf 64324987412517) (lf 954848888547295260) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523156041) (lf 116560447045686) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484331) (lf 8559955857719852957704) (lf 16980484331) (lf 16980484331))) (node (node (lf 1543675923) (lf 548908) (lf 8560262135479863541828) (lf 1543675923)) (node (lf 3825639465) (lf 1134993975838097438) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 138552693194836) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259766) (lf 78074720927756) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782145159) (lf 1008923977362178134) (lf 118209782145159) (lf 118209782145159)) (node (lf 1597507) (lf 4295344172) (lf 1597507) (lf 1597507)) (node (lf 2056415) (lf 1130511268676403222) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 8781623034677966864398) (lf 3277079) (lf 3277079))) (node (node (lf 303139) (lf 116558433779736) (lf 303139) (lf 303139)) (node (lf 114912455614661) (lf 138546787123246) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 140754334187576) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 118759604551736) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 118761215164496) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1008892084880736284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262138234951729288) (lf 15033172014) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 1130533262801600592) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803497552822404) (lf 954870333587488792) (lf 8707800042780114944038) (lf 900803497552822404)) (node (lf 9002857885867424759956) (lf 810734797835304990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151123) (lf 963886874261880896) (lf 5839151123) (lf 5839151123)) (node (lf 1958097) (lf 9002749773083725561864) (lf 1958097) (lf 1958097))) (node (node (lf 117108257235091) (lf 13087719478) (lf 9076843028238220197958) (lf 117108257235091)) (node (lf 94905178124558540946620442) (lf 376872) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401673) (lf 1130533257969762312) (lf 5973401673) (lf 5973401673)) (node (lf 1693417238545760312) (lf 7231952416195958210572) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 84122774184073) (lf 6641539518842936737816) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377247941) (lf 112155286831148) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101304989) (lf 14496784472) (lf 15101304989) (lf 15101304989)) (node (lf 3309861) (lf 8560172037099036901396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 135255500439656) (lf 4630683653)) (node (lf 57728185999397) (lf 963856087935991836) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 7822338320538517733428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798663) (lf 1130534363923857512) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093899) (lf 13087506460) (lf 8781541992974418231352) (lf 112710479093899)) (node (lf 101717107957927) (lf 7527082316872943042590) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 7896161336625625464904) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 13423370312) (lf 9076897081329353392216) (lf 7822230220957683957892)) (node (lf 4362575925) (lf 5235015720) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509721) (lf 1130533258238197772) (lf 123709622509721) (lf 123709622509721)) (node (lf 9335178535360133824700) (lf 114358739402766) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 253979) (lf 83567179038744) (lf 253979) (lf 253979)) (node (lf 127008023044231) (lf 117653516173356) (lf 127008023044231) (lf 127008023044231)) (node (lf 14967038111) (lf 1130494776941264932) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 8707601875600417259542) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 7231952429390097743908) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 954848888547180572) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898083468) (lf 900819986267308086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257865) (lf 7305541231908302716936) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722761) (lf 1335336) (lf 1153056756886061112) (lf 9597722761)) (node (lf 31339772813353) (lf 1008893184392560670) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 123158993305676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980596) (lf 9076734907762302648328) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87421443301511) (lf 123151745400899) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592287) (lf 13690830888) (lf 4362592287) (lf 4362592287)) (node (lf 778323) (lf 1130493676355878932) (lf 778323) (lf 778323)) (node (lf 3326217) (lf 7305739393590442262542) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873420) (lf 954846689523925016) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729259986953) (lf 918834384642424878) (lf 57729259986953) (lf 57729259986953)) (node (lf 141302345441489) (lf 1130537658029604902) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473729) (lf 17181212708) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 8707908128071660404772) (lf 13355901063)) (node (lf 64324987297813) (lf 7896161312436369653788) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513254010252525640) (lf 138550679928886) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16980484301) (lf 90169080578056) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 123151745310766) (lf 9003074065242245660740) (lf 10134659219)) (node (lf 4362543129) (lf 116558836432926) (lf 4362543129) (lf 4362543129)) (node (lf 135804250415255) (lf 138553498501216) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 7674521151578461880332) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551422750854) (lf 1135030259721961539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 680003) (lf 819754091852234796) (lf 680003) (lf 680003)) (node (lf 2056395) (lf 11006861348) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 7674521155976508391444) (lf 3490073) (lf 3490073))) (node (node (lf 1351843) (lf 711654505984540700) (lf 1351843) (lf 1351843)) (node (lf 119311039013063) (lf 112155421147182) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990887) (lf 1130517868833275972) (lf 1990887) (lf 1990887)) (node (lf 3457353) (lf 17181376568) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 129755526299716) (lf 548869)) (node (lf 29140078370853) (lf 711654508266242076) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013061) (lf 13690830894) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 1130537660042870852) (lf 1925283) (lf 1925283))) (node (node (lf 9740061028098481635332) (lf 112163272884259) (lf 1153051257985663012) (lf 9740061028098481635332)) (node (lf 134702322573477) (lf 117658213859356) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 13422362688) (lf 14027432137) (lf 14027432137)) (node (lf 13503516619794991923246) (lf 114358336749576) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 954870335466537012) (lf 8560226107782356140102) (lf 1220629)) (node (lf 12416630936) (lf 3087368232) (lf 12416630936) (lf 12416630936)) (node (lf 9076770979996205891734) (lf 16845438984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815033) (lf 114358605185036) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759301641) (lf 5829873772398985314328) (lf 31337759301641) (lf 31337759301641)) (node (lf 1613893) (lf 954862082686615596) (lf 1613893) (lf 1613893)) (node (lf 8389402717) (lf 13153894427) (lf 8389402717) (lf 8389402717)) (node (lf 3490077) (lf 118757188632596) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3473751) (lf 135253889826896) (lf 1597587)) (node (lf 126456052375714) (lf 819740897712635932) (lf 126456052375714) (lf 126456052375714)) (node (lf 15772262603) (lf 100067638165556) (lf 15772262603) (lf 15772262603)) (node (lf 16443613413) (lf 1107999865797787728) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 13087473688) (lf 9003056034351061729318) (lf 13624270987)) (node (lf 31339772796967) (lf 1134993975837818910) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 14362001472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1941713) (lf 7969741112153366380552) (lf 1941713) (lf 1941713))) (node (node (lf 99516339658901) (lf 123151745310784) (lf 9076770976141740277840) (lf 99516339658901)) (node (lf 2056381) (lf 963869282075574312) (lf 2056381) (lf 2056381)) (node (lf 5973385289) (lf 1130481581190922252) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 7674737324360576057356) (lf 2072701) (lf 2072701))) (node (node (lf 101715094446217) (lf 7895918115857467949080) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412670170696942895236) (lf 138546787123244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832738461) (lf 15838699628) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 108861718052886) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 135256305746036) (lf 13221568645)) (node (lf 10920940896786378440712) (lf 7527082315773431414812) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 130305886871693) (lf 116560312827956) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257831) (lf 1130537662727225452) (lf 15638257831) (lf 15638257831))) (node (node (lf 918820095354028164) (lf 954849988058832926) (lf 8781587028970692018232) (lf 918820095354028164)) (node (lf 100617327796375) (lf 819741997895434270) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007239381) (lf 138551887888456) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566517) (lf 1153029265873731592) (lf 8389566517) (lf 8389566517))) (node (node (lf 47830836387863) (lf 954875284275494988) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074909) (lf 524328) (lf 4094074909) (lf 4094074909)) (node (lf 123709622395033) (lf 1130511268139532302) (lf 123709622395033) (lf 123709622395033)) (node (lf 3195139) (lf 6125057700878335901710) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 83567179055128) (lf 1269899) (lf 1269899)) (node (lf 1035945575395639430) (lf 1135023662652096556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 12986944728738600517712) (lf 891802894427799588) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 9002947939163911618582) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617434119) (lf 3309943) (lf 1153022670682914852) (lf 2617434119)) (node (lf 7717953587) (lf 109961632350236) (lf 7717953587) (lf 7717953587)) (node (lf 52232238784527) (lf 9298077847537477845046) (lf 52232238784527) (lf 52232238784527)) (node (lf 15772246187) (lf 6789041405042750504968) (lf 15772246187) (lf 15772246187))) (node (node (lf 1712271) (lf 10939383852) (lf 1153030369411907652) (lf 1712271)) (node (lf 31339772715033) (lf 109961766567966) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106488855) (lf 1135024762163740750) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896983) (lf 9003056017858387312648) (lf 7986896983) (lf 7986896983))) (node (node (lf 118209782161559) (lf 963886881576763476) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819284126) (lf 639016) (lf 12819284126) (lf 12819284126)) (node (lf 104576584825608356753915930) (lf 1130531059751780372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244303) (lf 1153030365788028942) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572064459407374) (lf 9298077831044803428376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933166948361) (lf 12214255662) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153045214564909264) (lf 1130517868027969592) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195205) (lf 129753513033766) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 17181474884) (lf 548883)) (node (lf 125356406513826) (lf 86871887822876) (lf 125356406513826) (lf 125356406513826)) (node (lf 119310502109321) (lf 1008922871206674478) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315726437) (lf 1130517868967493702) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205152083657170950) (lf 810731500307120152) (lf 7674674288259443916838) (lf 9740205152083657170950)) (node (lf 101716973625493) (lf 86864371712030) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712333) (lf 1135019264605519936) (lf 1712333) (lf 1712333)) (node (lf 16040960209) (lf 135249057988616) (lf 16040960209) (lf 16040960209))) (node (node (lf 46731190542357) (lf 1135014320561684532) (lf 1153035867104346182) (lf 46731190542357)) (node (lf 499739) (lf 116553870049320) (lf 499739) (lf 499739)) (node (lf 53332287348821) (lf 1130511267736879112) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852466233) (lf 135249326424076) (lf 7852466233) (lf 7852466233))) (node (node (lf 48929945329673) (lf 702645109048705048) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926681079912863791333380) (lf 100059853537324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820701) (lf 13288128539) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 135249863294996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 130856380121176) (lf 1409359877)) (node (lf 31338833174565) (lf 954848888547016732) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 954862082686713908) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 1130533263338471512) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932939) (lf 918841536836894748) (lf 1153056755678101542) (lf 42333143932939)) (node (lf 65424767508503) (lf 86866653462558) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610133) (lf 918844280381472840) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105553) (lf 1153012773199069192) (lf 2105553) (lf 2105553))) (node (node (lf 117110136316053) (lf 918844288233209928) (lf 9076843033735778336848) (lf 117110136316053)) (node (lf 2056383) (lf 900819985864507432) (lf 2056383) (lf 2056383)) (node (lf 53332287234073) (lf 1130494775330652172) (lf 53332287234073) (lf 53332287234073)) (node (lf 14020088513050675216444) (lf 9076842996352382992396) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 828746454143238280) (lf 819738698689347608) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 47834057990151) (lf 13422362668) (lf 47834057990151) (lf 47834057990151)) (node (lf 6510338127) (lf 16846323828) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 129752439291926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 7305658340891777351716) (lf 11074183301)) (node (lf 59926403915789) (lf 819740898383806492) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 138550545711156) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781959) (lf 140754334629998) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863667727) (lf 10603749406) (lf 9002983986652628320312) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 9297978755151535980574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 1135019264605536332) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576181) (lf 8707754990291166740488) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371475) (lf 1008918479804039244) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107741) (lf 963880277192015912) (lf 8389107741) (lf 8389107741)) (node (lf 977398781112287384) (lf 1130533258372415502) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3449251) (lf 8560027918612425900046) (lf 3449251) (lf 3449251))) (node (node (lf 10478020865789331144716) (lf 810731500105793560) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259987013) (lf 1135030259721961516) (lf 57729259987013) (lf 57729259987013)) (node (lf 1585320401323098192) (lf 1130504672680280102) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359035) (lf 108862657576996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 9076680879959936892964) (lf 10134560903)) (node (lf 16308953267) (lf 8265060165114212745244) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465414) (lf 12214452278) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 7231790284410349322248) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1712265) (lf 138546786959395) (lf 9002947964452679057476) (lf 1712265)) (node (lf 35737953542169) (lf 9298077834343338311710) (lf 35737953542169) (lf 35737953542169)) (node (lf 103366625961301253300994070) (lf 9298122900026426048596) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805995245751) (lf 1153051256106614792) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 1135023667417153620) (lf 100615985488007) (lf 100615985488007)) (node (lf 175926223028284) (lf 1135030259721961512) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056413) (lf 10403102742) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 9002947934765865107470) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459926) (lf 10201186328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874249) (lf 116553870213166) (lf 57729796874249) (lf 57729796874249)) (node (lf 942147) (lf 1130534360702631992) (lf 942147) (lf 942147)) (node (lf 3342661) (lf 107764488110136) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 130855172161606) (lf 1204357)) (node (lf 1368103) (lf 85766202261532) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1135024762163740718) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 140754334302278) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778629) (lf 918841536568459288) (lf 9002893904764476096550) (lf 10268778629)) (node (lf 134702322458773) (lf 86866653413406) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843409) (lf 123151745400896) (lf 1843409) (lf 1843409)) (node (lf 1958121) (lf 7969732104954111623176) (lf 1958121) (lf 1958121))) (node (node (lf 83418980840614172431630340) (lf 963870381587324982) (lf 1153040265150922822) (lf 83418980840614172431630340)) (node (lf 1007679) (lf 4295344168) (lf 1007679) (lf 1007679)) (node (lf 53332287348809) (lf 1130517864806744072) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693418338862694456) (lf 9076536751577721241612) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028832560988180) (lf 85772107743256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125907840344261) (lf 1008906378532012076) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305045) (lf 13959913552) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 9002839851673342902292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 129757942218856) (lf 2483134469)) (node (lf 57728185999399) (lf 85766202310684) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 900818886755680308) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274535) (lf 1130538760896692312) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270128132100) (lf 963877533110681628) (lf 9076680890955053170744) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 1134993975837835294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 963880277192065096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 8781478916191355863048) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822122132367603810436) (lf 963880277192015939) (lf 1153056758496673872) (lf 7822122132367603810436)) (node (lf 2056347) (lf 12214255656) (lf 2056347) (lf 2056347)) (node (lf 119311441764553) (lf 972862741059141644) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513900345131228) (lf 90169483231246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 972878684850667656) (lf 10200875032) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 127008023060679) (lf 1135019264605519916) (lf 127008023060679) (lf 127008023060679)) (node (lf 6375989279) (lf 16846340214) (lf 6375989279) (lf 6375989279)) (node (lf 3506479) (lf 7231862349700968775702) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3342697) (lf 9002758795676143108132) (lf 1105927)) (node (lf 25841409253391) (lf 900805692213428252) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 1135007169977516086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047274537) (lf 140754334695542) (lf 7047274537) (lf 7047274537))) (node (node (lf 10671480971) (lf 116561319460904) (lf 9076843020541638803512) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 86866653610014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 116561923440716) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664330421) (lf 8560226073697495678984) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301523) (lf 116553870327843) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564735) (lf 954875276826345512) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 140754333843470) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 1153011674090078222) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 8264961083723387158552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535120453641) (lf 12080021550) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709890961617) (lf 1130531060959739942) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375425) (lf 130852890460196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 1153030367264423972) (lf 11208351879)) (node (lf 31339638464533) (lf 963856087936253980) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 9298122883533751631926) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726093) (lf 6124994647185017716744) (lf 15906726093) (lf 15906726093))) (node (node (lf 3422724115) (lf 1597484) (lf 1153040265016705092) (lf 3422724115)) (node (lf 3825639449) (lf 10603839518) (lf 3825639449) (lf 3825639449)) (node (lf 122610110881991) (lf 9298167937122211463254) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928128694) (lf 6051171644292049518604) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 6715326495144419672198) (lf 1135024766928781398) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 565315) (lf 116553870065708) (lf 565315) (lf 565315)) (node (lf 1826971) (lf 1130517865746268182) (lf 1826971) (lf 1826971)) (node (lf 3293463) (lf 8707908115977032499214) (lf 3293463) (lf 3293463))) (node (node (lf 319523) (lf 117657945423896) (lf 319523) (lf 319523)) (node (lf 119310502125765) (lf 524334) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885)) (node (lf 3260743) (lf 127555697705016) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 127557308317776) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1134992876326158364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769480) (lf 16912449582) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 1130534362313244752) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 963853888912908312) (lf 9002947947960004640806) (lf 1138699)) (node (lf 9002839869819446395028) (lf 86865713922078) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 1135023662652096576) (lf 14430150867) (lf 14430150867)) (node (lf 17248919785) (lf 1153011673687425032) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516339626131) (lf 5235015715) (lf 1153052359779008582) (lf 99516339626131)) (node (lf 1564861) (lf 98960341893160) (lf 1564861) (lf 1564861)) (node (lf 5973401625) (lf 1130534357481406472) (lf 5973401625) (lf 5973401625)) (node (lf 1024123) (lf 7674674273965792755724) (lf 1024123) (lf 1024123))) (node (node (lf 119307280507029) (lf 711652308303462424) (lf 119307280507029) (lf 119307280507029)) (node (lf 117111747289221) (lf 5235015724) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 14496522328) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 7674737328758622568468) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 17181769832) (lf 4630814725)) (node (lf 57727112224777) (lf 1008892084880785436) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939107644646129676) (lf 9298077846437966217268) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798631) (lf 1130537662458789992) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537246853) (lf 810734798842003486) (lf 9076689898154307928120) (lf 10537246853)) (node (lf 105015777091751) (lf 810734799580200990) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530437) (lf 9298113886230101524552) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566579) (lf 7674728314962298044424) (lf 8389566579) (lf 8389566579))) (node (node (lf 7822230220957885309060) (lf 112155421147171) (lf 1153056759033544792) (lf 7822230220957885309060)) (node (lf 4362575917) (lf 116553870213160) (lf 4362575917) (lf 4362575917)) (node (lf 119311441666201) (lf 1130537656284774412) (lf 119311441666201) (lf 119311441666201)) (node (lf 17249050849) (lf 127552879132686) (lf 17249050849) (lf 17249050849))) (node (node (lf 221203) (lf 83568118562840) (lf 221203) (lf 221203)) (node (lf 1035945575462789314) (lf 123151745400876) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123160269340830) (lf 828752499644497956) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424565) (lf 8781388851895389683734) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 7305739405685070168100) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 963856087936139292) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535523139655) (lf 109963377180726) (lf 44535523139655) (lf 44535523139655)) (node (lf 128108541542600) (lf 8559919828922833928200) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171597) (lf 10939121708) (lf 7674737355146901635140) (lf 1171597)) (node (lf 3825655861) (lf 1134993975837982750) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834291348) (lf 138552156323916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513849524) (lf 1153035862943596552) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985504407) (lf 138551552344142) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309039) (lf 116553870327848) (lf 4228309039) (lf 4228309039)) (node (lf 778315) (lf 1130494775867523092) (lf 778315) (lf 778315)) (node (lf 3195149) (lf 9002893891570336563214) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 1008889885857677336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852101) (lf 100060793061422) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397716005191888) (lf 1130538757541249062) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506497) (lf 101166210285606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 8781695104366632828964) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 9298113862040845713436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513262256791076940) (lf 109956397858880) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1135037413930598604) (lf 91268592222216) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013707411) (lf 548910) (lf 9003083072441500418116) (lf 12013707411)) (node (lf 3825541145) (lf 9298122870339612098590) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 1130480481410842632) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913385) (lf 90169349013516) (lf 7986913385) (lf 7986913385))) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 98960341893164) (lf 1614019) (lf 1614019)) (node (lf 9224371956932425629850) (lf 16845668388) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375389) (lf 90169885884436) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 711654506118758428) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 954875276826345518) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892547) (lf 1130522266879852612) (lf 1892547) (lf 1892547)) (node (lf 3375437) (lf 108864805060676) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p30188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac26f43a786fe0e9a938c7f9076949be06a87670fe949b62d181d8a4d7197c2fb86f2a4cb1044932477190e61dc2934c37f009a49a2339c6610ce5494607a81548ff349443fc526988a20e92424c875109217c2933c64507f24996311865e8c7f134c14986e0855b0694183409183ee017431f82ac811f023c000809084570b0c115526386ee00cc1c8525b86fe496a900c7810f191f9e90087e68a1300cc284526183fe08a292fc6b70de5496e028925aa4bb07dc320821ea383191c8e0525b881a0e9a92cc7f924a2087292bc013004218b426583a690af1d743ea88570cb549568c687f2a4a70a4c09d5251906e1e92927c57308a549368f28850a497180c36d450986ee186c25583908a0f141c2b88508a49301fc8d35247893e1412922c4ad0721490e31684cb23e1211e1bf8846a48318f427583b48eb720dc3ad523f834648f6037809c85ab193c03983c485a70b4c19482d4a477188432f51df83ea477a3d1c7a30ecf21943b3485f83ee08d410e920701190efe1c083be8eeb217c3ba42a380f20f0a14fc2a306420a7a91cc597246f16e42f0518b80fe462a91ac1610b7a1412919c1290b461362918c4850dc548be9168c33069a2dfa916c343067a0cfc5c5522ba4563e040c78ff4a45706340c98f86a45348a49158fd504763fda915c23f04823f2a914ce8b1d0208f473e522783fa012c106522586ba16c48e8522385fe0bec4e746e38b2e15042f046df8dc617dc36f40bd804602f48ab52218b36124490fc73f0bc9487643f87af90c61eba90dc6c70d92327a262c24b04c108563188214864b13142bf41f1864a0c7c2dd81f0a43303f40bc420983ea00dc12782088df71c843a046f78dee17f437d51ed863a47b443b41038386040c2bf52138242484a2f4c37f0b2e16641d445e78bd215a42f347c990de1f2290bc6eb13b148561bf862d0752168c2698370a427168c1b852118dea1bcc165850283bb07040ee520f8b76178235dc4a10d7547ee02f91fa855b0ab410f520d803e182a89ec64107670de41d950dba1b61c3438590d0a1b7436c388913ca4170de403583b4a19b1c0c38090cca413014409b52078f3e1d5a902c64d00e208a2901c08b0f2f1e5c900c8750eb147fe3cf8850a3fb479440651fb86f20ecc04591f98fe221cc3ab51f787de0f546894d6b9be209dc6b551f5896647ce43e881990de20628f8c37f081e011c1d346b98c161c8c35c857ea3df00443ca88730e8547b644287cea3d70d6c1b551e9907617228f3c34106d921b643e87170e9f1d3c436472d86861cb21c7c377071d479643987f0a3c707d4104472d8e3e1cb2395c71f0e5547861bb861307c20e3a8efc2770c2a00ec10551dd8dae1ce28edc0fd026d47662128585087545461b29150a3a347442e451d78b3e0e5422a5127837a0d8c06781e48da70d6c89346cd8da61b3430551d5869a19bc39851d38b9647461b791cf9082210c3ef41ef838607ba8e6c5830a4217128e5c4f10e7720943c7413f8376172425781d08273169439d400b8272005c09f40038016000c21980b4a39307f4022862f0522084a8e3c05107451d263ac874780221d243a3477b90de1dea8e2c6230741470e30a8208a38307fc8e051af870246ba8e0c2c1045546fe0ff864704511be616586f8a37b167c22c51bb84d20b3a8dcc0510275449e1a1836ea183449c86090c30e0a4322893d12722461c2489751278e221c1c89343c187020f028dbc3f923611db643a876c90bb21cc42e4d519aa635442bf51b58c62014c1d247ed906e1fb28d9c8750f2d1be635b86f8878313ec1fe83c0a36319148d551af89f60ff41e2482989f21be20e3c0290153071c054478b90521e2a8d6c381078146ae1c083c2a34f0e048d351a9804605f28d0d1a10f15469e32983c2a34b1944115422d83fe08b20bbc0fd02ed468e24285e0901316bc2c484710b9620248d0c8851071467e0998121005104b608e812d0051076e2d181daa33b167c26b519b8c9e0f1e1c083c6a3330e0432983c6a32f166424284548ec321943b05195910a20223b7c85f0edd216e432885aa327166c2ce8a708f87166422a47558eaa1f0a8c8c59b06a6463e390873aa31b21d43f3518b8ca608aa8c4c83910432214410480b8f0220ea3a8c7511015461e41d87ad90f61eb28c2c8791075460e4108829910a21da412c74f10491f2e41488430f9545ee0e0917aa3031efc4378782a2ff05840db517b8b5245ea8bec7e710ea214a8bdc35503b945e636383490e5d45de2f986f4a2eb081c7e5517386e622028b8c87922db0d1c8b651558e3e45528b7c7010dfe40aa8b6c71f0b2a1b1c397516b8fb21e0643d8780a2d3456c1b54103820607ba8b3c7d90f7b21ec3de516587060e142bf51638a26126c25b5161820e1af426c515f837616540e8515d8e3e0bc4363836b0e5a456e43c87d8a2b30d440938370a2af07740ec8351027545562ca872ea2a704bc0dc51518386057c0f748478c5a0e9a3cfc8730f3d1f863aa87e08f731d543dc47458e8a211c2f847b3910a1eca8a7c0fd005145360e181f0a297127c26c487990f621e23c8c7d70f0f22143c5475390861e421b9c7530f0d076e0e0812903b50dc60e081da86170dcc1858370a29306ec2c4834103a1451e0de85b106ba078a2e7c42708a517362e785550b99) (ReplayFast.packedGroup 6 0x1d1a6e2cfcf1fa6139c7d14dc389a6211a442c07323591d8e84190650e0a418a3b0c07310e917ae04985ea838f07ac0f68329065615cc08281c68bd711842f581ad248649943218fcb1fb61c0c7ec45eb88c221d4233d2411fa111867e8846100e64962230cfd1235a496212cc5f324c1095e21480a8839b37146e4857e839710cc1c740d1871e17ac1d9400380064b5c0378885002e05ec0bc836501a201040238fd11e6e119496c4003800601bc43a8fce81a301bc0018875110a011c00b8fd122ae068c0bc817b06ca4ab48a64003910a005c0378fd125aa4b5c0bc817b2586000c16582c101a23d2c07cd1791ea50346232907320ea1c1c82f400383c2010c020804700563f4479b846508c2119c8398dc31b8e3c548348f93209e02841bb92c903ee018c3f287e90e861d8c3b080f901ee000c06881cd0396095c12c92aaa5874b5c0378885002e05ec0bc83651fa2011c02092c325b33f448a685690ae611546578fcd08663bfa96bc09711094b0e03792c2a5ab01bc8d652d3a2fa4a5a961d1ad258641cc1f09068a5a30fac1ef906c910b01bc442809d03423f2a967d2970c2600f4429918d07214b3631a83b2a59747f42404885a47e22125a5d13d0ff31fe48e348859fa2221403791ad1fa63cdc9208fcf00ca119465b84e51fb60b2c7e4913d0fea1d9c0748eff0142035412d86971fad221603791ad247e22147e98f371f9e3f542328cb71696139411b8fdb05963f22964c43323c14b0e1ea83cb20d94ae6219838ca4e300d43a350838e12420a92ccfd507aa3f3a920cfd307a63f3a908c6ab0bcd420e3889082a3bb02e401451d986ca47562dd914ca38716741a881dca0e316740ec4f5388ca118c7a947a381aa1e8c10e4885910a41c41ea9078a2f319349305157a2ae41c41e5906aa2af0f7c1e99068a19b1dbc00846878cc21a1a442c3eb07a641ca43dc653078921d632283c4827f162409f48738ca2484242fc05d10bd21be0e0915690cb18e492c486380d649c2427c37f258521361bc9240855701ac155484b8dfe4332421c1f52385210638f91d4906f1c848ee483588ee47620e8c1bb03a107960de81e48e671c7c399420b83ea082a0e9c1bb03a507560dd81d4839f06ec0e7438b86ee0e2a1c6c37707190e4e1bb839283cf06f40f341e3837a078a110c1f704410ed61bc83b4843b07dc10e48338e3e45e2397c71f0e5d0ec61bc83b08e631c7c39847e387ca4ae23e6c7e30f991e4e3f187928f131f8c3c447d190861f4207dc84301f520764218840900f210c40e47d59086201a3bec8430ef91d363ea874c8ebb1f543ae4777906e1dda402c86310091ff643187fc8f57218c3d547bf90de1efa3b4c87b0ed11d2e43d874a900321ec40047d3910a1f4a3e2c8850f89204643288108ebf21d43af474390e61d0a2f8c84f0be120c642685f0905f212c2f84567906a159a416c8310acd1f4e41685668fa320cc2b34769905e159a18ec7d306391d2e3e8831c81f71da407d40118e9600423a1c74300211d363a68010a58f19040358465076549b60e0926ca4fb192c1df525d80ca49f291cc59d241d477e29a9238a38f01ac92e42d587020b52151c381054508560fe82148d771c8c35d42098c32082289ec06b227904e63908138a24f16dc89351c5847a477a8d7c37f238d0f0603e83c0a3270dfc8e2424d80fa46ba0e2c599232504160e2810484030804126422783fe089a215c3830855075e0e081d683b307040ec41df8382077a109c1fd0425083e0fe820e842307f4108422583fe08921d1c37f07450ea61bf83a88e731c8439c47378e421cda1e2c3810789129e1c284a6841b07f410641ed838607b20f9c1c303e507ae0e181ea8e7b1c8439e5155869e45521d2c37f07490e861bf83a0a38301ec8e052c580ee46fa8dac37f23694b0e22683a4859f0cc419582ce845300a42ff8228a583055c01452bf81ae00a2929c0fd24a54af60389260a5770fec8d552ab8ace0c749558832a48b0f9492252b9807a491295bc073256b192c8d551a7880601cc8d352b388060e0427c82d4858b0b1418352b182fe4a4a957d255076549a63149268a55b16ec2a852ab90861f4a902c1ff24094aa6038822a8f4f1f543d352a78852116215ec2bd067147fe8ff865aa54b011c207923ea54701c494fc1ff253d4a863289260a49b493432d529f8582089205ec5a701791fc63f888730eae0222115c1ff04554a7641d881790f6205a922c3770c26491294dd16b06d14a3e1bc928e89a301fc8cc432589a20c9294cc1f704b6087294bc6130cb50e461bb8390a52b07fc03f86530451087e0fb821ea5270b04183525983ee49f412d9258a34b061c04742cb80f607fc16591a4a31707fc8c55291805e063c046528f89ce0ed28c5c2c123154a36052857ea51701e41e3463f8d6e18b431f422b8ca208aa944c6510de54a1e07a818502a921860d388608987130c2bf52858b3e1362941c64507870e0403983c290b321d442c476390e61d8a940c02301b549fe0d4886180860272343c6870f4e1f54430525b8c46133492d47cf910a1f3c18e526f88da49bc93e527189ce49c293ec63908da0eca938c379046a190493882ab8556497293bc38124ed49ee35b86f4a4f30e043229277880a0f0a93ac1ff231549ce0ce809c89bf133c2a944db89b6)) (q (ReplayFast.packedGroup 6 0x1c72974c42b0afd4b9e43f880508794b963c08778a5c7133c36f4fc1809e0832751c625041d39e62ce81dc9cef01f48d640679f82019c03580691ced019e7e08ea300ce39e27e0c05b00ba017c7e052e180ba0f6c320808d23f20ed290cc19d24314b7e31292dd808a084296dc797011d453e03a914ea5b3190410e528180ea4a040be47638c2a00c43ac875723661e7c421820b0ec60d14125863700ba1d8c10f826506be1d2c3da8260a52301e495a5245805e4a443f392449f2712c47c952d782fe0c2296ac07722f14b4e138820aa5a3012c10852c98c624b0e0298210a4b318c492c52bf8f2e082a8f0c04f23c14ae602683a2a55f18c402983a8a55b18d41ee80310c2a4902954c201067119963328200a51f00cc04646038c0617d43705279805a022a938c02d24d701640454297809e0a5c7ec52658522084a92cc053074d493601686332483215c04544418882112427bc4f709ea15fa3cdc79b0415481e12d8762a3fb13348d7505d8c66118c82e484f8c4610244274dc380a2370a427c04d109d4786312919b851e084a8ccc07f236d455e30f838e8397187c0e5507b8c7200b483d508984d20b423cdc79b022d420e31d805d04b6022c903821ca0ff18e483dc46323f541de03d91bea0df49842f982108fe300b402c87f124b941b6145820ca0bb49341d95059903220b27ecc62f04253f4e2b485049f9f17cc8d54fcd825e452a7dfc15b02093ef603781a101393eee31282109f7315c42f04f7f895a0e427a5c63104213d26022820c9e6b46cc16f820a9e2701cc93c479b8ede1e6a6e3c12706a220362d383708ec718dc11c821c8df31d643ab91b30f3e082c8f1821d043e0d14139824b06be1d2c3e382b688bb017411c929088af115c2b6845c8d7703f495f921889934b4c7da44c38992130a31fc069251d18f632886f88007000c79b40d1807210cc06844058b921da441d40d188fa203c406918d23ca0342137c0fd237103ce1348298808309bc35d40038082000c7e884050ec6371c232806507924aa47ed863d07661fcc8c68fd501e63f4c207863e9b8f1aac7ee476380823714001804100e210143b1840f1fa20f247ea80712542019423280e90c6a0ecc3f9918d1e261c1c8378fb51e2d1d8e3b1906120f21c1c950907a8ec74a843b1448189a60ea2079c0f31fa910160208fcf00e24662079cf490e0a4aa47ed40419e6e3f240018041082a3f4c00183c91fa203cc96387f3231a010420880e9080a148c7e68eff00724ae2202d2c70fea2044232848081e7000c02084050d5641da020c04101e63f247e98fd50006103c1e48fd1258e1fcc8c6863f9f9a3ed40748efe8bd7170424042c588624782079c04100063f4c2018fce808303cc79a8fd51fa2000c2868387082e01cc074804107921c142f5919b1e2d01062348041078e1c14327864b211103ce0798fc9000614341d58417079203a47ea870b0e0a0b147a48fdb0c7e3f62162cfd1258e1fcc1bc8dc681e73d2c07990530e221c1482682c520b103ce7e8806f01d211941bc800307924b1c3f987f50ece03ca7a5c09b00053d267ea87111f953cd628680031e6a105c83680730e0a466c8374f3580060fec7e74ef78b361cda62ec781229103ce03181f71dfe028406981e102f2486407992711efd278e19181dc8bd73ed421987e9102211f2230c7d30efd03e62cb84d681ab1664229404188d20f1c325907e8007278c7e885eb08c2035403880031e6a21ec7a5809d008e3d240208ef701f246fc7a740f980d218d47da87e523ca03e41d949e381aa01c48df80d500e221ec23085eb00063f4462e89e31f9d3ede8fe847c9e27418c7898fbb20b9048e09181049f6b00e49644c5d80e221ec04e804700823eda4f1c46518ba278a7c9c61b0721317665b814b028e31747a68ae29df7052c1da40d59e6e22147e88f931f923f442f58461110a03540748fcf13c6018496387f50ece3bec2308147196d3bee06980a11dfd0356074888508c2000c7e88fb91f6a3bec03292c701421fd43b3881101aa096c7df847d086a1a447de4dc580e246fa233c31f05ad11862f58461110a119c2a8854f0b2e3f4407486ab0d4217942b984591b8a41d60238623074941ce2b985e49f4701c404e4f538c86197a233c88508cd17ae07485ea9e9b0d940f54dc984d604125efc76d0ee524ce321926a926330240a88bde8ec309b408245eb9e6e3bfc7e880030bd61d840d48dc9110a3f347d180a1007210cc7c9837700c232dc4988933126a025c04981c715c6053c7e787430e9a1f943fd80d09b9322146e2cfcf07963f323b0c5eb00063f447a98dc51dee3d2479a8f4d1b923d2c03484e720e63d3c7e88f530ec141ce01c8635259241ae92a83b49b9301cc43a8dc91e9d41a626b905f8af21152827c5730bc13eee01c92c90c6a4aba7dbcefb1f763ee47db863508ca019401c92af259137164428fd10bd63d4c6e24f5590221fa27a9d15700e621d4968906b07c241e22f5c5eb1e6d1d867a680031e6a1d847a584e71fa21a5c7a98cb69b930b543828f548bd717ac7e888851b9206a40d69243053e3f3c2328c37209e3f2a0e3c1ed0ae2071a827cf7f04f63f626e4c8851b913e4e2328fce9e2b16ec0f64dc99fa217ac6e2c0031f9e11946e28cb69b8f018c0fb8f7f1dfe3e8c07a80350142) (ReplayFast.packedGroup 6 0x45761a8915ca86f0544a1ac5b503c550ce3f08d38a86315e4229541985f20c2a361c6c310911ec63ea87b0a8070d441b853ad8b4e4eb2068c3cb01a10aee1e782ba8f47018c3d153f78c6e4fda9e3c1c1278d4f261a193c8a7b701749ed53d987b64f62922c3e5248949be032926ea0bb0f5482e44c987c2132205ec01501794f7630e93dca74f017ca015323893e4e9a36ac4770da94c361a89322a55b0d1c986445d87e21172903c23f25593dfe02e9206839700dc0e541bf807a3dfa07dc1bf01f54f361a59430a73f0d3ca0c5157807e455a96cc06b25b14dae31793cc8a130f9c2844f93807a3e4a90cc06f24314c061a6936aa2bb168c980463d89fa18f2426c0691099436e1a1915ca19f436c37f87070e0a433a240c62d090141d62d4939e8823104483a487b80fe21ea10ac053042950c62c9867aa85f164c1b6916b0cf550b62c483470a62172440593c4a8570dc40ee80a3233d50a62c6810f069e0742a13c45308ae15e405584dd020e073aa12c0c32735508e2d685890b9134e617e830a9a6f34e469b857ea397472c0f1542186a2076a866c0a1006a4332a0fc5b5028e078aa0ec15f06ca0b32a0dc343260d50662ca81d2a82f01441929348a82b169c0ee54138df638aaa08c35904960da418e82a704b9503e022937c889f110c227857e857700cc3098635057602343ac8757231a47941c8851327c10aee31a80330c2614ac28f906b07210ae615d831305711d462d9849b0ea213ba240c05109014a0e2089282a7cb01bc07e819d02f54f7613e820aa41b18a49f251ffa3fe08726cecd891b3a0f346c8486580d621928f1c03f0c3e478a706c021241937ee20493dc9bef37dc1e883e31c1937de6fb83d71bf547ee23291faa81b184c1c7540b87ea4f72a04c04b26f9501e027937ca80b036c078526582ce06ca498c25b08da24c455751c58c5e49923cdc61d04fa1e6a3cbc79723894f8e31693e2a8070f441d9540189961b82901d20323c5469612091a4a7ff08c404553fd8c760f8411984c88f47096c31d84690f454fee00980daa7f33d541c753f78c1e08e432d53f580ee036a9f9c3410b1248929f8c595069e1cc29f7d12727db1e441b6524d87de185411f924ca7d71ebc3ee53e98b2a4d0a83dc3d720f54336866811690c70f6c43153e78312139c9704da39b4636229f1c40727c54f96203844b27c7132c1d052ad80be4ab29f0c05f07694f7631493dca7bf0b0c37a53dd88960e929ecc05f04764f629edc23527b3064c04653d784b62ff29eac5fb0cfd4b6e96d8208a56b0ff495a4d11879634426d1cd91079e368a9e9c5b12755494627082a500b6060492853d189f20b429e7c35d06d920de2d08353106d4f36148820e8cf702cc0e946778cee19ec30553cb870a0e0428153c98b0e4d0a3e4c7c90fb54f1e2d180a7014615fc19381dca78b162498653c3a2f601249c653c182d605c401453bf890e19f42d2849f0a6e0e541db84d50b9e1b329dec5070a16127c2a953bb893e14dc26b536186fe0e0c22946d58b0a4d82367c6cf0daa182a9dcc3650b7a05cc0f753b78b5a329a90ac5fd0be61b8233cd17b0b520d541b880490752485433c873ca76b108420c8645078d4ece1b2815f03d5209e2de816103d91d462388751104d4ec62de816103dd4ebe1b2816f03d54eb60ef8dc308ad0ede32e83b7082d4eae0f293a9a34217229d3c53927294e962d88ae0a74743ac76b83d1220d4e86331842aa73f0d5439c539d8936145425b52e78b224b9c9b553698b524da29c6c5a9271941f619f936c9d373a6c83e823920a94e462d49390a73704a4936537f86a24dfa420c585263221029ccc67d08a54e5e24d87d2a72b04a426b53938b3a45629c8c12727194e3e061917aa71b0d541b8538b818607629c4c5b90a7a178265fc6c70d9232fa9c3c58710654e162528104a70701dc112535ba6b621f29c0c48d0bcd0a161a2820705ea0a129bfc12703ad4df63158210a6f721b48aa537980f608929bbc62b041d4dd610c825ca6e74dac8b981d4887b10f42af85c4a6e3160c29185c4a6df18bc315873c8acb0a043dd87c10f9e201c2b284b6a6db092c12a536b8cde1644399536986aa463a9b3c59110814d961aa81daa6c7041c25a5361884a10f29afc5b90bc94d762ae84b6a6b7206425b535990d21c6a9abc88326094d5607180a8a6a712342cc85e0a6a309a414e534f8ae611629a6c819084612cc1c38454a69711549a4c629074d4d1e3e88880903f45a439747558eaa207a9a2c6cb26494ca63629328a6870dac9a0d15b0e614cfe26c857908b14cf62128438a64b0d24992533b8c5a0e9299cc64d044d4cde8b49316a66b128c0825333903e1d5414253318f12207a997c7e110e14cb639f932b892e179a994c8790e5d4c9e2db80cf03cd4c9614087bf10fa1cba991c12705394c8624f8502a63f086415a531da09e116298dc12f05394c66440881d0b894c5e2c68832a62b16ec8a85313a43a094a988c5190b994c3e32783bea61b04340e8530b90f220ca984c0ab03a94c1e2c686c50e5d4c163629154a6070e1c08384d6a60304d41b852ff903212ca260c4c10afd0ade0a582b6a5fb15c426a52fb84ca1f3a97cc3450b1602cc97bc11503a94bd63238226a5e71d3c43e52f18c9e0f0a977c62f041d4bb643e92eb8e9e))) (q (q (ReplayFast.packedGroup 6 0x320aa34ca9f279a280a135c0c10051048e1358122a8c30d8c58b4fbf84d63efa9eac5f327a95136198832329d1277e2c385890b0a29c2263c9df1f95130626384c0a753205c25950b18b0e16242c18a7ea14742c486250918092518283cc7812799418e882912307ba3b52314c6290741414e314944ca0a30ca418f82a0a09b0b641b64ea786820cfc1a18a3093e314c44f847a3814208cc3d14e998b624ea40f14e9586ba51a24f8c5190a4627c24d7c9af05ca26c2749ce991d4e3a54119823f1d253a9e74c8241046e3a4a74ace950472413274cce991d4e08bc11d8e929d4f42441188eb29d33418c82982351d313a5e83c8e97046608fc7534e979d2e08e48285079a0f23b8411890a2aa9714642918c9caa931a7c20d54878f0e521aaa3c26b02360412aa2c1610a7e140aaa1c5870b0a323aaa0c5b10fa554fe2fe85f30db554f62988523134954ee2918afaa97b0d0ca5e948aaa73196438e5415818650528b4d41b068645a2a9bc5b106ba46862e591a103c9532e29894caaa6b4fb40f2553386b61b4ca6a8aa6990314b42918c80a63f0d7c98f55318b0e16142c18cd4aa5f15ac08254cb8a4627729d5c5b106ba4eaaa3cd4cb28f154b641084ecaa5719bc9e455298b5a13b2a93cb75069a2fd2a25c01b28954b9e337834d25cd079e2da815103cd54969e6916b29a91b8630485f90dc1548e1b1941eaa43489c22b551f8c5e1b72991c5a326454bde1a3858f25ed03162d38125018954768ad91eaaa3708cc76b4281867a0a02062c0c503b1546619e836eaa2f0d0c39846b98c9e1ae2a8ac11127391f2612583450e9509d63d6874b04ea094a15ac26506b253943e482b48e9b0d1c3a655138dd6144c38b5463873e0152222c59f0afe111426e52fb86be4bea618c51f28c53096a898c251861544e17882df18a9544633486bd0e65543ea819173262d54368b59502a55b0bbc94d92aca9fb1654a7e550b8cfa1cda42fc3db0c82217aa84c1150d920a02a68c6450c15507624d84b4984b0b94612427384e609428b8d4d10f051d368b887d902270bc41b6410b8216044c3a64ea9a766057c754941caa0f1e2c419546b890e51aaa82d19d0af2475aa7ed4fd22d9540e1a3858f022a07429a2c595022a4d12a1bc361286d54062f986dca9ff1e040e854fd91020dcc956549f8b2a0d3ca4f939e93bf277c7fb54fb870a0dfc26a54f98096012414c54f798f653d63758cf8a9e748049e654f1867e094aa77d1db29b9437637b90dca9db0d4c36b85a10e7953ae2cf845b0af21372a74d4dd008a0a62757c2371d5d539e23690baa9cb0d641b454e38c4a188414f54e1a592115aa6fc537093e46761ca919ca9bb0a64a658210a9b7127c29b859f072a13520b7c16f02d200a273fce8b1cfe08cc73e54d998f62dc410c8c1ca96352c483a54d78d7e1d1235bc6b722ee1b6a15bc6eb056d535619f836ea9a71e3ca68c77b032d533ea6592d10531533643b9306a9970a64317829ca43b0d3412a921d0e6553260cb94c7820e4e32a62c34d260d3cfe79f8338a9871e1c8938ceaa983169433e873ca8f751ec12a54bf84960942a5ed15b06dd52ee8ad9154a973167c22954b7821e4d5aa5ac64f0de9528e375849b0a26054427847498e920232a4fc78929453aa6a4f82d09d430d8c5814e939d423a4c11e8ea8a94f529c95082d0a96715ec2b784d6a937526c7408fdf04723fdaa58c293271952be375849b239716d48e552e5a5ca066aa55c58f295551d62d4938d05261cf24ebd47513ae2d0aa56c58f068252ae08781d093bf08cc7ef49b5936a2d0c17f89de93af0ba417f89d6a94b52943c7515f869e457aa54c3cf1d91529e13482cca94b1dec0cc5485869e1654a4254938156524aa51c8830e6552860f780752299527e328807724c14d5e1a7915f0f124d5aa4ed49d047608d47e4549d9cfe08bc73e549ba93608dc11a8e8aa9373f941208e7ea9334cc49ce5497a12a3abc11d905aa92b08f47e4549386e64e7a799c07700f63ccaa48c06f02f5098e13182a0a887168ca21548f8b2210d4398417182e207b299fc59f267d523613580fd0531522e1a1872ea9131bec6dd54878fae0c2a932c30124c921763348254827319f409c468590ba1a12a2dc1a503dd080e101945aa16310dc85854858e6245cc9cf534f8ad24d3aa41c58122b14b060ae92c0a8a70d0ca29836e82af055c99a43198f8a1ecc10c82e1063148ce29c849f2465520643c8730a8ff16541a781d122e64552a3ed07d28f71ebc3c24319a63e0c6412e53bb872a4eeaa3cc6db053951de08f8131005151d617e82e513ad51ce17d82e5166551c68b5836ea8df0d7417e93ed283d51b6a34836ea8d70e5422b54698f2207924dac2fb05fa26d2a33c4b1259d51961ad835d1569518e0a58196a8c3046c014545f85360a74a2ec04f04211df63be87de94df16442ca8a6ea8b709ac01454598b3e0e54a1884d4a8af21e43995455a8120a8279fc4270852080279cd01f1fa208cc7f04f379e723cdc1198f3e9f77012c7dd544f86b6513aa29c7d910f2506aa28d16b0615513e1ac8be4a89b01341d4544b804605eaa24c6db2091511e0388224a88b0e542295443826a077aa15c5a3285551061ac9168a87f1f841b6543da2aa041c35e84daa72b15149ca543b8f5e41f2a1cc1410365) (ReplayFast.packedGroup 6 0x4d5470855f181d603940544e11808a0f24199857b03fa00a4b0f8e10abbf0f049648dfe9c230f041e4857d0ade503c07780e908b246d46ffcdff2bbe38441e58e18abbf0f7c1e68e0e9bff37e46fe83d31bfd0f061e483350afa15bc199857b03fa0e041e095df2c2e0114039961b281e03bc07480e308b202a48da80292be2587e91f927f020958769219614ac3735e4b0d55df878235e4aef961ba5923802aefc3c107de0fc4aedd6032bb6586c38386ff2bbe0a4471286af1ca5586e2ba838103fa15bc392857d066e18c435c8e291caf1abc72b56038e4637fcb0c96031c11586638386ff1bc60a4470356178782584e9648d0e87830f041f4961307c24b7468b86af1a49585693f81ad0539584e1e083e107ca0fa41c383c90c5e17c468b95f11c4a0114039809d035a53463868de68be318bc31585f30c260ddc1518fcf00ae01f403f80731a0a342468c8d1d1a42340431b869d1a3e198412d85f12c16348a2f8c1f70d6a0acc2f887a704410f066bc83c90782346c0398fcf1af20f0496e8d1a9af307f431294d087830f9c1f183c91c3638b4b058e41078235e4b0992751bae0acc34e80e71a9a375c71e825b17cd584eb05832f0666492416b48298e46193c41453d1a4ea4f4443d56118d32385ab07cdaf0e1a3612b06c4212355561e01982c490b31c9439183812b0d1b0e42c86c30ce158268fc83b089fb13f4944c7232511377eb048dd505223774b0586ff1bbd582e3919602ac130e04392857d066e15d42b781fd0e0a377c35c862f0e163772a5ac7232969581e1e78f92ac0b0a4469056038c9e13e437956019c0e1c2c6ff52638c260fa493155ff8dfe4102af0c3e91bf9393637f8e4caa3f1c94af0414382861d1a148c7230e420a44a8f47f98ff2482aa68c7250e460e04a6855fd81fa067c0bd55fb8e4a15f419b85750ade38246fc83810d7157e639187210db5577e39086ff2bbe37c4265953eabef10dc1c755f38d5e390a947c4cb0db51bf61f4928e8a1301741c087250e4607f4aed860b0c5e1424af986fd09f21c8c2ba857b0dea1412284d5f70e4635e47208e011c7e061c37e8033011a13e43ac8e2d231a1422afbc7232bee390470086fd07ce13e471655f78e460fc41f48e09105237faaface0b07a23492af8d5f11bfe0f8470c55d3aba637ccaf9c70d1ca1574e38395d2abe30f941f58dfc9b4336841f58d98abdf38a4af6c7071bcd57ae3838de2abd337d43838e56abab13ec73b55d1abaa5742af3d5e707aa0f846fc55e79c1e0f3c6fe55d1aba237a2af2c62f0db537966f2806b1b9d578e2f086faabc3192c34455df8e0e1c146f455dd8be61bcaaedc7250e4607f41bf86310c1557663838e4cabaf1c3472355d58e221c146f955d38dfe37c2ae8c7071c6d573e7098e0107a2346a9fcc6130c22381a1d9c4310c2e4fe42414001879610c430b83b300020e3a82fc59f20be1372ae6c28f244d47fe31b91feab9739fc11f82391f9145c60879171295557261ae85b123a553963ec87df0f0221e440e813f22a9525e17294e4a4e700cc30b8390a25301bc02192729dc73b8c8948ed291bf093c12d88de9d3f525c11a822f1d3d43ce879910f21ce0f7c88b5129a1ce0f9c88b4ee3a2523b8c1e890f6a2530f341ed8ec6a1e743cc87b83cb225143ce1d583d321e5571e0618456a7ff00c49ff520b8c82482a879d0f3079a443aae2cfcb1fbe08c474055c3a8e24522ae0c073013956fe43d82ccaa1b54341b455bd8b2e1352addc5790ada1352adcc59f09a956de0a283611d3156d62ce81dea297165c29a914aab6716542e2918522a94c6e1348301263556c6436948a885f148c36285910e3e126c2d69371107220ec40b887909661cbc395830f085e1f4aad7c36d239e1732ad6c2db06d556ae32283beab5316b428c85c8a6b74c5c365935aab4f0d1c0e854a38b6a528a9cac5a327290aee02f82baa7b300c49ec40bd838202f2abbc3412aed079e1b081e682af04740ab4a6f8b0e29ba9eec03b27b94f161a393c4ab4b00c47e846f980761be2a08c7b728211d8e11c87628d7701d435d559586825652ad1c4fb2b1156861ad835917cd567e76083e11dc156761a6872eab370d2c0e955998b622a6aabbc34b2aed52061a19480ab2f006c00980c6845307fc1145595a536074a7dfc11b1f7d22e645986c51171564e2d885ad1601564631683a8a2e745cc9b3558f86ba507a8f3c35d23cd56361fb8550ab1720ec2e5558980fa0f12ac3c6530c15414e298852d13c911462289052a13708fc118909aab0b0d048e9556b9d8255ac77055838af215b426c558186524532abfc329063e0a6aabec5cd239e0c2aabdc4371e0d55e62d4873caaef0d3c5d3544386a2510a091c4a3024555d61f490e8aae70e1430485ff0dea1402ab8d47706e155be1c286090bfe1bd4285556d8682074aab4d56921ea0f44888556b879e3b2aab4c3dd07d24382ab3c5850b063222ab2c35b16f519fe315867e9f7f12947df55638a5a22aaab0d1b5074246bc316829ea497189c925867ea8bf517c2fe86da8c431884312829aa8eb0d4ca3a555f8b0e160c64f555d80a20a7aaadc79129a955662c485850b0629aa57cc5190a462be2aabc5850b06251aa17c34b285d555628c852319e1554ea5b8cd6aaa30d4c367873caa9f1694229554d8a5a)) (q (ReplayFast.packedGroup 6 0x214c25484b1231a0b1420e4651876a08846ff83ab03e6386c2188b4925ba106a1dac2bb044207cc3918721076a387431586831c3618d496784a90962107636d8e24876b0ed419a82bb020e0ed4a598221075607cc20e8655082e2d3425684b11c65107615d8107076a52cc1108dff075607cc20e8d0509622d3446b84171a762d521dac2bb044237fc0f983b50ca234a420e8d0509622d3446b8d3b16aa38ea69dc7250e4607f4a04862b112634ea20ec43316ae12c4723841d0d1638fa694c63509920aec1da86510c6a07cca338d048ca31c8c39095e4876b08846ff81f316ba2d4c2a08b7108ee2d9a15dc2211bfe0ed415d843316b90aee1da82bb044237fc65f86508e2718d494b4651ac260a5c68287131a5250243284d299bda1c3471d4d059c8e502469f4713809e1c4c65fc43116b9224e32e860a876b0aec14b82210af615bc1da84d51bfe07cc4498e1d197e34d40748d28997f10dc5a4854128250ed615d8297044237fc1d581f30e420ed47128d051be634d465f841b1ac532fe14b8e250e421a0c65f8e1c9be70884a048d291c39359e3908d63969a34c63628b509a5308846ff83ab03e61c84968862508362d445a48b0b8cde2c2a682c3b5044234140748d349a0b0ed41108dff0576224c70e82971c4a1c8465fc43716b61b145ab4039807257da449c2971c4a18ac7088de70d061c3470d46838d3e38aa1dac2bb076a10c421988930d052d5631292d11a79224e02787138c4a4b449be8d3c8d0710cc21882972c26194414b94091bda575c71d46519a6234fc3868d3a8c93126c82c939c883b392c2318b54876b08841da42bb8442359415d83b59bfe2d7215dc431086635a4a048d2884430ed428683350c920ed42869601076a14342bd856f09aa192411086ad075607cc15d841d095644f2324c221076a143435683ab03e615bc2bd8e010c92135471f84ab083b2d34077841c8c930ed4286833484431ab43248e01076a14341d580ef083a07cc2b787210af60cd426a8e3f197e1c3c2558701187237ac720828f0442359a324c0ef076a14341d587230aea15ec3858705066a3484728823910e637721dad5e9076a192431ec6af0e1a37d21dac64923361ab40f98723065e1c8419983b51c0238b46f58e3f1c8218bc14b8d670db600f4254863d1c76185c1c887e523ca1a0c3288dd7046a482c68d84e129ad1946390862f0e461b6c0f9872503fa19449448d050c1614e429b818d11251a0e1da86ad1c7e1c84317919b0c7a38ec14b8e010afa0c9c2b792d11a76116c0ef843716b6286438992f322a918f63518e42876b0ed4309860f1c061a8c70543b58c7a214c42a918d0eb657c46d7864903e60a5c1da86831bc6358c5a984131a1e379602f802f1ae706340464683852e18bc0f987230e421b6c254839124c600f401c8d0301d634a21e0c57d0aea15bc2bd86a7078118f6af886350c9207cc341865b076b0a5c31786350c92466c0f987230e424fe46f98de31ac200f436d84a907221f948f28de50c7a4a246b984e100d20ed26f2c635075607cc19783331bca373c1da823909c2342ca6bc6f72bbe0b329fcc241046e360c682c2970c5e07cc39287230e4207f40778d231a0618f432886db2512341430585370a72060c449468383e637c432d8241227919268cd86ad03e60a443418e3f1ca218d49fc93df1bba1924428865b047244f60778d208c934f7c6ee806b0c6a1c8c3cf91e5076a138437986f70c920a9472591c724ba08e46aa80e31a411a0e8cd8e572bea0a4435681f32c2e0884b098d668443380430d93df1bae01ac32081f706f215bc390857b020e12c47c984dd0fca1e7c8f29615241644f432484e11c7a1bdc15282210d06535c67a5617a7be585c3578de0a7bf1c8c32893deac2f1abc10b829127f218d40f9856f0af6584c26e8d6d2416138437b82a52c2e471c11c961b2c3a581c8c688532b9e104c0d6854eac3b03bc687561b81de340a6b6cd6d0fe5585e3d08d6da31a35b2b0ac7230de61bd427082c32416375ab09c28f1f81573eae7865aabeb1abc71c43c19c5e4b441e055f19c660cd63178334a337466caf4c6ad2be5466e35686af2335577e0228413247d573e69282391bc1466e3728d37052257a26b6ce531c16581c6b64e11809e466a69bce430dfe394a048c23501210cd63918721052e0cd21e0c4371a6d0cd6a5986da83e70f240f983351c2246d41e091f70d5257d28fbd1f707ae0f446fe51f79a2e0f2c68743c183e60f2470891b507820cd46898df907c6383c70bc6a91c2d384696483351bfe15f42b786a71f76116a6ffc57d0ade1154a048452866b0cd40f983c12592573a6bac6ff1a4524c68fb8d1707ba383a19ac1f3066a0f741e79612866b0f040f98d1307d24b246fc41f3865e0cd4036857500de07cc03883c107920ccc2bd80ef1bfe4b2470886251ea61a5c16b850b1aea0f2c6a58dd31aee24c470f4d75865e15d40f98dd11a8e35d44988e049c23579c7084dff81de0f0496e86250c62579c7094335808a0f041e4809d066a0dfc2fc85ff042603bc1e48327066637fcaf3961524764d567098e119c020f2c70d43358792011404e83350afa0c9c1998e112be24d54aef961d04294d562be83350792011470895f1013a0f0419383331bfe49fc0d69355299e08329aac57d066a) (ReplayFast.packedGroup 6 0x93415d8da51b1a01cc022832f066607f41e0927510b218bc1e191790586392a1e1c07308064acc04e923f035a0b421e0cdab012210c41e0869b1bc10f060fe87230e4a0e04325860b0c5e02442398dff03e615d42b787210af60f0411b8b4916b6100c34d84d50bbe2d5c5ac86c50a4638ca1e0c1fd0e461c941c0864b0c1618bc03980450782100c04e81ad1b090f061e0869b1c710f06385869b1ca50aee12683810e4a1c8c0fe8d1b1a3e192c305862f055f348437f870b1a46582c68c424d812219841268d1b1a1e183c3198431055e33fc2648fb50fca1fa442d867105764a5468442bb9a1e0ddc0fb82370e8a342c35f9604855f0244687843108e637fc96880df0be618bc6808d2108d21c2c68c82af078e01fc9eb8d08855f13e46ba424da5ba17cc1e1809108e61a0433485750ade1c8420186b10bc21d02048c091057608841268e130442385a126c0911af257cc15d4091857602441268e050d32382a126c0910576093434182af1a3e1a6469242af87fe4adc6d5424d81220aec12682212c223852126c091057618e40f9824d05221a741578e4a85871c2c71842af8e420abc6ed823927ee1c2c4298e31231a0ff46989272855f49d41618e4c849b024415d85050d3a0ff432a81f3065e0ccc6f78241078209349e882cd1af6376c59782af0a11141604882bb0d3a38c43888dee8783193caec40918576141434180ef0c6618e40f987210be21b048c6863d012214341fe8d8504822d44aed803316165032048c6390c1e08840f981fd0dce090432d885110aa1e7c3ad83c11c0e18bc42c95fb012237421e0c60f03e600cc01c940d0cfe38cc31783c08cff07cc019824103261f8c9ed86fd00b219fc69f80df1aa919fe0fe862f052e19fa373cde31bd237c43f182971ac118f615d85050c791b06319860f03e607f4429865b27ee09046e788590c5e37c4385924907fa37a22f8c6390c1e07cc68585f110a6196c38687070e2234849fc8d188be3343c31c860f03e6463401c8cff25a21c442f845058d0603bc31c860f03e6224c4298851231a1e7c14885050d82343c69080391f2633fcae68d028d830a448c686390c1e07cc3608f7f1ba2377401c8f931a5e57346af46c18c72463431986610c1e07cc37381f70472017410f82a50d811b9e6e88d450072037c69746c1a31a18e430781f30dce0a44a5a8e091ca20ddc93986c11091224e14883810c7207cc392857d066e15d42b781fd0dce224c3858e570d72582c9ef8dd527ee17c4b0148939a4239449fb93df1bb91b9e14886550d5e34da341c2211b2914162ba857b0ca649d403f918b058646ac1e383fd0a0917c668c83fd0be119fe42c8d5e8c9b391c37f960b208118e635386af1c910ed6701862b2c3257ea15dc2211c1e35e470d822b0442383c6bc8e1b07021c942be83370aea15bc0fe862f0d720a44af7422b9c4a1bfc3858e292c163862110c221057608ac1da86391c361934712867f1a6a489c341828f1aca581c3f291e503e6037c6a5925d1c3e1a6c71546839bce09040748d168cff08846ff82bb04560ed431c8e1b0c9a38942f58e1d0c6a0de40f9867f1f820a3ca68467f8c2600e43f684371c4a15bc390857b1aca13742588bb31286335433586bf10611936317821126d601146f382411a2d18e611083b50d0618941da822b044207cc392872303fa38743268e1f0c72198433f860b0c86191c7148dd30dce3eec69a46e783ee185c1bc80390fca47943a286e7241519fe1da82211c3a08ac3128dff25a234d421b89548c9b0ed411086931c550ed61da8697076a08ac33f843108660aec1108dff03e61c942f5869b0c9a38ec69e8dd925a2037c11b92270c5e353c6f6828f1ada194233fc3b50d36224c1da82bb03e61c943268e430cfe235c06f8d2f0472038c67f48d79a8a349c11c80e91a01224e1da869b1c861c941da864d045603447da918d10a6224a326c64d0d11224e11586130c6a07cc6ab80e32b9d10766ff85ea81a3019423280d0876b08846ff83b5083a17ac722441d876a08841158dff03e610c420e88930d56393a449c3ab083632ca20ec22b08620ed41108dff03e615f42ba856f0af6107471e80e31aa219fe2328fb70ca110760f987250e4607f4312841d08ca038c6a943b5844237fc2f58463045608846ff8da908623342115c22b1c020ed4701869f1c150ed61108dfd0cfe381423183b48cff08ac34b8e00876b08ac7008625044237f46ff81f30e4a1c8c0fe83b5083b32bc4a08892845708846fe81f316aa08ac6a386510fea204420e45eb8e4a1c8433f441d83e6382c2f586fa84570aec1158de30482235a115c2bb01c6343c11c8dd100ee08ac20e4b55844237f415d846308ca38146a392d51ba208e446bc0e31a1d21363448e048ca3019423292cc85770aec6c6441dac3238221dac43525a234ca15dc2211bfe0ed465f841d0c4a0ed430b82bb007a041c11081f303fa1944afc84a929660e4414887e50fde379c8f2875d11ae345c0228415247e3d4c6bb884d1c51235e02f8d728ca3041c39287230ade15ec26e8e251ace12c446b8892883b0ed415d803d020e08846ff81f30ade15ec20e862f09ba194431a871328ce3892389c2c522fa1c4a328ce1b1c7e10c42588b56883b0ed430b82bb007a08840f987230e42194431a865b259e)))) (q (q (q (ReplayFast.packedGroup 6 0x65449e8493203a01ac1ba81c9004e006449e838106fe124c20c809b026e18bc0ca8021095622742f0920f1f0a16e40c281791f5101ae1ba81c9004e006449e838106fe124c20c809b026e105c317819509b612ac44e85e707023e148088191030a3fcc7d4869f238240847f0861700d6190428f906b037d136e80e85db20690dd649e83750a8218e21bac9810293065449e859506ea136c0a4893d06fe20ec3c08879273e4fc40558669090e115a26dc62f09b620ec3c08879273e10dc9f844db832a24f42ca83758b9a172c2d585b10b5a16bc1c08385118a256c29885dc8293065449e859509b6221c317893d06ea0dfc41c883b10421e0443c864d22be4e7c8aa93f1128e00f401c861b0d061f9428685450a6e1afc44b894b021216b44a0814911c918be0ca837f200217c624a893c8bbb551444c44db8b9616ac1c083850b9a172c98885310b62252c44b95451185135626a85f106fe17542ed8d8d1b12459226ac37f20010ebe87785dd2201065649e83af09aa06541bf84db0c5e25ac6c6900f1b1219fe2ec85d322c918be0ca84d50a82260226dc7270bf2182425486db09b513ce3c188190969136e1bf86c5201513560ca850d0b2a135423b86b51076136c29f853712b252dc44c44d5832a1654279883b09aa1c92279c47306fe1e049cf80ab10f24fc4334845712a90ebe49e81950a1a19fc23986ff0e2a18bc2ca8725107220ec43c93f122aa186c1bf8781273e02ac334845700721fa44a385370dce252c35f915f0a8a225c084888710221f9401e882106ea11f43bc8149815a19ac3a1874502920ebc37484f28ef311cc1bf8781273e02ac43c93f10cd2115c47247258a1a172426d85af0a6e256238ac19508e6150439289468c5f25ac4a7859f0c5d1bfe33f893d0c9a20ec26ac4d5032a14342ca94b70dfe14fc45085c90b5e226237fc1950a1a16544c084db8dce172226ac19508e6151c39294b7112d0656239838106fe10640ca809b0c7225cca5b88a6832b11cc1bf8381082e135437f886b0ef2195420c808111b221344b587e305fe136c083915f032a066c3c481410a3e220c4ba915527961af42b494fa89b70e041bf838509b6135c35e85690e2a1c74372851f0a0225d2426d4b70fc7026c45047258b3218ba383c435200d1bfe239837f0e0d1356239837f0dfe135441d87078f0221e434186b5273e45549f880ab0cd2115c36289468dff16ac2d886e727960e04ab9817311a11b9e2d785ad12b51b0628c896689ab16542e4847306fe0e0420c84d50a4614c404d889c8d73148c4b946b5869e1e0443c948f273d135623984d508e60e041bf869988321a64298809b11311a6623b85310136225a341c78110f250f48af467f886610c4a42464d8f0221e48af84b122a918e61bf83850b2e18e426b863d8d7a041ca3f463986fe0e14ade45d18bba36e42ee85d10bae36ec8b2462f87060dfc9b084550cd212b60559484895712ac256947e8be30dfc80744d587060dfc1c2859f09aa52e422a86bd0cd202aca4f439387020dfc1f683db21bd0afe2588392857b0afc15e45eb8222043450d4509964a284c08789ac8a0b01c443044e980b20fbc04544e58f3e479477d821e895f017c0189202883b185432d43ff814249ba1e1c6d7263500e630b803885870b0c815901d07aa404a1e0c3c11f4e13a480c43c189ce13947d843b5876a3e0c2558f8c876b12bc256900a8723135c99d84d8871f03d48f742c38586407c1ec901085870fac1e990148577165c2f04291903a1722126c03f072108861a793e8841b11942318d5283e715d42b795e281234b243419295041a1a0c6bc8221010202442398dff03e609347008dd70066185c21881f700ba0e3c3f287ef0eba022c11a8deb052238fc1da8e3d058618ec15d43b58d36390a161cd4d1bae38f412d846917f90aee700861706ee11cc03c951f1c7a19843a286b51c82193cb05960c849b0834110809103e61c941268dd104724fdc428879f057610d469992d101be17cc6a38f7f10990aee3418d790442020404884731bfe07cc5a484210a1a580a126c091041a1a0c11081f32b0e463442993f7049a09046ef8dce849b07cc110820d0122561c8c6885327ee4a5c3198de10d36376a106c6831af20e04110809103e61c9439181fd049a0b0c7018e3b006610cc69e804b05763914325860b0c5e391c1da8dd904720174106808b0eb246347c9870d1ad20a3c6f643b585861a0c15d8e45066f01fc8bc42bb85861a0c6bc8e3b03fa0aec6ec88590c5e391c3858e2f00fe194c1e384f92bfd0aee1618091049a380c2198d3d0d0635e471d8221006607cc11c908301be353a126c6831af202442398dff0576088404086831af20244239824d084237fc5ae8683044202442398dff048217ac6f682910c9909363418d79044202442398dff03e62d242f58e3b047249246ec4221849a08846bc92df1a250936110824d1b290cd62348d4885870244239841c849b02442398dff049a0b0c19a85eb1a390cd611081fd076a0f0404884731bfe0cd419b870b0bd6391a19bc3810e4a15f419b85750ade07f47178e330c561bfc35c8e368783011404884731bfe07cc197833308064acc1e183c1247e49d42198d7118b6360c1598db6878336a4a048d2c8587093404884731bfe0aee2f58e3a849b) (ReplayFast.packedGroup 6 0x8a64b9941b130906fe1a19224804b555c01288b2804f172c2e484730d31009624483828033009c49e8019004312ac4284019804e00641c98b4913021d0439285a1125e00841aa938d09be1cf430b86a30ba10086013801913021d04392892f169214cc45786170ba21a8ca7688a68033009c30d849700321cfc01281bf0042340433f402589aa24e2010c38106fe33fa00cc497003216742f285b91131006600c80250042228c39280c6804308a424b8021004a03c406d864d114508a601381bf8042006404e40279a3a17c430d84150a76124c3028027004200641bf802511121ac407480e326fa08a47888003037e40fc822900f27fa3fb2444c61b0a761cfc444867f0c3618141c084d5037e36546d5846312bd228e30d84d5037e34344af45f1918a260468e87410e4a228c2f8850d1152173441d878111ed22a668e849501c622a22f8c4950be1228e4518740915334144b148a381d245ea44cc5bb113122260138021038607040bc888909aa22a44518d6e9a3b0e041bf849508361aac462c495205234344b14899804e00840bc90291f66343444c88c49a333fac821825b1e8534561a594aa8ef31de47ee46c18a461b02688c46d1e7934163028d0508c611947a04d0d8c0a0e0480d8463208925be4b785c89a1714c42e448f7917a25549e688f69a130f541f78ebc9a0b18141c090111e7611a480b4d0388da352a680c38106fe37dc68a8d111a1933fe8fb8e0f1a260f8c6fc49418b7624d61b281ee925f24bc4a0847b126924be23b8479125d1a661c0837f0a1a1a62302c6050bfe1a224b7c5af12c5235e1bf83850252235a453c963117a229c48985af12dd17562ea8972997f19f4aa74943886610c4785438387060dfc4a1484d86ba535231cc84d0c7122ae83a84cf27190526455814912712286800957b2041130e48e86eb12f513061c1837f070a130c26088a0995f261403588bc9287169c4a14c5b868647425fed58f0f224f3a451c14712ed17462e8838106fe400480883cf203d2226451806b11112d6e2c483412b9121461bf8851201d22ce2c4858311652d561ee8ebe92b752ac08792e488df0eb4237489992b6051c44c4b498792154c1c94b2fa39e0db2585d0791075233623b85ca915323344544a1ba61620ea509c67d26d125d62d785b1118925be2e3880b2789233603588cc832f04340cb48af8b121614457496b870216f40b093b92add259e83a86a50e7925662c7894f8d92458a392c48f0b4a1c924a5d503266212da4a3c2f10d8e0d0c419932511060c4ca1f494381861152487c0c32885241e1da8f8691cb456c9e748d986aa1b720efc35503bd235e2d184dc9187169c9c5429d86a60a7245cc37f070a1b5c450c5a109b92276362881e912f0ba410c9092903f0d0c40f489386924cda443c5bd2a8921ae04d81b8909b1b14426485988ee2102428c3812036185c1e7903e909b1b1c48347e382ce140a3bcce9104623fb23a2d49d2b891c961c1837f2731186e30d84910bce1cfc26a89848c9b166c3908383070a070c32646ff84ca4d12374c3c11f5518be2dc85028c370e4c49e45338a5a14cc45043938c5e0e4c37f861b0d561ba21c9c61b07be0f941e686ff07260e0435580ef220d1bfe31786fe8e2b16ec2ce85e28dff0e041bf90f28dd30e041bf86e921c60fac86f46e987b20f4c87546838b3616e42ef464d8b7615fa317c0ef0725186e1c9838106fe186c31790e1222203bc1f091048c5f03bc31790e9079e448a317c3d5079643d230dc3c90bfe17e432f45dda53a12d22eac913117a0454ad3439386fe0e042ea83930bba1aa477145ddaad20f6c1f883e721c517561c985dd0d5218bc1c0837f0c360f341ec8ec287270e4c2ea463992de1b24487462f87020dfcab5461b9d7a0f9476645dd87020dfc77145d587020dfc2ea8ec11d960f2c76a45d587020dfc2ea83d707c643822eac38106fe43a41e8910489ab01ac39385f90c12186c26a85970b3a22e4a2444d58baa186c2f3838120361774393806b058613542ff85f9004e00841c18609070a15fc2dc85bb127a15042a386f30db605e482590491f6613ac36289668c3701ac39382c309aa17542ee867f058624f42f8c38106fe1aac20b45dd8baa0b0c39385f9070218242ba8dbb1b2a366434d8dab08c624d437189590db61b146d745d5892215de161893c89ab07044558493038215dc2fc86090dc622e436d8dac85870e041bf84d50baa0b0c6ce8d91079606fa2eac3811b2a0f3c1e586171b490b0e2ee84d507060e142ea82c30ba617642bf42c3870217c430b82c28bab0e0c1c285d50bb615fa2eec4d50702406c25583cd037e40d226ac4d507020dfc6c6900f1ffe36241e9867f200501ae30d837f07023ffc03585dd0c2e40141ee8e8301de400230dc06b0bba185c30d83cf07a23a2c077901e8c3701ac2ee86170702404480a83e901de3a1230bc6ab0d5a40a22f8c3df0796404a2eec06b0ba21aac25545d187020dfc2e88fff07aa40122e8c3cb07c24052255c38106fe403c1e5901a87270e4c1c0837f0955136e1f494a8895712ac75e83d31d7d12ae1ef83cd1d910e4e1f3839286eb45cc9e6419583f207ec3a5406b86ea0524035896b0c5e065439385f126ae25ac2fc860909621b6c812406b832a01ac0dfc5d11b2e366433f902880d7)) (q (ReplayFast.packedGroup 6 0x1df41b646e78f0e451a370c35d29a6078a36ec78110f2457c8b0872e8db70d0417e86cfa53652aa360c58f0d811b3624985e68d8304544a546bb8146012400c46b9a29a1a6618f81dc8cff4b24a0784568cef0604284424d8c3e14243f3824c8cc701e48d6464d88ae08547e846398b061722313d15f219a4e7a30dc49b0b5a13ba30bc599091a1792305c15902c609aa304c62d0e79181633180a50855006600c914e8bff0064ab845f980325542101c019040517ae00c90908bab0064a3b416f803205ba2e8c0192581173600c942a8b7f00649e0412d803204b22bdc019277d13f600c867689af006436744cf8032467a261c0190d75071e00c81c6866b006436643338032182a014c01900510a8631b805d047600c4150821f06660bac04643338c2a3cd43ac42a180ba185411d80310f421e948d9875b04160bdc046427b80ba1d8c0f9427787aa4b2c328420d841a3dd42329112841b118c2348f62839b01cc95d41038e7e22ac99640919b76073408184d7012209dc357820c84df13340cf826e841b09ecaea827b065e0ccc16688290542083419a8e2907c2382219ac33507c257b219ac20d2bd50a8613d832f06660b3441495d2853713348dc427b866624c432a84c32486011c197923f059a574c39186fb0dea1bdc2f991df23e109de0e68103066a02462bd81cd09ae4924048920501c609da048c1cd053615ec6dd810309ae0a8413d809109fa574a048c09106660c9c14c81af1ae2274468381811ab50a860488333064e0a6492486550e461c8435786dd041a173214dc57b1b76073408184d7249219540488723064e1c8419982a10b7e0a6c6e186af099e1b6c2e6c627245202446ca8d7f1a0e36346cc8da900621c4a2dfc1cd0206135c39092e32c1d15ee6dd81cd0206135c92486550af61abc498457b865e0ccc0388533254a03bc261427781220c9c199807124fe0a642bd8d851afe09dc6ad457b986e36546d5846d1a8515de24d85758b1a4d6a2b7c047074514ce95082d104491426018805b0119135e26b8103039a142439185750af621ccae84509a492135e6dd86af020636840e68103066b2d4c04884d7066a370226bc091047a08dc6de44d5a5e2140a19ac23d0466373a13ec19310bd09ee048827d1b82373413d8d5c84fb35ac13c827d1ac10abea5b8cc0854301c493f42598b5e50b20e6cdbb0d5e07320f9c05d27fd073608181f3039a02446c18d7f04662d4a115c25b00c647fa081c1031b4907ce0818da5039a040c6dd81f304b208ac10682a107de0f8468742a1abc2345a115c931055e0fbc1154259835a02442be83270ade0ccc0748309060e1a9422c82590986011c10683a3099a0a8212cc32f0666582c44284fb05ad083639187210c5a4a3a0e6cdbb0d3636ec08182592492073470d8e3d09aa384a0e6cdbb0206492412c8091039a3f447078e1f16a608fc68b80e31a0632ea0e6cdbb0206492412c820d039a024465d84631b96481c68f41cd812215f42ba856f0af6344c0e6823f16a5083665d80e3041a0cd470a44d588c632ea12cc2592492130eaf3935484b31a9492484c309aa03a4023825889ab24c470d8d1b07ae384a12cc57d0ade116407883a500e20962261c57d0aea0cbc2b780df00ee116493082250be60b041d281ef002a036a260c6350839040e3558dba82030404081831f06e1110ea3881d287270bbc5fe438586aa16a46e184430e790e061a780b326e50dfe1988323053109ae00c80bb04d508a600c80bf23b905267d28e8103023e02035c06b13620bc44d6406b85ee0bf458f40278bd61422012c2ed061500862759012803305244c0892d00320dfc1c28021004a26146578587272a1ae4114918512dd0096010806b11a205244c08975125a00641c0837f070a026c01285a1272a151426b88bd083204bc2c483410912244c1788026804b0e4c49688bd068200840a48981004a01ac468835d12ea1ae48e84393804205244c08025125a01ac468835d00324e44489833d0d7225bc161c2f1165d008649e83930a1a24b403588d106ba05244c0897500320e041bf80210df61d044b184790b9a185c39288391b4625543c381e505860e244b985390b7e1302161c60507020dfc7ff846d201105262e8857680d70064161806b1302150c30d406b898601ac4c282c3125a130c0a4858912de20ec3c09149020e22e41a088450fc2244c178836d06b62402261c4c3117905260a484c300320e041c285192ac6221c45b44c38a660b0a0a4c50d07260b0c0e181c900d614640a487210b4245942de897a829300641c0838512ee221c0a4446b8682525a161c46b05862604459801912d624b42ff86090d821bcc4b7883b108a1e043f088bd0baa0d04a4b891d06ca057c180908888d7130c00c82c3130225ac1c0846b0d82404a235c01912d625ec1618981098625cc00c896b0dce18142c1850f093640bc6cf8d9b080a11ac4b144c3858600644b585490032130c9c681a906aa16a49c8838106fe1b8483a873d0d465522261c019058625ac00c85ff0bf2182437987410db6412c82484c30c7209a4180930c8587174426a864d058624e22e8c5d1003117c640c88028ba3151c30d4533a2ba00642fc860903b6236446b44dfa046344480844ab8b0e316a20acc5d1075009e9e791cf004d0e0e19e82ef06d9) (ReplayFast.packedGroup 6 0xe3c7c742c183ee4b247ed868b207a08cc10e82b51d1e3e3c1609047071f4f743ce875b03e50b06345903d04663e3c01d802f0c5a132c1d483a7089a0fdc813901904f709ec3cd8f42856b3e3c01d802f008e103c92180e3035a4a9404e80e911aa411c7a18fb100ae3c3c9ee80a1071d08769648fdb005e1a2c81e818500a73a3c0238052830b0f24345903d0466085c017805d07ba0fbc80c9027030a004c02692b51e1e08243ca879f043a039c68c4209805e3e3c9ee8209208e48348204185a81641040c2824f043f03b47874185a8164104345903d04663e3c01d821710861e543cc879f10b6087434e90431a3219441fa842d0be60e92029c3c9035a02740778073204e0f5480c402f8d1640f481982c11ff6014c345903d056a40641608ffb066e40cc0c28e8f1f1e00bc6d88db50c2a08fc3258feb00ba117437c87590eae05048d9879f0362082c10f8271054a0c12325c68b207a0614747823f0c2a0ad480c82c11ff60cdc7c7903307e200bc8c58fb100b6490219bc6370c663fac19b904285831a2c690903c856b40cc345903d1a3a1a2c81e8f8f2066061474782b500a73f6c02991c510610ad616c805f0c6a0eac0c783f1005e36c46da8615047e02343ac87572366479410593e10c7e09c41e086f91fd60b041814185a0661a2c81e8f8f1a4e3f6c696864b20321c447fd8d310fee1fec3ba87a7030a0ad47d881a125260c1c7f582a50466471a15ac06909ce4a1c152809b060d06168198d271fb634b432590190d1640f43888ffb1a621fdc3ba87f30eda1c2c823862d1f1e00ec0238fbd074e3ec41e08507095203d40348185250e320c5a7811704660ad2698c68b207a18d4023863f1f623ef42058d2f81c6409c3028f428c97349c3258fda8f4749247f5464b8d1640f41fd80ef204e073407180e92492192c7a18f0f1fd61e8c8214d2d8d1640f41f58d2981de409a693c68b207a40cc68e91c910631c2c82343f587ea0a8a260c3dd09811fc692490188f370f5c8fd43ff81de3d0c94190190d2e410c81383d301d23c3c1ff8dc51a31022602c80890eae479496391bf1fd51a5642786951e1e1fc482146c39e86016403f86ad20320f0481383db08ca582404446bf81023eec35680f08d171aac825468581ce409a206c0e31d1e08c41eb80df03e641fc7878759208646cc345820920810e2e0718e8f046200c4311801300ea01e47d8901927ce40cc206925b24ae0e9c7c790470952060407a879a852b4f74823427b84f6037c787427b819236c46da80e31d1e01741f7924d04f50a1e921800d8e1a411a002c0051f1e0034823936b25de0a541438ffb29d200f61208e8e801b00f4319861306ee1b1435f870b0d8e1c3441890331ff607dc0068feb022e462c7d88181234e3a3a002c2971f82411c147870d1ff5000621886610c660f84309837708c61a1400082c522ae0e2c3f98005007a3f6c3618f8f1a4b0a5c823468588c6198434287e49a473fec11e8fdb008a1c3482382971fb20a5414394e89a431c448194d1f80e201148374417a0661c443858ffb208e47247ed82331fd64a5432a80ef082d34763888ffa9a37163c08a84b69a2f164421285669a27004c8d64d1186aa55e234cc1ed03d615a434c417b802e004c0bd4d0f808a3e8a389d3c510161c4a686c34123a1341e1788b2e99ff0d043eb87d90f0e1e048a3818503a132be6578c5b271e33fa682c67d12b3123cae342b5867a0ad218cc35f063123162cf88c48c37143c30d48a38a72228a44cc36111310e4e19e83928703164c1c04673822a256215fc03d057d1946307867289b70f8426d45df8b2e177a1e1c353078518161ea8650888f111c3024275868a09d2681c7df282134062cf94268ec701743b142b585b60ad22ffc3510bfd0ade17582b698630bac6184cff8b122882657c58516b9317617888a698b7161c5b94b2f965e172261bc35d28c12d26a4087d893a3124c2a3920e85030b6c1328280936316bc8e948d383fe07f477f8f011dea3c24786825b0466234a4d6c3412b85259e1aa85a912cd261635086ab26d1129e25392e8930307fc0fe8fe91fae08cc81c497b8682164c0e8497788ca09da4bac0ef0bcd22e624688b892e716ec0f7496b8b2e150c4b5496f8b1a1b1428995b092d7125c90748e58b0e0d0c17888e51065258e8c295a892bf16bc8e849558a76179a4a5c2bb0b2e4bf249ec587291524e6a5d836c9133054444c46cf86821b3a498c5230c71177e2dc85350bbd24be2d88531125b161c2e446e18a3e1b8248ec52b22e1244e292863892030d44ada48f78b0e52f20efc5a903bd23661b688d7a65e1c6a468c24b23d923162439444917b124c37148b98b324c7245bd5cb1cfe3f941188fd48dc316d40a386e0916722cc45b8f9f07c63e6245bc3d107ae3e6a459ce711cde0f2c73948af868e4ab2455c25b11f522a62d885b719d5229e74a830a91471b5c7e6418d914639ec7e1818d1ef9228e4518e73030e3e52451c18303023ac244cc513295d22269f681e28efb006c009877c90e71c7c2c6876890bf10ec2b084b490a316ec30b482986b65492401c1470a363a623f3c58506ba1e9633786f48f431e44893477d8b76174406c81ec8e4b146c2e447238b5a18e2389c51b28451bd61a1934106dd1bce8a587d9020e1e048af419b8336))) (q (q (ReplayFast.packedGroup 6 0xbc2059027005a406430280e31e8500c60068d25005e0064747840f00d900b600c8e8f25060fec017903c803300dc81e803b1f62006480c807d236d00660068037207a00c47ed91e11ff636cc028803b1f6241dc7f5823500ba07dc07e925b2066064c0fe81071b6236dc6da837907b6014c7a180750d760064787809f014e00b4047874904fa4b843ac875709c2138c3af879f238e0a9415482a702fa03ec0f48325255e10b405a80b70696092c18e405380623f6c01b903d001a00ec7d890771fd619048f08ffb046a3eec3568f0f204e00b43cd403b801a00dc81e925b206600c47ed91e11ff600ec80c88631fd646fc03b86be8077003401b903d24b600c47ed91e120663fec1fc8dc30e1e411a018c037207a00ec80c83f923323fac018838b236100c67a18037207a00c435690268063003401b903d007640648cc8feb046200c492d903307da420c34b9042807700c40068037207a496c81983db007608c411d8feb1ff64b148e08f430d5a3ec481381890d86022201dc00d006e40f492d903307b6017c1d5803100a63fac01d8fb107820624046875723ca0ec49628f4308ca1a54813403b80a63fac0068037207a496c81983db0062470403d8ffb032600ec8238dc30812409c96280891e85014e0068037207a496c81983db00a2014c813884f1bf63c3c8208619049e12ba029c031006e40f4320879b081a3d0a01dc61d00624f6413c823b257d00de006802f006e1204823803b080e01b201dc03700763fac94a802f0caa02040069027083e015c26692af1fb500de01d8feb252a406401783c9001a0e5c029902700ae3f6c01b8e1100ee01ec7fd8f431f6218148fc91a480af00ec7f59295203218d411f80310f363d0c03b803680a700bc1e4800d080e113422590331e1e41040298fdb047e4b6c0bf818900fe3ec2029c449089a00bc2038397072a00ec7f58081001a014401b8e11003a01ec0db886f026d00ee0178053072e015c006803b1c223f6a01dc03b0eb6215411c8637005e0f2420e4053847200bc0068481208e1c2c81984cd07ee101c9579019204e014c7ed403b805e0f2401d81f31fb501fe07e8051072a1134224886f23b500ee02b803b0019015e01783c9001a3fec1508fdb0e1a349201bc00d00a200dc11f906f1fb500de01b9179208500de94a90190c6a00bc1e4800d00a200dc81987111ff641bc7ed929f1f62062431f91f90a1100de02f802f001a1334203902720ba41ec3078f0f08a24102017c00d1b86411c386800d1b86411c0178fdb24b21334036402f9ff600dc74780571fd600bc1ee87f0805f015c7f581ff005e00346e1904700a201fc0a184cd235e0e9c9a48b4d0be617d42a985990d8a1b245a885f91641050e0068dc300da411a02bc00d1b86411c02b807f835601b202bc00d1b86411c02b806d8e1640ca02bc057006e3a3c00680511b6636dc26691af074e17cc03683dd07de40648138441078901b601b8e8f00ba18dc018802f001a370c82386112481015e01b8e8f005e0034028801d00ae406403e8fb100da40cc266829b235e04dc146941480db0fc40c489b280af007402e8637006200bc0068dc3208e18441ee89b300a6409c02b8f4300ea3ec40c484e520661e54969829a80af219482180ed095e3c3c127868f2081014e31b803104f500de0fa802f001a01442828fbd10c2069c7f58fb100ae01b40398f4320320de407780e9204e3c3c1ea860508ca028401b89b30fe6050c5a5402f801a00bc7fd803b1fb608fc1198e8f0a0a3faa01dc6311c2100be0068051048208f411b8e8f1fb63fac687863124b204bc109400d8d1640f401d8ffb001a090411e8e8f1fb6011c7a5400d80763fec345903d001a01fc029901900763fec017868b207a3e3c92184cb1d1e49641ee8de50f2e3f6a03fc053203200ec7fd802f0d1640f47c783c9081e101c74790270482017c6f2875723ca4b34231904b0d36410a029c03b1ff600bc345903d07ee014c7ed925909960032029c02f00763fec345903d00a60a1c747405380a600ec7fd868b207a01fc7f58185054101fe01783f72491014e3458053207900ee345903d0076014e31a8337203100ee01d92c91fb500ee017821d1fd60824747868b207a185411f80531e1e01fc8bc9043052a00ec1fb84072032409c02f905c852b1a2c81e802f04123a3c11f8f8f05820fbc3b99027236611349ee93e3208d00ee10e8feb005e0824747807f22f2410c345903d047e014c78792692082198430a8f8f007607d446a841d10a646cc42493dd04161acc82382710c5a500203fc68b207a08fc7c7803b005e01dc03f807b1e8640647d883dd0f3619dc8138759080e46cc92b82948413011c20781ad1f45014e10e8feb005e3e3c029904724863a3c104838f0cee49c47d88f33253d0826345903d1f1e0b041f78773204e46cc1044053843a3fac017868b207a3e3c9ee87950ee20ad402982c187920f7480c918b24ea21ec9288fb0856b3e3c9ee879d0eb607d410e8feb056a3a3c33b808f25623ec210ec2c1009a3c3c0fb92c91fb61a2c81e8233043a0ad4747805d24f20e3e345903d0c2a215a160c1f725923f6c345903d0466087415a8e8f00ba3e3c01d802f1b6236d41608f0f071e411c31684cb074e0fdc2039019204e41ec3cd876324f10e3e345903d0466) (ReplayFast.packedGroup 6 0x237402b8019011a0064303860103fe007c0fe80650192017c077868900d23f440459131046623ec236912b24ee4422034c01900ca032402f80ef0c0e18043448077011e08cc04f914080cb006405a806500d102d600c86070c0207f407780e31ea208cc3448f77013f1aac04f408d83fe3f9a02fc01900d21a5c356805f00ee08c4735808f1dd901de0ff81fd20aa3d44047908480d307fc0fe805280cb1aac032405f83fe07f484e8fd104623b6202bc6a10d4a01a2029ce9b00a642941188ee480a708fc1198eaa803323cc00c80570d561abc34d81ff03fa014c4698f3913023cdc127808f1f910066074801880af181c30080570d1219a40fe908b00be03bc07180e9226a3dec798824f086a239c471846508ae01dc88f405783fe02d407780e301d202dc02b8f711e5a237c850405781de038c05b80e90cd207f402b8ef9011a10d447388e308c6115c03b8f6680af07fc234808f00ae239a05bc1ff03fa3f4482d808f1ead02d60ff81fd0ef1029e1a89414813f07fc89991451ef242ac047c469115502367bc824f1ead022e898909d04b63db2044c7a10da501fe4a18f0280f702cca3e93cc80ef18040e640759142250c38340719d3e425483382311d7501a60ff81fd1fba40fc1198fec80cb07fc0fe90ab210e08c4777405f83fe07f4856908b04623bc202ec34d26ce19bc9894057849e3c6a029c0e3003307fc0fe8018807b161c98c931680770bec44e40398b3a483c3578714806f16e49c4853d0d5e178a018c2f1103d00b62c386f4803322dc3558778801b14ec91b400585920b1c19c40018d1640f4006900d00020fa474783e11a510006006900d0d1640f40028e8f0062409c0008759231a561c82086a520950006345800d000a00b401884210836409c8068e8f0066000481e84e91e8601e401b805d1fd6194c00c4037801a00148068e8f006600040454031801a40340028e8f00660004018901900be022c345903d0062406431a800d201a000401d40318d1640f419b8037005a0ff4819868b207a0004006900d000a3a3c38590470062498c254803900771d6c0324039800a3a3c000868b207a00348068059248a3e3c93886fd1e1e05fc0c9818900923fec9298fb08063001474780010d1640f4006900d00b249147c7870b208e1fbc3ae92710dfa3c3c0c9818900923fec7d891c523163f6c0f98fea8033016c1e384fb1f610016000800d201a1a2c81e80ef204e0014345903d0c6e18cc00c8fea800b132401d40018002410401880051d1d00c601c8feb0d1640f46d98db7048208fc7fd80311fb50016000904100723fac016800520861a2c81e800d201a00f47ed823d1ff6105c20184132032409c07484631e1e072c3f291e5259a4a8c0348fb0807b000403d40398d1600e481e40058d1640f40028feb007308e41198e8f281e3f6a002c68b207a36cc6db803d006248147ed823f1d1d0006016800d201a1a2c81e861300023fac11c8233046e3a3c7ed8ffb082e4724201841301c6411c80c90271e8610c430280d10fe63c3c8c69227057e0a3c7c74001805a0034806868b207a00147ed823f1d1e105c90284030826410c80c8001204d0016006900d0d1640f4309805322f2410c31986611a3e41bc747804b1e1e00e421b87e50fd21fac3f691e510b61dbc3388005203201d49d3403d8d1640f47fd8d230079014e345903d1b6636dc00d801300e23a3c1208ffb20da08442f985f5044e080415e40318c564df4107801500260a2c93085fb04020af4112402d806200348068057231a00b401886a3209500c682580531d1e0034806868b207a00cc02b918d281a409c2198f0f058a410403b861300fe410c319865b10aa1d6c274803080ef1a2c03b903c80ff003480680531d1e00cc02b918d0d1640f481382c50d1a410203bc23f28123f6a02bc0531d1e1a2c81e800d201a36cc6db87f300ae090411c823f0cae3fec7f58fdb249240649d38075208645e400d8013267241b433282bc80eb497423186851e85015e4298759001a4034345903d0c26196c31a86332032410c006900d00a63a3c019929124d63d0a029c05700a6406202bc0570f4501b6136938480af1a2c81e80751fb6011403b82371ff647248238057203201cc04e81ad00d9015e006900d00ea3f6c345903d281e41040748f0f00721f948f2805680ef01d47ed807700f7503c8204077801a4034345903d0c6e184c32d8853231a00e401d40758d1640f431b800d201a08cc03a8853252d01d6345903d001a403401f918d00ea1a2c81e8233001a403430986910d4e410c81393fd04563c3c06e8f4280eb41041628d2880cb215494b405781de34ba029cd29001a4034345903d01d2038c7878f431f6a4954302403b81d23c3a01bc0e71e8500c606f8f42805f126c2d98425255500b68208039043d00669029042801b0034016903d24b640cc00c8e8f01c60ffa016c02d20320064747800d005e0f24205902700623f6c01b87f50ece00ec7a1806508ca015c037819d01d23c3c05080d303c248640bb84e1054a014c7f582330ff1014e0169019005e00ec7a180191d1e015c205902700623f6c0328615240a4a8c029405780323a3c017840b204e00b480c803b1e86119420790330a0e0f0404d89ed0a6209da029d0431a46417201dc01901c63a3a01bc0191d1e)) (q (ReplayFast.packedGroup 6 0x86415c430d86ee0df42d48355057a16b42c18407102e47a215ec0b712fd0a1e40b8286855310ec2f884b4853b0ddc1be829c851b4564452408f884e023a0c3d15f0b2a118205bc92b061a112c154818706f225e41fe848b0a3a02dc80e9013077e22143228e8907de40aa05bc44b091625e42cc82a9030e02dc2b985bb0ba6233c15e88a50a8625c422489830cfa10749a740b7855225e428e80b7117606ec225848b0b32179439f89830e3e11242ca89710a860a34467836503de05041fc85b312c10fe61be837907f10c362258599016e16e445d848b0bc2477c9c4850d06190ff61fe8978854f4e3c4c140b7816e0aa422684490392102c15340b7914a0aa422684490816254c4b8848b23be25e415e88cf0b765054461831f03e204cc05b81ee889b112c226873f1305113650989828897102c4a944498a4e0ad214dc0d701a2230a146c971114a0a344bc85df0e7e0a6c4c1444182a250dc21bc73b09dd1076aa78737082f0134423430d861a2292206c31f1cf1102e205840d030e24ec24b91df12f2258428e84752039103e281864f0545102e4b8840f082e1cfc207840a882f1034216818706ee0de487b911707460e840098fce88270ddc1be93170d9647d2207c971030e149c49d440d86ee0df41bd850d081a25e420788bb082625c42c58417119e0a34452939312220ad4364898309661cfc9b4917b103619a405583aa882f104c20788bb081a10b42dd897112f214340c38377056a153c4c1939322a24e3433c891112361bdc0d582f10dd642da209c40f1176150c452915d12220bf4081898311fe1644363835b103d103e20689790a1a103c2a188a5051a233c02f898306ea23d2207c1871276125c216837711ea2584059847520024ae4783440d8a6a16e4286897100ae102e15a89828813416425a438b97be0552154c18712750a362da828d0e76563a0c3c18705520e2a203d36306e10aa624985bb0dc624ac1bb837d130625c42c682b528361b1428685130a5621f44bc88a51032026c0b082a90975061e0c3805f119d0ffe36486c0861b25c41bb837d0b1e043c27994ac856f0c3415b43fd92360fee37b8064847b0e5411e86bd28b256ec33484ad23ad0fe6126882309dd0fd68fa873287634d9c337887f0757201421f43978d7a1cc43349458871f1b148fa438b830e233a19bc5bb0b3a179219ac6691a210a862e7809e830f124c0c382a10e7e179a199c5cf011d0c969e688ea857f06f41be837b0ace1e4c0f14187830e260a15ec5b52b1e147c3c788250519061e15f818685370d3c495835d296e0bf44b88939066a1af4379418785360ccc4958187064a16442c688ad057a22c2192c71f037a0df41bd87d30fae0e2a15ec343090a165c006946f1169061e49583430e3e0a840de837d06f616740c38873049a164419b8325028e0e3c15e8948871f0ac41ca85730186465a19bc59d128a124ca0a800d06a225941c98904864b0d7419b418786ba0a843c687d903c60cd40c5818706ee0de4192438b85fa0cd219bc2fd11110c96809832520050cd61a193ce86671c7c0de837d06f616541a787d30ed21dfc3eb88770f1a457ca55872f020e1af4199814703064f3c490914b12490cce0f1835d12550c961fd8e88863b16742f042c985fa45a2163c6c529790a6e49582bf05350b163e994cc856316648d1429b93060a6c24882b08583026c0d842b1854206f445282c112f2144c16285950b220ac2162c3430e3e06f41be837b0fa61f5c43b93cf0e1e522a160c71f06fa0dec8ef938912e216049a3941a8563229445d8953056225c214dc29b130506d604d81b4857b124c006429b85360af424991df12f10af64bc849305790afe2db8960857b25c41bb837d0d8a1634259881910fa4554006859d11750ad61bb837d0d8a16348fa941a856304a4918857123390a6e45285b5037a0df41bc837b0536260c38f8769104613b40de837b06fa1c7c3e888810ed21f64495834306ba522c381836c8553041c0d8429b930606f414d85950b220a9e4b888bb284a254a150c5470542229214dc58d05350a8629d850d12f216d4146882b0f26563c495429d8d8a1634259429b86ee0df41bd871f0d8a0a5697f882c851b0df41bc814709dd0a2e2de9320850f12e42ab84bc84fb14c4abe427ba9da1b5ca2a4279a1b23bac11a90a884ef27a4539955319bd09ae134829c849b0dec1be8768847b167ca3f9155020e2204a4990688477149498b85751102157440e891284570b9417582df139d08a61a19441291501fe0fe89e3015101d603a807e844f04640fe421f8b7608760b781ee805f190430f8033049a14243ac8757231a46cc3cf91e522ae478c10591c725b24f849d3858b068a092c13282b1005d084612782488413057c9d981af01ae03640964101838204042bf420182f63ef200cc0190ef907fe00c860a83fb006411441f3803209aa0f4c0190bfd073600c85f8839700642f541c7803217520b7c01902dd064e00c85d0830b00642e64177803216fa096c0190259050e00c857a826f006427e40fb8032135a068c019099d02de00c84c2816b00640e3409f80320cd2047c019066500a600c8028811b23142bc919c8117075c0ec831f0ad207ba03bc5a52a1501a62ce938880cb1bac000405f8b76015e2cd8497243d007e29891d08033) (q (ReplayFast.packedGroup 6 0xddc1bc84131d32367c6c58d9309f20fdc2a984e11b6a0de46c9800f001205fc2208155056649246c0444186f2364c2f785ed0eee219c37682a5056649d46c043f989220af2192c32507f109ae35e826a87f30af4242892b07f225e2192c133057a16241928441082602dc1bb83791b3e362cac68d9288830af42988519113d0c9615e85b102661624220892506820d7425d836d2b2a0c343ec87df015614342968781103a24dc0e885cb020e11cca82832489770b94178891707862422220c2bd0b62146422081330b12104c18b83112b5221143f084b8836b15140da44b99256246c08983c312210eae09982bd0b120ddc1bd866907550c96099832512910eae47a80b3279a0eac3c24187826606ec1be837b030d12d6099837d07fd12be1a081510b6a2222099c0b7026625fa256cb49070511468b38280883b4b247494133826622ea146c33d292d04ce099849105190afe1ca84892b761152099c133051a0afc9b28982857f14c44524133851a0ddc1bd8587057e11442d1915d0a62223c099852d0a3220cc9368891113e21fc05593bb100a223420e8894826711448ae85870e3e14341be837b111e14b428c88331122227c43b8133111606f4aa044518a62114215fc28d057e12462918970890b146424242bf9256076c19d81290b0e1c7c286837d06f612440de85b106ba0afc3e981410fae41340d9449183b60c7c24893b1119d124628c897882af076c9cd8321063e02fc05c815682bb230c06185a7018a04640ae44858a462592236c1271f7e4dfc0fe8165012606c2045c08b104e049408c8462826716f424f8121026611849e3817700520ee414544618b7a127c2d181c103da453435c8177065e4a32228c5231135022e0b093b1104e022c194831f01b20dc4a9781fc854f16f423181ed08a21ae214eca1b0b910a561bb837d0b06177431c428d816e25fc146858512a622ec14a829d054d0a3614a88bb053a0a344c1441386fa0dec0de85b108090a3649588bb082616a423082fd0519104e209846187620c32228c0b902ed104e1788910853b0a744bc44098b5e216214ec2bd053a233c2c393b9123623fc1af892b056a0b944b8915d12221b1c40f43fdaa3a4d9a1d8c5af12c10c3e252816b023e372214ec5b108a10a5645d83fd053a02dc14a812928424d940ed939b06420c7c05f80b902ae0c3c1d889510b0a25f21d8c0b70b0e16444a6430f815602dc1bb837d06f60c3c4be894d119223b438f81bd0b6a19bc3e987ff087d0c3e2d683b1061e16b42708929088224642048449035e0374209444982b2058c0fe441391e224340758f490006081c46d440985b20c321d8c3b11195055e0ab8463032607aa14ac29d07fa102414a8413057a25c49c6810706ee0df425a881b100a45ec055837712c220d44a94413816e12144b4858b12990a5605b84130b0215542ad953122b20a544be441393061124083837706fa25c425a881510420ec409380b708c2104c4854461824e0464092810706f2186c0a0846108bb118c34c4449816e0df41bc844912d225b446389450b5a0ec4045814111d213bc8c19366889302dc224897d129a11b422e892688db02dc1bb837d26fe242c36588ed096647cc980445d816e0ddc1bd80ab11da19bc47e843f0f6241f2224c9830b5a0df41bc83b126fe112441184ef0282022c20988be88930ddc1be881710f212cc365890326ce23821d8c0ab12a623d41bb837b076110261fe829d08ba121422485b508da06f41bb88f111d24e3433c81071b161022242c5830b0a2512236c29d07fa11742da846d10721722236c5b5037a0df41bd87d308da0ddc1bc8d8b1b26367c69592af07ee35f4314824f1b4d11b61bb8379017e362c6c98d9f07ee0e8a22ec4490b6a06f405b837706fa0dec4be8969129a4e3433c858b020e12d440a8d8b0fa511262da81bd016e0ddc1be837b0e3e11248ac937f0b0202ac3e987ff061e23b420e894c861f1c7c18744498b6a06f42288295816e25a414a890a87fb0a7405b85a7284a030c8ac81dd22f6230c0628321063e04640ae83fd119225f42248969121606f414a43fd820e1174230898282bb077418f846303d61ae40ae83fd0325118e06c80d7005111861be88c70aea22fa22ec5ad020e13841bb8379037a11444b684091b16364c6cf844107ee09bc0d595bf1231114638f8587061d112e3f094d488830df41bc8440882716342094449816e16cc4ae42958e3e0ddc1be837b0b1a1b2c14a440986ee0df41bd858308110fe64b885ad06ee0df42c1893107f20c3441d870327510a7614e88a480ff102c1b285a303d645340b4857303fa01fc203440b81b24eba187c37d06f606f4202429d853a22ea186c37d06f61724225883906220c3c3e9429d8816051c15e85ad053a1384495830d12e2233c0a581411306246c2248f4c861b0ddc1be837b0e3e161c1a1840508960c346c38d9b030613346ac444986aa4e340c28079089111362c389631065112e1be837b165e0c5418b840486630cc4054444986ee0de47ff84cd20251076337843e881724ac15e85ad06f20df427794331055101e068926c87fb15cc03f429b81b20a6a186c0b706ee0de46cd8d8f07fa361a14ec8bb061a260c05b829d12fd0ff61fb854a87f30df41bc952923121c8a14ec5ad0c7220ec40b829c8573) (ReplayFast.packedGroup 6 0x170408085a3992229944f085310b0a326c2d785c710761e04252d3cd175111860878c2e88bb05dc0f74447867e47aa070c5bd093e084c9e380d901c2101a1fec5c102031294080430f86860ff2153d41b230a13ba109c5a30b7a118405f86b883af16f418781d7017e02e4231817703d9075e2de830f026211740bb8463042504c61a8813103ad04062de872126d216a48bd93c3088e040415344a58b7a07043a086fb0b520d548bd938d27860a9c08f92130202129422382f68d5b09344e246a7849a27a22e7c24d13dd084e8a6832b0b9e1ae20e3c1c703bd013e109804f0096077a33bcea70cee48ba34ec537248d1a6686791388d2b16bc5b3468f8ad2493a346c5f722ed1a2e327927a85970b2c2814689a4924bc4169406d82da01b2263c589046f160c540422f898e08bc11b9494845f3f541178fe484f3011cac8424184f2090475d823921291a169158e6d1d02064474444b1920e40c425890028cef0d241a38a628ce30fc41f28ebe8ccb14c44f04661819e175232dc5231941195e489880b285119462d088a28c9715aca184641a866211231fc12f29bd18f63278643083d18de03993bc8ba31b642e846358a6227a2318c55d126118ae1ad8c0a8c4f506c54041cd8b4a073230ec52314e911c62d7842508ee11c230dc523165d1856a6d863d29bd184e151850a8c2314b4571460f8b0e1624531460b8b12160c52e440f994230d4a818a64860b05842de840f246908ae9dc830504563ff2303c04700a206c2302c051027908a617282288c0717cc1d445d58b62468217bc6031a2108ae2ea822b05ed18062918bee8bff2f6416f8bd48bf32ac4a0d8ab685ef275417b8c208beb486c61986c5185d17c61758b2c8bdb17b499145ef8ad63f4a2f6d33b246517ae13482d68bbf1bc43778e0c8483090413c445588aa505c22c44b78d8a12da2eed3a309b62d5486f45d58baa276416d89d28bab0b8c1778c268477044411d45d1873a56e22e7c56d0151129601184a525d117362918cd68b7f21143f0951882b705940ad45a78a6227ba2bdc5230a6227d2284c5830a110b0e19e82c30b9515d6298852313d5156e2c3858519bd154e1778525165d152e2918ad88a4f160c2c28ae88a13161466b45078d962ba2282c47b2399056e0ad802889fb0ee420c44ef8b5e11dc9b8403d8b5e11dc01e44ed8a46327a09dc01d002604ea07fc02301fe4aa2274c9f119f1139617e84e3a8a252b226bc5231789110e1a08442899f160c2c28cd284e71eb419e835b049609cc3e444a386820cf4525400f8946003a264c5890b0a29b2261c54705610aee2a182ba897b16342c88cd28977312c3658cf087330e6422b44b98a8a08f2120c2411d5d12d61a6815489230d6463c4485820a00a215ec35d0579001e00386268217001c0854011800e0042227c0070e851106003882e8827001c3a343f98192050478a43b186ba0d6c559407580ea22821d5cbf1224e32520c4c1891f650e5e95c91af20e10e2e1c384b286fb0d4413e427590f21c7ca8b872d0ab609d21bdc35b18310de61ad88ae86ef53d40004325872a1544ac143118b5e33a2186c58915090af61ac8aca856b0e5c39742b3a4024f1214ac52b0d8a4bb498240318d8e00c213ec59d1cf20dc402480a386ca087c05191d484d719bc03d424d85fa09f20c3c2fd165d02de2c380b682ab4c1c8c28930827f449c099c78702271f5c41c887706da24b4387893c816f4d9c8c288cc813f0d74aad9126801f04848ce4007857a0ec400383f9125625c415a8983096a244409982bd0b120ddc1be8931052a0c3441d810705b20b9440b891b04d612ca003c00703860af405b87210b42044c4a9818712f216f424f857f084e003c28685310a5a229449d923529b6221c327809e801f061c4bc849f000e16f409f80b7026624ac1a082bd0b1206ec1be837b080a1724186800f062e05544224187827e02dc099892b06820af42c481bb06fa0dec28c95a9080a0c34422831705fa055617287e109722292089c2bd076202dc495800702660af42c4837906f60eaca768911285a0bc4452830d0a3225e44b084771012032441340b7826624ac1a082bd0b1206ec1be837b13061c7c05b8953022604fe1d882bc816f260c15e83b10e3e04cc15e858903760df41bd84050a1a02da089c7d30efe20e443b939f291e172a05bc133069e1c7c15e858903760df41bd87d3030e1dfc41c8877020e4e7c2e591550e6202ac23986bd0cd24cfa003c007119d003e2d08007119e070c3908133057a16240dd837d06f61724202942d10760c44488878103a253b436b8107075613742278952800f001c15e85b1026616240dd837d06f6260c38f834f030e159c3e8824d0826041c3c48881107614340e991550e62172c055948f0d7a04fc334847312a64cfc4b84007857a16c40998589064a02dc00384130b920c5c188883b1d321e040e8800f0a7222940c1830d1255003e09982bd0b12001c6cf841280130d74a17400792560c9405b8155057a16c409985890a6214b4003893b0286172c4a9847712c1001e1ae80b709520c942708133057a16240078009000e20e441d88450f0e1e043f0914703a2044ca4b838b022d05562d082bd02660d1c29888a51146244205bc0b702660af42c4831707f2104a05bc3f9064a0af40998589016e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4408b41f983f207ec3e747ef820e4c2225bc49b096d0b1624d82c48fdb49a426587368fd70bec1b547e9a87621fa3f2c5b3272d1f5635e92ea8f9b1f84223475385e2111a237c5b3084a11d4237445d8b7a1172386c59709b11b761a786dc8d671e4c38641dd86a2500c08f81fd03b901ee178942e801327a400489cd138a13c44f0400993f2002402f89fa801327e44f4800913f6166c39f87530d661f544e687cd06a6463c334899700f627123eac9cf137626341ae95248ea71cfc2cd849702064da43a98057271a45ec2f386790cea03ec2dc811f0a9e07f432e80950776106a004c9fb04e21d4c00486b3933e26644c388291335002600482f113c1002635989c7137200244c546b38d661f364de898f279a1dfc3c3912713b51d4e39f849702060d5483a80571cf24e342f38679242a16e409d854f078e03a44c2841a89e3164427846fda24e033c3a986fc8f63164cab64705800245bc818870520751e96875912307ce3b5a3c8c98f13ba04544e746458842191420c4759a1723c9421990ca8c8327141ba89968aab03d400344f186b61e92203c899191104c609884628727161ca8b42b78a6219020a5d2011a2904d60f484070202336c28d85570aaa324409a8c6902961bac278882b0fc21f3415b41358eb2101c284807f03d21d64203858719be14240808cdb0a36155c578814706c204d4634436186c21bac8e5413599b604d4620839319211d660f48759080f04040f484070f62336a203c1e91921065e3c88446830b0bbc0cb407f881601fc06b8185080e034419080bf03fa05bc99a47d18d965452392c5ad0e491cd606f917a84f71684334873504f64cf215bc359056e525a1c1c35b07050cd635e83350da909ee1c384dc826b09a409a827b28851e9e84782392185198623b8660885f11dc217476f8d92545217bc6ad070507a63b782f70b0a04040f487d10b5a146c2e488450fc256843e982e30f4d1f4e5cd86bb17cd1e9e2d6851b0b9220f43bd8b2f067e0d0c5cd8bd302965322391c33f067a2e320f4c76f05ee04043d385850fa216b428d85c9107220ec422878710f21f84ac787d308161c8c2d4917b017207a2391c7230d761b4c5e947a782020bdc2c287d10b5a146c2e488450fc21f543d38bd68fab0d6c35d838317191f4e55486bb15711f465e68311067e16141bd801e8e0f1c1c674476f82020bdc2c2876f0f6316b428d86418c8217223d3c2ef06151dbe5438bcd06224f343c0883b0edd1a8e35194ec8f471bac59b479b82961bac278476588261d923cbc3fb15a103fe39080fe85ef1e5c2c281010b824edc29885c9107620f443c877b0f3652246538ba926ce32b49c680ff020e30c462c40ffa2f602e49c683550b5207041b2840b03fa03440f480ff0cea0bda3cdc58502021e6a3cbc58502024edc29887970b911e6e653879997ee1e14570479790761e04252478f8b5a0c423c2c36310051df619f833d1705062e1ac835d1591060e1a085890b620d740c585c9165e060c74c4779867e0d045154777945a11ac5c847638b5e326a396c1fd038d1c2e2c287630e591b9e2d78af48323171c553418b8682064438593cf0efe062c3734191a2920d043858191279d1dd619f89fc894b1294532477186123ff403582f324451dbe2c28d0a8edb02cc21284770d8e4b9a21ec585103a1f5421e47678a5a17123b1c47715ed1d7e2d78bc28ebb4f34059947a8eb3162453947578b5e12d23a4c0cf19a11d1e298852313811d0e29889888e7716bc40587068e5b09342e54723983e4d9c5bd45a7a24e169a280c52f17f510ae296853113410ce619c842a85970b2c280466794f6449c50743398cce0ce238ac5af0e0d1c4629189c8882b0cfc1a18bb68307060c20a44af86c212ba15fc59f057d08060d0820084f70d4c13d470d8e3e345a385c58919fd1c1e2c288cc8e07143c391421f86ca087a260c23f09811bf619f8d028df70d7444446ef869e5392013c17f004d1ad61ad835d15591ab61ad835d1571171e2c386b4830f161c2e34101820233442d781010d5a061c3778c070df30bf406788a68de7033c9e946ef820227a20c3c101030e2bc22e3c343165d040637786ad020211dc0c3862b0b0a2bdc5e185b104570cfc00f4187830e171c35685c10e8208ac66886ed13be18d42d7801f13d11bb61a1834114e11ad61a1801e87fb202c48941878b8e33441fe86ad13d2061c31ac35b180d061e53985af0682162431a81868d5f16241a08b2e8b8f1abc2e085c70d5e040423b86ad0dda18ac53d834108ee0bf41b68ced0d6a1f62357c1010d5a0ff423b86af18151bbe08086ed88ee27ba36cc25f08d20972356c6ad192103ee1a980fb0e711ab608084771935040636c81010d591b660808bf6849b16bc57b41018202093436c41018202161464841018dda04049d285cb10721e1c8938c9a8ddb040457046d98db21b8e2c289e88db3278408089a92a6e033c4f746c38b5e2aba016c35b00591b063f086ba8d7f315c9b38b8e80231dbc008466186c61982359c35b132e27a4a1789c4805b19bc01646a790761e0435945cf8a620bf4ad7410182021a9c08085cf0d5b09344e645cf8202173c2c285af119a21143f086ad0d770d6ca6a46b3a79a2dea357ca7b0b4720a45e141018b4604042e085c78e8208ae0eb822a8203) (ReplayFast.packedGroup 6 0x153417286eb0f750c46050938f0cfa53b4188899707260d6c5198a81067e12162c1801e86230284a76835b0b120d04188857b12be27ba188c3410b121b6c00f85af19c9028605081350622265c8ae89e913de27ec15389f486230724433864113d102860538ea7014212142c4835b06de1f7c40e95a9062216241ad801f13ed0286050848587260d6c24243938b5e29ea050cea70b1216f424785c10e820d6c0f0836f0fb21e0443c81d3015621cc2d7875f19da02841638393127a1a0467286690d7a1ac430a8d01237a0e741cf84291ea605dc93393bc90e70d6c1b787df103a162400f893108b627d4829861513f5219e4f3882913852196244823c8733122406c846303e60e62431c1690245131619f94be888727a441489c484c30d042c484430dea10d48e9425f84960d6c1708219088e1f5c3ef87b3103a1b642e241cba2b24dfc05f80b90395034e235812b01a503de24794e081a711ac0b08097036102862c4835b04961aec4d687d70fb21ecc07b8781098a55b4050803504be09840fb80d281ef06ec07b81090f9e1c7c4fd482b826a2732412c6eb12dd204619f8a328f930d4c36b94c087171af41c5466d8b5e171a335c5af056d19363a090dc8c67160c15b4485951a171c4cb447f9d4e42c48e8445b8b123432220c363264d09d69cd81291049099e0ff811d03e5094e04b81a7090908e6913845a843708e47a3405d989a32ac5e8804f19fa086c02e8b70848b0a6c109405d809e48b402e848f05da081c41587d70fb21ecc3d68879262e30741ad824b297e094c05586690c9a123c22b934f19e646f41cf8ceb08521b64a6c83650439086e6558b71009e33f45e882ed28ca1c7c027922d10561f743d587d90f5a1f5c3d9805d091e10b41038c1d049652fc13a80ab0cd219ac336864d04362c0c0de81950f920224133847f1022110210dc21b04be18cc12248618b1a0b12047c457237a0e74047485990b23a74840823920ad01765b88bd1189a33741a2804f00ba0bb441587d910f2013c9b38cfc80bb2e941038ba500ba3232427c671109d119e190846690b7005c009817c90b32164119823f1d59216685382311dcd19c642c86710f4921661ef83eb07da3b0a42bc0e301de000a42aced720c60f64764484fab3e3b5202ecbf31952092c02e4843802a4fea04ac099012a00a2417c0fd24111ffe9c1944701e114ce29982cc8f43476c0f7476582fe20ba069c0630eca034a3a5c093092a14fc27e428b8dee49ec29c864f051511ae4138fbf08c5072e0c9856b0ad207bc0f6832901b2118c0e58104809f2f44235804f0f4219f4a768cf319560bf43a5944f0d9e4e3c545474b8f42013c1a9867d29da33cc23594c10d7a1d2c9c793b9151633e468a810f0b1e52623a5ccab08d61d2c60e446b97a2013c1a98cab13f24e4454587ff0f6a513c63d837708d6209c3eb80c9183a1ecc12594d904b91ffe6558b0319d6027c60e47a197a21e8465547bb860e43423dac2692766057c205830101ae046c3f847a18f421ed43ff82fd0f751ffe02780ff03ae0dda3ddc7bb06b630723d0c7a119551fc6a7481ae8e5b05d40b6872c8f43213c3d047bb99ba50bc54547a1983a00243a5c33f16060bf43d0404f97a23134655804f0ffe1fc461287bb26ca213c33e848f0606210ca27874a909314e424f814306091d2e1a28c1d18f62a2c5b8824b04ca06ec1038dbf0e951fc63dd804f02fe1ffc0af840b023a1ed42d087f090870854a9047ff8ffe307208ec26d023a4cd23ffccab16060bc442184468ebb092c1a5875c8f7731346558c1d009e212442a8c25151606ec125944f068a05fc63d8cf30f6a09943ff87f90cfa123c05587bb08ae1f3c1818b71042a081c6df4855989a3074027817f10aa4ecc8a887b50cfa123c06f934e90ab2124750834519562a2c67982f12a19213e0bf87b49093013c0bf938f0f6b32ac3da8cdc8fe319f42478846809f013c18489b517a22dc44fc8c4d0fe22a2a027c04f061226d45b88bd122ea3132423c1f30fe9210ea6187d6907b026c2a281b8906b045436493330ce520c6244854528b10bae0a282eb123920be28f84e88fe3043410387f11f01116e10a937708b520ae8f58c1c8fef19cc3aa881a86ef1bdc1bb8c7a8feb115c22c839f085200a2139c0c90fe9073e3c0959b039e156413947f5aab607923f8cfc11f951b8617e86e08f8f092c35d93eb29e1145628a9170809f0d542d4936f009d1e863d08cea860b0c1441347a18f421fc23dacc1d00121fdc3fa8c4d17a24e445458c7b06b60b94a17474b84321d2c3da87c704ba4c7c064882729e91fd65e887f700121fd463d82db049602cc19e882a8feb2a2c63d85a926ca0d541b882db19e6041c3fa882d8f7a20c23fbc009105a20bc5e88c4d04d20c043fb8b0306ca3aa23fbc7f719d520be4178bd090631f64223482f86b601ea416c82d00122a2c9c88c4c905b2f44545917b0156092c19e82f11057111c3ec87ad04a2081c5b84197832e449a412c449035d110e2c984428f971bac174815129461f2c15c481b868e5422405c3430b224d0a401c09300511ffe3fc918125ed1fee37594a30a2620849ac47f9822a1fd23fbd4f3224d046e08d812b00511fd636482808fe72e940598a60895f0b9425747f1a79e0db41ad8ab483f7126c28983fe8023)) (q (ReplayFast.packedGroup 6 0x2dd2036c05b008200d455c85b10b0e172441d878110f205d451b834f03a607449828bef27e219a408380ab069e161c5ba8375049e2fac247806d17d22fb423c80f71fa105d6a10872708bd0536030855503a1023e0bf814d011e28f44328bf8829b01841a18a3917ba23e4a4b814d0fb21e04003408f893e04bc31f928517b61af41144035808200d460f808f0a323062047c651011d00d602d8ab902ea307a008c035002105d65fb8041272216c41ae8a4302ea2c72111c51917e105d617d86ae811f148c609404180822f5a036c39528d6544482f404180b620ac020806d139a0adc1a8880d121e041c22e808f06ba16c42e386331821023e55b8ab10bf2161c1a186c510fa055440c935c80db01044e686ad0cfa53b4036808f0306290a047cab10db627fa036c3530d5a530433e85a5091e0704061880d275a116408f828905260a5c21484270afa071c04a81cd06ce19741118e932b322c1c657822a8083170455589c708a6123c298828717ea161c49795b710762f643c0887907fa28dc982939f27e245548af8bef015619a435e81070b3e0b14a3591bd29d64d3c0368427073a1fd42ef817500824ef41de808e87fb243c22f4287955616c422983530cfa5304a7686bd17de0ff431c880d1a0a20ec0838387050d0ade15b85b106ba060c2e38a40856f2adc3618587056d117e55585b108bd0ff655589c717de11bc2d883fc88df271c5ba8bef1a2a28da199c137066506fe2c381be88bf2fbc5fa952702a91176298871088a7271c0f48bea84f71bdc89f405b84f6016c5fb438b8bfa5402090c07f053604840f5949101e10c96028845c84f709ec02d8c34848301c47518240858f0b1c53142c58b3e1e0443c915f273e45549f8810701561af433484590af20b12163ca5b14521d5c52e42c58b3e0c9426e427b80b60b1c1888c590ee6329c37585190dee326c3b181cb14ca16242e0827b08ee11e46488c8717520b1465087c90a8a1d0489f42c58696316437582c506a6530435e8b4704960d7c10c82e92a261b643dc8870858b126c0dd8741195a395498282c510ee117ca96427b98b21bac28c8589037617042e2883910764654400881710f20e2c650812f0ebe324421284531c4e44dc3b48741093209eca76445398b21bac2e08495190e0eb4237847104b6114c351874088a742bc93a91208717208428c85890376126c9829529195a0eb41a98c87092a389c3f28423084a324433e85a529820e2c229477399360d7c0e58a6501a6209c29f80c9190e2d1c10c8ba90b12092c12e87b7103a1a523b3c5192a991d7e3e4848f0e8244da397ca5b08f2295a35fc6bf18a10b1e02d82c713c204d40538a648caf161c2c1915d193d0b1e02d82c70cae278409a85af0b121f24a6585c910761e046508d151751195e163805b0cae2782377c59f118a0e54a3585790fde137234ac5af08f21d9a2bec57d1e7d195e09a85af0b1232b4332834f0cae1724650883b0f0221e49cf915f0e621cbc05581070cd21af4a758395190e11e42478ba9049e4b247e84681847a32da163cc9b00b70b1c02d8bd68cd70b9441245178a5a1aba163c05b0d2a0b1c62185af0cd61a0428b8a4d1882312c07f858508ee14645c68c270b8a0b943e688448cd70b1c0ae8a4c858f0b1c3358c42858f310c16385af06b6116c28c8c4a858f310c1638c4f109216bc1ad845b0a46311a163c2c718851a5602d86950dde310c3af938f14991d7e2d7835b13a6171c62746ef826a274a34ac3410b120d6c02d86950b5e007c4e9469580b6310a28bc6810b5e29346208c4b189e11dc5c68841061e1434287851705b2311c61d812910d51a060458a4c8cd716bc2c4835b2b0a11dc620446b820e038c0d842c78b5e0d042c4835b2b0a116c1b788f708f214343ec86ef0d7a1e040e98c47187602ac15f405b80b611ac16381cb14850b1e163882a88d70b1c235882a858f029c52182c708d70c44ad0864102c2034c235850d012e04ac60581af0b5e0b6435746418dee00045f386eb18310b1e0538a43139a16243358c0a84bf26fc36d8bba82a7277c753835b14e229e423b89b081432ef40168cca80b7028418881cb00b60b1c51980a10622072c02d82c714aa29cc2c28153150e16b412f8a7a82a7072c069839314f614340a98a32882714642918a7c858f0b1c37b8001082620a4221cbcd0dd62e6a209ccdb0dd631a2163c35b08d605840698097025614340d782d90d5e16bc3af882919a1016e05083110396016c16385870b062a343e48a80858f072c53d8a3307260b1c12f431186ca09a41808ea884bf2a1c28c825e858f072c53d8a330726034c9dc850d04bf29540a9c25f1441016e050835b00b60d4c09c867d0f6a53b40a99555062207de1ad8ce90b5e116a0a9c46b104e058406980970256030428681af01ee0b649c186ab0d5e22dc34a405b8142162424781cb06b617043a0805b02a655540fb85ad08fd07de1ad8cfb058e33c20a9c5c10e8240a41ad8153206a15140fb83118b5a116a0fbcce908f2330a0a9c50d0a3214b4188823d1985016e0bf81e109c211ac413816101a64ee40158097025603047d9850d035e3a447c88f1101ea016c16c938302a61abc7f687730ebe07dc05684128623146467d40a1814217041888101026a110c4cb89f701fe457428c86f713b2) (ReplayFast.packedGroup 6 0x47c0a986bb06b616b40c8415382a61e1432b860e82a72b7c2c38725107621e43c0851b026a2a7cace834d0d7a1cc4334815322ba280c377830d15a5054e1a685ad02aa2b6208fc13506a6530436b811f06b6054c3c2941f0b061e1c3eb86bb1791054e09a835329821b5c08f835b051204d41a994c10dae047c27085c10a9a19f428d947505fa3fd208fcae10f0a160c65040f78a5a2eaa050c0cf19d9023e04b8802805b03dc047806d00b6047c0a98165005a161433081750142339a0bad3910b0a198453b8829177900b60ba8aff005a2a8a0bad391141620a455141658b0a07a44d3866113d9054e07b806d023e016c56d85850cc2325208fc0f7011e01b402d8aeb1916047c5da41338a46489208fc09f199503de07b813300da023c0808175023e05942c28661178613c4414815282cb19442c2866108ba065441485231775047e08f85850202049c7df846d26fe14340fe816504bd05d607b813300da023c0ba81cd038d088e93a82ca838f04040e384a913be1bb403683630b6205fc111878703ca451c89386ed199e29a449f8bb1029a45ac35d42238fae1aec0898bb6838f071c03641b58a4606d20e6c1010ca2071eaac85cd06c61d249e941b58a5a32c20bac1012842040409383630b623efc08f84152a6211b49bf850d03fa2cbc0b2c09302ca0b640d74133811e040409986512a8603dc0ba8c9100da06d43308a5b06ea2e7a0dac6610ca232620bad421020104ce047806d026603da09fd127192504ceab3865b08bd03de02d806d011e03dc099813f005a2aa209fc08f00b62bc2099cb050202194408f85270771047e9c88100811f023c0ba806d0666047c0e3813f038e123c1b185b1036a0d0c11181330a1a449c53b852d0d0106d6673809f179504fe11583630b6207341a18223027e06d2111c363044507361b18cef19ce148c37941c786c616c42e0890f1b8e13a40e393d30b92033c41d887919c2506c67341c78b0e160c677411f8b821f2408f84c708ba11bc0da411f86a653042d2867d091e371c40680c30a9a047c22c93ad0852109c04a81c7039a0eec32e841e8667023c653428784964dd212fc5b106c6061c9d58b2f019e0cfc5e0408f866605d4036805b04be023c6e38471050e04bc29c9264850f0a1c23f408f8956023c243849f0b3e117424c85a689574574047447182fe0d8c26e84ab0a1a11c424f859f025e18fc26c86bd0a6252f42968cb88a63033c89395370f1a1e1c23c88790fae522c35d8bac88e3137475383630b6214c40f29127228e187423887d90a461e044ab814d19c514c675383630b621e1c3eb86bb0226142e2918bc689bb06f42ac85870b1229e452986fd146112ae753922488ff0d8c2d8847e893314343c687870fae1aec3a181830dba270a243c5b10b0e16244ca86f914f1023e04784870e8e027c2ba408f8b62161c2c1808f0df227ca243c3630b624eac2e480cf108a1b044df85c71781097e2d287c904be4564263845d050f11bc14344718d761dda237d1270f0e1f5c35d8523179111762d885c9108a1f8435d93ab08a7033c5e142878a46339212fc7c9050e131c2bd83630b624eac2e480cf108a1f8435d825f14590cce0ba806d08a6117424f859f08e214e431f890f0c1e0ccc237447180da4574332846f8c1e117e1b183bc88bb11746e38ca10b620b1cabb815519591176aaf836329960ef2229c3630f920ff665085830a460ef69e983b7819e326a199c333076e14b463f43b786c6033c89385d50f1a1b7439743338a5a3212164c60f06c616c49e985c91d32033c41d8a5b1932247c3c0957702990ade64c8c93096a2e7a0bac06d00b62c04164849f15c20adc0ba812f0a7218fc94286bd28420d9c1ad8ea7066618442d788f723a611e457243678b0e1624506433386b623dc373836682eb167c24f8ae1056e45740ba850d0856174424394db072a1b441db833282eb0d6c0ba858906b609341b342c985920adc570822907730d6c1dc42c99b8e2b8415b953d04520d6c1648afb134a19b457942c986b60ef42e485af13460b2457a43bd9076211443c87e128361aec553430d953e123c1a78587274a2b5c2e48479107656cc3c088790d7a4e7c8af87310156041c127905f1fa20e7496142b795c219f4a76830d27220adc9c8835b0cfa53b41dcc24d141e2bf41a0852323a10d9e8e8845b0ee90c36570835b0cfa53b41438288856f16242c18a088513283c4d486db15f90a1e0e083532982169433e848f1a0a030c4068dc3269e116414485790852109c2be81c7039a0d9c1dc86f10e5a142a130d439228d08ae2c3830c8453161c2c18afa844716c422d81bf150906d62918ce0832b18743288531132105d65038a0d0b5e12aa07bc05b15c1023e2c3858319c501b601a8bd6808309a41a8812726fe11243f8403580b6010401a8ab90b6201b41ae8343022605543c39147028203dc28685190a5a05d4609808f025e0c040da8bfa811f01042c385b1068605541ae81130f0e451c0f28c13011e098451a8a2305ca54aa0bad4210a3214342d8834302aa11b460640f7806a0d0c2d8835d02261e1c8a381e502aa161c0de871f008205fc2e4818710760b64172878110f206540a6893d0d7a290c1a8812726a250845f0406d808200d4036850d0a5a18041118be90c7e2fac2368a3706ea))) (q (q (ReplayFast.packedGroup 6 0x16c0ae806514aa1464136c2f10d5d098e35e86ee81ff00f4424864081eb041ca824041893e0c1201ec03d01ea328201ec0ff01ea0104045955502ba324464d805b007a32b207fc0f50082016c045815d271a041c2c18ca719220b1c64d40f58082022c0ae80f501fe33d45e48ce519ae555420440ff808203d4609805b271a45ec08380ab01fe2f241318c7481eb010402d808b02ba03d4236826d05022f0a136c041011603d4236858300b61e3c0ae938d22f6041c05580ff17362f0c1368bb881eb0a9c020805b01160574164878f2aaa0d6c2c182dd01ea00c467640f58b0603d216ec03119bd0b26153804100b6022c0ae938d22f6041c05580ff04c631e42c18c6f18d20b1e277929d129d0a9e020808b02ba0b1c1648c0918020a9c60b42c99816301c2178c1e858f010402d808b0f1e05749c6917b020e02ac07f8c190b06143c6058c0704da2f9a140cbd3007a2ee2136c4770b8a20ec3de8801066a0a02131c24b067a0b6c416844705021f6435e87ad10ba344211bd5030f0220ec291863107fd032e36480ca83230d6c521414f90523322020c23722a216ac9dc814f0082304c650835b032108de0a78041046e32849d8835702c2209c67285af08b626b4286846a846f3284ad0878f0323555422d414f950201062c1805b0322540c1a387810fb220ec020814f0e06016c2c182c706f608dc1b6915102be0b6417685ab0b921434290826c8083064402d95030f021f64a87858304c60b1c0208cac858f4ee402d828d0fa5098e02d95030f0220ec38187d92a1e0d1c2c1878f0b921434290826306f60db411b82d905da057c136c1b701362d3a131c041194908de1468be30d762e520c8c191150e29949d8835700b60cf41c9858303a70bc430d4191800e1c0c41d88450f021f84519840f0d76290a0a7c00719222ea461a92f90ec6326c3c084771076196c2e2414d8dd62952093ca731466299453d8a4301eb11dc2e288450fc21d4a065c2df2a2502c6287857680c30d7c13288d080b3099416f87f68083016c1a3848f0cfa01048a893b90816057c2b8934f0d1e02ac0f9838704da0414083954b03aa1e0c40c8ca1283a329a020c05b17ee0d1c6508c59175204541af82650496010465393b1063e530435e865b05be206c2b287c10ac6201c68d404184ca2d1c16e87f6806b216cacb91a9018d00b619f87ea802321b4ace400780820184065827100b602c40088367023e010409784a9005a16b401a817f0a3256a441d883f108a1e0443c87fd0fc21aec56f8a03118251a438f834d27e256740dd81d315aa19a435e80ab0dde123ca758ad315ae46f41c383ad08f2108c1f98809080a016424e80068197004422940b184e2016c008811f00820f0c01684e10f2d0046138802d0a320042030d421023d004608f8041284200442c4858700c209c401a860f082a1aec3eb8787224e29e2008c041023e5084138802d0b5a172442287e110761e0401a83631d32053c41c93d3019a032c0678061008212a408f817f01620d8c138811f02fe28b4abb814d03a2074c477801081631aec164406184e200b4058851900c102c6138811f00825084a76866907861b5c1a9803506c606f4097802d09c215642c480f50162092c35d833f0f8e1f5c3e7820504c502c60a98a2680c309c408f804128420f0c01a8363095200b42d684e102fe4f4c2e48e99019620e441d884502a21e1c3c087e1024e1aec52781912b3602c40304127823e0104a1083c3090e289a020c271005a16b4270805b006a08dc0208af90452172442287e12a660ee2020c23704e200b408f84130a3209c401a8363046e0ef401685ad023e172474c883b108a054443c87e1058e049c46180410d7e1aec23842c789321aec1634499946228bca0d8a288827520c8584237877a047c9c8823704e200b401a84e1082616b402d85c910721e1c33343b987722b7a1dec271005a138402d83bd15f2508c42287e1006a114c35d8ae088a709c402d8aa8877b09c4016851904e2114c2c4802d284600d41b188450fc21aec1de445384e200b4270846d006a0d8c2c4845327a5121e138802d006a0d8c2c48e9902a24f4c0678b9083f31e040a64117994a054c62b40f5949e054c52f406183ca078c03080f5022e1dac227891502a2248a0a6c7870e3e06f40f281f90299112e1ae844a88ff0d64567444b88962112101c093040653a207dc5a926d219d407d44719732506c5c9404186020102237c5870b062f1a236c51909ad117e1ae85b10a46116a22cc523067e4892220c523145d10562c38589146103de29180f687771b1452e43b995b212d454f422da4ea08b4323841e86c316c412643338c42197a0e6c4cb03990c3650a82e5142d0b2e2528c90823f09c408f42898f160ad20c8ca4f03222e3a12fc4cb08ad08ae24491d683d3536c14994de826f128409b41cda592133414f41c7a9fe20ea0dfd2af2ab906561eb911083230d2c2c481d082cb1acc2204153a86e05443c38839262256a42ab85c306c1047e036802d023e054c02d89a902ca27ec28c819503221f24371419589c227c40c8858313e906462d685c9108a1f840bac6bb1389059628c81be82a7278408fc02d00da016c08f815306b605943c2941f0f0e1f5ca0c8c5a82cb047c0ba915d06ce05920bac11f0452059639288450fc2) (ReplayFast.packedGroup 6 0xcfc3a58c41036a14240b04229821600f457841e588a20792104c5ad047107de1ad8ab682c30d740b041e586b256b2099c03d2b26042c030813326ca07941048cda83cb00f4085806126ca04a493681f72b26001c2ad835d025208a4126936703ca22042868290849b0d749b2833f189e08e628c8d0684534d9466f88e5188107969b3866f10ee4f243c382d904c104ce030803d067e042c00385c103ca08a426782390e821b7c82484bb026633ba11cc10b099e018433c92250a1a08e4291852d197908e68bd938d044e024c24a8985084108a6003810b0a1200f403081e5067e146491241e5ab26149c57c85c91076079440b938d020e2c04562894f15f9082667d80b719d107de0558b0515e24d9c337887f100a1b5457b41e5907621e45829367127a141c55e411d800e04720e7d5191709042e030803d000e50949c7810b039e2a7c5bf8b9f174e2e8498b88770f0e449c5ba41cf80c24e3ca12810b2abe00f49d2941506460cec4618119020e03140618007091e057c06481cf03ee0ee40f28c9317de541c89341e58d964c5c43b887d0f0e1efc0f28313186e081c14141f7a74a055461741cfaabe2b7c5fa836309da4f4a085c061282a0c8c19d88c3023203149c780c3284a073c2d8835d041211bc08581f684130d742d894150646230c08c80c50186123c139815e83ef057c23991d283a71aa47ea41cf80c2230c083938f284a00f40038229039e2a744a38aa6839f00f40309425271e08a4a0a833b1186041c00381cf128e2b0403686bb26521f620e7c22915ea2adc2d7835b2a7647420afc257100603c20aec36317ed04764988b8682170324a3640ff82b20472032c5b103a5018603280610596324439d8c9a80cb00f4030806515c2042c247815d097203fc656415d8b12055e5fb8c87015a326a093cc8708f2326a085c06114c903fe247809b0a8a0e54322859f0cfa0a8441840cd824e2932030c061007a1ab4066810b01fe055c2df87150b46302a0abc589000e01b43308829170903fe6688c07013e2ee2066c6ad000e03fc5078af1019a16fc0598715154103360668a0f2ada1e043ec883b027e1c2c35a9518827f2af438a8abe826f23945d6412d82821bea030c06500c204b401e86ad091e001c09b809b072a1514210813f02ae053e178814e82af1624aca80ab0d4251aa0a7cc43013e2e3209fc54510ca00f4356814f183e14640a18c18826f162409f845d0a5a04da09fc5b1007a1ab409f414f80da16c4136413f80da2fec1788516826f32ec04f8bae825b042c0304127840e2882085c5b1000e290c5268a7b019e3172046ca4314f6299c546858701590186032803d0d5a04b4030848f01360e542a28645135a041c0468137233901861268ab915ce14b403040cd8b121614502407b807a2aa2032c06500f63282056c363019e11e42ea407b8a46019403d85b10c16172441c8787027e019403d85b10c16172441d878110721e1c0038a652a06055a03dc03d000e05745014065824e057c03d8065046e2f2203dc15f03ee08dc056835d019a01ec5ff40cd813e053a056c42d27e608dc1a0835d0b6206f460986bb013e1f5c3ec8b5b135a1e1c0e781e5015a03344ab810b102614b423e41f782be001c22f8c4682c316c4683415f82be0d742d88a2f0b06058422085c882c3001c2df8a2482bf2a042d8893102be0d742df415f800e29242d8844b1261049e093803d01fd057655d823715b104fe09f8bee82af01b48938c2c825b00f45074127807a283c11b8afc81ff001c5624065800e2e32030c35b08b500f601e8041024e329c093806501fe018401e804102ae05749d9840b02be1e3c06b837b023a04b40148097041206c416c850d030d05766318b9506ea2942093c05b089a03fa032c06501fe018401e804102ae2a1c02d8bcd19b61db467440ff807a01040938ca700c200f40ab8041024e132407f8007094605749d9840b02be1e3c06b837b023a04b40148097041206c416c850d165d05760038c6318462e54528849100f5049e093815d00b60d1c2c485ad00c22ea46488bf70a3202cc1258c9b168e11dc10385c5230e09420aec1270b5a03fc030803d02ba4ecc205815f01ae04740968029012e08240d882d90a1a1abca11835b0d4e18d20aec58918d22e6c58595a8824f16b4030803d02ae001c5398a4d0b0a146409340ff80ca00f402080ff194d010641380d901ae04b402040ff80ca0a94030803d00b603fc14687d90fbe1e0440e9149020e01043c7870719b501060b085390582010207fc15703862a1c54685bd2762058429c849f104e010439085a10d3a0c7c2bf80d705164e8439e4065854a13841fd4061807a001c0ae805b01ea019407f81f718320d2438f8a8718f22f349c381bb00c107de01e800700b603d4226806481eb167c8a893b30816057c2b980d704ce047411c8029025a025ca314065807a03d40328cfb01ff16f40b08539093e140c91a80410d16536a032c0f509c21bdc0328c7c81eb00f402d815d01fe21242478263194e0d6c5438c7905be16240fb95950a1a14b44d680ab01ea330a131c03d10921bdc247867d00b605741408a6519362ea462c81bb068e092c132835f0a321bac16f82630f9e389c71a84790a8a321a131c5890efe20e443486950e2e098c6434281807a212437b878f06b6)) (q (ReplayFast.packedGroup 6 0x14949e980cf188501964e989f5067a0192113c36307f9003e0618489001d08761b185b1067a0bdc17787df2a6a2074067891319c908260368a430e262732068c33d0909003e1158429001d02561ae847e801f537c29b8395001e025427e80d083ef0d740fb41ed891e056a0b2c1bd02c905360a68a8683b3489c7e081d883d7485491d415f812e03bc071815e83a71e440b08460839f1bac62c4193832607b20b7c11509e64be20b0c10d022229720aecb9d1856081c59d4159945229141038a16823b05643b040b185de0d6c0c3401f8162007c08e8c350162007c0ae811d158a1c8ca37415d80b6007e226801e8243146c2d685c9108a1f8417b87988177505418f88c30186048200fc2710162170400f80bb0e82001c3b840bba71e040200fc0b10e262a340588713003e28cc1a28a6528de283a00fc1010cfa02c424785ad14ca0cf40c89519003e1f5c3ef85570b06208440e8a8102ba29540b0836528d60e5405d80c10d1e0872058c007023e274c00389e1000e273405886ad03a60404003867d138a1aec3ef881d0e0605bc1aa8d05101a344426989f482df073c4cb40b18202123c0588007139a265c4f0835b039d02c6080941506460c7c46181070186138400381f90162082412b81eb01e24f94021816e84130a6c4fa41f9a71e27ea0e9c44d13f50406003811713c2001c08b81d3020227dc08f89d3067a27a42c2835d0411074e003811713c2001c08b89e9000e045c08089f70b0a001c08b81f9067a001c08b81d3139907e608f805b1339076e5fb835f18b1074e1ad8208839f0d1c2c48208838f0edc5fb41b583f21f620d9c35b2a32456c9c3416194f64c4423c8a6682bb147c3cd415b8b3e211a0aac3471069054e2c684b6827f16843f6413786be0a1a09ac50d0ce104ce2c687d0825b0d740ae411d82fe047a08bc17f026900be1e8802e8227081c17a906081ef0d1c07b410b85ea54e207bc583022a018205bc20705ea419a03dc85b035d01862d881c70b9100960ff81ae800f00945d4802502160184003807b016e04a493680bf022e04b43b340b780f60184012810b007a552c640854b0226089c2d884ed016e0ada03dc061021601ec094926d017e03dc08bc13f0bd903de003803d02160094030807b26ca0474aa1812924da03dc2e4883b10f24d9c56f8c33022e03fc22481fd012606c42a28c85168a489c23d8659040e3f740e98fd0823b550c56a8c2b191e16c414e407b80c20094085803d000e1704ab3811300f61b7c2fa9031023a14fc09b85b10b9220ec400881710f24d9c642847b0266327a09bcadf026e2b4a08ec07b0b82009400385f50dbe40c4089810b2ace00f407b85490b920ee441d887926ce327c08e8ca480f7044c012810b2ace018401e8007271a45ec08380ab02a6089c03d85b10b9220ec3de8ca1045230a436482851671054e030810b004a559c01e800701ee172441c883b0f0e205c650938d020e30d44a783ab15b5044e0308025021600f40038ad5185632242d883450d9205544988c8f10764e343de8112826f4d9c43f880511022074337824d08f6210421e85b101564e6c56c412d813604b2089c107022504ce61984a907121b2436f84b30ac210ec21c824f0e82440410a908c825b04a49368545107a06c42248302823b06f4619849509521b2436f8c990b0a11dc21284ef1c461f9441c4113850a2cea07bc5ad0b622b6a03dcad904522b4a012c07b004a042c030800701ee0474089812d036a16141ae85b1026623942854133800e48b4683412d82261614003922d0b6204cc3ef881d0b96172423d850d08da04b409b41338266044e003922d06ba16c45c5815502262e1c3c3812924da451c0a081b31712054c28c8b7d030e03fc16c81fd012609d208ecb8311ca2eda07bc06100f60d742d8802502164d940b08585023a0cf40ad822701ee341a0adc33d06ba16c42368d06823b042c012807b00c24d940b08585271a45ec055810706ba16c4003811d170e056c41d8845044e200440b87e11712458c35e8d110cd21b540e74161800e1df45c18bb300cb160c032412d813604a441e81b105b204b20adc007170e08a45c0407b804a01ea09fc129264606cc936839b0172056a099c35d2a3100960b0813300c2001c11c802503b61f9c2d8833f027e06cc2c2833f2b9211dc0328ce283b716143f38b290b620cfc17d92250df6148c0a081b3188904fe0a081670df60bb416d8b34804b08e40b0810b007a001c09f825126ce2204441881d0fc21c540128a96836704a429c849f03b649b40d981b1064202e4049825284c309fc189802c84a32a6401287df103a1c5457a413f95864d9c440881d027d093623d8585071214142af8438847301840b0858502660cfc085800726ca08e4113824d04a2098423d8477196909861ae85b1058509462c28064849b161419f824d187214b4912424d8b0a116211cc061271a45ec09980ab020e4d940b0810b007a089c57e822915cd089e9c6917b044e4d9433c874a8453161423d83890a4208a441d85c50abe157415442299002205c42f41618266042c03081b5000e00f4085816115e216c419f9531045208e4032c35d00c908e64728cd4845330fc0aa8c3c836b04a429c932324da013405c85ed02b60b020b0c061271a45ec113810b26ca19e411480070266) (q (ReplayFast.packedGroup 6 0x55e0038cdc82534e6c09480ff0a8602e4224808f036101ae184806b004e3e020a7c07d00de106a0a1c41f024e106a09ac18f1f21049e2a092ae82173a440c49034819b14ec2dc82b080ef1674a01406d800e2f946368197172d01762ca80b326ce19bc212887f110220141b9843f2606075202cc007024e016402e804f18922a0c67b82f122da220c3f084471829017602c812700ba2a1c02f9315189625ac17881bb09220cfc0a7824b088e1f5c03692fb0e3e33ea036cc77112631c202ec059189601745438b0105e2479c3ec87812a064cb42a18cf080bb01640c38c4a80b3001c02e807700da4c54ad0896b019a017c3a68058819b055c046c05f151901b603b931512d6017c0368c4e80ef049c0d9808d019a0bc424b810b160a015c39f932d01a2150c03b814282170bc40fd810b265a150c67281970269042e676809f183d0336546873f265a0344286854315021b245338a4305e2111c3ed874f02162882046c12703660bc419f86c7019a45b443e88830f7e1f8404691e71535033609381b3141e0d7452182f1088e0c3c86d88930fb229cc3348a810f5a150c45c80ab019a13120d9cac51886027c5eb418799f60bc4543916d11061f848f38b0080430f04010800082eb001c5454127971a049c0ba8cfb000e33e454382f122da220c3f091e710fa1efc24b8b01262a16ec63c82bb0ff233c20bac175024e2f4a02cc5bb262a125c15d8c7d00b233d20bacb8d02ea060e003805c82eb28cc8b6887d103219cc44187e102ea16ec24b82bb05e20cf48f58c1282eb0bc4519916d11061f848f38aa882af2a043358a5482a70d742ca834123ce1bec0da87d6829f303460b86ff17c5050e0dd8afd15ee2bc4339858f0fee109440a831b0fc904d652181fb1825049e003804f0e7e015c24b932d01a2150c09380778cfa01dc3478417269d049e0938b8117062e1423a9028824f2f345e481fb146504860908699219e4354384914282431af442590cf22761c3c86b411f909e04d408f87a507c643d208fc3ef2ae9045e0038cc4820304045b486c71649040636286c9165103de19e81e481a3151c36640cb81964cbc14640bb800e33f2058c00716e102b60038b028143001c5e8408d85e2081c130406d988e19ac61340658a2647cc0a9402f846200ba030c00729ed016e0038c1c807b1cfc509401f800e32aa007cc97000f007c003803d001e016c52182591815007e00f8007022e00f40078c19271e09140304007800e00f44e64061807a003c02d8c1f0476304a01ec065001e016c030803d0476161c036801f0366161c08b876314ca329c9e286150f02049cac5406d99420de45404065807a045c0bf800f00ca003c02d803d00c208ec2c3811702fe32841ad84ad282a230c05e8669003e0c7c4ac832519e1018601e8117001e016c030806d003e02341ad833d07061f643c093c5150e2a3453d814314ce11e42e7408d801e016c5328763285901b6030803d022e05fc0078065848a123c05d4061807a003c02d806100ca4f143c087d910760e0c650876312250196263803d001e016c5408a6506b60e4c10e4061807a045c007805b271e33b42d78cad19ea0d6c068403d807a040400389970b1201844f0835b138a1aec3ef89ad003e207408389f729be279434a89ee80c300f40038997001e016c11b89f4807b003c01e80070202007c14d821313ed00f6007805b007a001c4fa931711061f840ba89e0807b003c080803d03f1003e0308ab900c2001c08f810113522b141b0806515fa01b45828587001e283c38993c516021e0430a883b08561722007c06100da2c142c3836100ca2bf4003811f158a26a40808ae1024202c4580800f085501b60308361000e047c56289a900da50b4507406d80c20d840328afd03be0402032c061000e047c56289a9122621143f082f715c10186032806d0202001c4e6808d183e161c1a4823b182602845218209021a306403086150a010286032806d000e27340468c1f0476304c2c385b1020204b45fb812105de061c60c852f001e2fea046c00700ca27340468a4303062fda046c065000e273403685b102022fdc17b87df103a244c0ef8c1280cb02842c38007023e0404247801f00ca023405680f71896310c30a822a81ef0d3c2c393c5021a1dfc3c480610f0e220c286852f224e0ad465d40ad81ee089c1599126811b161c080800713a627dca8789f50c2a279405689ee80cb007c080848f0142161c3938007023e053c0328157149a2a1c0468667069214dc1444157803e161c003811f0202030c0ab82291896310c007822b815a30ea114c58706c616c41a480b105de12b429795350cd2033ca358cba82af0404653800f02ad089e1b18229188d053e00389d311ca2782050c0a1000e047c113814f13f6313c9e2877f0f0e449c676414f803e16241b185b1000e047c080822b0286055c829814f0d5d089e00382270306271411cc09f13dd08ae625942d13ed03de6728c430a4a03da050c0a1000e047c4cb8a4d14ca0bbc519819714f5087619e855281430d8c2d88007023e040400f8065047208ac0ef8c4f067a0bbc050953483bf123c061867d1a0a077ca35821c8457123c06189fb045627da11cc48f018632b4653822b8cfa34140ef8143043b0e148de406586c6001c08f822700ca087462385830453) (ReplayFast.packedGroup 6 0x1b412841ed84320dac3ee87ab048e090c32a82051e720fac7f14123809e0a24141803b080a098c16081230cd219bc0f6818e84eb0f2413a438d87920e32086c3e702190fa61f4810c87cb0f94086441f88ea04321f1c3e302190f861f0810c8107020c086441b8a3a0432209c51102190f761ee810c87b30f6408643d787ae04321eac3d502190f4e1e9810c87a30f4408643cf879e04321e6c3cd02190f2e1e5810c87df0fbc08643eb87d604321fec659021905be2c9816e869314f41a441658b6e05920b0c1610f2103d618880f483a70f84209406380c6074a0edd5a103b5015e02b804e8207040c02743dfa65a013a09cc139009d010e2ce9071008621ba101c1a9035a080a19cc3df02190a66007824c837314a408640f3a91a0a64079958102f905e6312945c80430084374416d867215fa08ac16d0245027659f8a17022a2c7a037c06f292247640bc401d83721a140044017802e007404e43c38ca6191c14240db8046007406d411f823e108408643b7821a153c08f43ad886a428a1c4c10d076e21d4459437d875a04320b0c17f02c1009e36f802702023e5a1bbc5bb28b6483a030c0610c990d561aa82ff05f60ba44ea435587fa26ba09cc3530e7e04e2042c0850219065620f819502190abe9648fbb05090aa61cd8f1d08623c7a142c41b06ee04320e8c389021b04346434117897e192a086c11703a2061408641d183a22fec6638cc104fb0d6ca2941d1822e125c08b91df0219038607091de830b16e402b410d990e0a1408b8cc303a2279413e8a67190e1cfc08682a915ce045c0c2897b10a232ca0c2c2af1876043408b82a915ce147c3c1877b030a30c40a0894118bd0abe08681170b360d041a982af106e1ce466086bd0b1e5264a5542af8e7e045a086c117021a043c61d8cc10e7e20da0e8c2af198e321c08b8cc304fa299c215931515ce0164134830106a60f0c660858f06ba0d045d7884d0fae1f643c38781286a07440a081070fe10abe6438727050b0abc5a9427d8856321c5a981170b3a330c157835504fa2b9c1be89e522b204a49c7938d175e30ec6608cb3020e1b242c5894f0eaa0a121bed4c70dc10abe6618cc7022e0bec2198ae708564c54157859d06fa30ec0ec830922ea2eba157c11705f6331c661843315ce10ac98a89e514ce0abc21c835b17f510e617d8cc7198610cc5738a67022e4c544f294fd1876218c11086690816125c5d7815b06ea32ca219c343022e0d745fe85b522d2279437d8cc102a2317c0948a670e9a054a1dbc3b708663e6c1f78f9c88670fa41f18fa0885f46b400d801d094d10ae37b800119861bac62f4423893621dc43e934d0fc910162ca81890b1a16441319425031d0a9e09e81b085231cfc341427b854e091211bc40f0e4e0c1c3a082911ff9075e39381c903ae457411b87650a9a1d04030827a87db0d0c1a6821c82e319bc05040d98b7a03640b843db8d8a144c9bd42538126094a0cac3db07da06542028eca882f123422b84cd117110562fb95dc85db0e2c92f41e58a1a0bb20efc1e50412077c1ba81b4882710cc7da8f5504e9074e31d929882c3074c0b08a44866b0e84314860880b7007c1ad805a846f0cd411b440f809e02ea1c2c35b0709102686990c3086a3c82119ccf50d9e2a3210dc21b1cd23d641188f4e8437086c73282331cc5086e11f821a880b0fb41ea8ee087e33f4484d951b1d490fb61ed819507d60f4c766419587de0fb40ca43db90aa418c1f883db220d0ffe2b58fb887fb0bf42f843fb8f4e3ac21f9c35b007501ae005806a86ef0ddc2ee84db1a110f067d78e8d03023e2a1decfad03023e221dccb3b143213945ab43b79cde39cc1f08e7487671bdc00083ab8f462db21cdd0b5218a10cc7914127824e46d21c9c30705310e161ae8a90870722745354347868e2b5a1bcc0070077163401d43778bba0ddc1f183cb1d990dde76183d721c5003e067800e86e703bc192920e86db15b4839436780b217d21b0c5990c2e4d3c2b9934a86b315b482743498bde4e22002c00526f10d1e6298bed167a324c3e58c94867b17cca2f433ba7260cd60538008864b024c04b81a3035203a407180b4863702a404741cf839e329a189cbcb260e2f12182ca7b075a299a17bc5bb11790bc65ee8c0517d619ac5ff40d38a7a034a115c04f04550bbe36386c5170d0bb6976872a85bf0a3c0ec42dd84760bf400f42db85d2099a164d53f24750b1e0c3821904cd0b0e8978f2f086643ea129c1a104a50b061a19342857709b417081b4856f0bec10442b5830e449c007429b87c600cc14d42b3a056139c80a42b1891a056a154c34128dd001e0039464809f001c0274009800e0022153c0070fe50a860038376853b001c4bb429b800e0eca148c00713ad0a3600394728517001ca274289800e2de2143c00713950a0e0038c1a8503001c544427f800e333213ac007090509ce0038be484db001c6324267800e3152132c00718e5098e0038c0e84c3001c6794259800e328a12bc00715d909460038acc849b001c56e4245800e323211dc00713f108de00389928457001c5e74229800e2a92113c007177d08760038ba48427001c58d4209800e2c4a0fdc007166507e60038b4283cb001c5b741df800e28720dac00716b106ce0038b62831f001c6014189800e28fa0c3c00717e5))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc4fd89cd13c2271419f835b091a166490785bb038602ac06180c10146265c4ec859505ca01948f5881f113a19a43ec86bd13ea1e04377811703aa02440838444834f27144e6823913c1063e20184011d2506261a2922e804f002c01341878a761a1207ccc891676323c07c8a5883070744741417582ea060c7b583d31ec9060e1f583d91ec105d67b48f6307aa3dca0b9d0f1221a0f4476e4171a03e0fa4800415f9da20f2c76d415b87fa3a2a0abc53d22fd018e234863b00c6096c343415590f60b4a0a8c59707920bec5ae40b5a00a02d48154133a8f217f419940eda052403c1f083cb034e40fa073c0070b3a16ec07680e70d7104562f085810de903e61fe829481eb081c0aa40d5ab2e03c205dc5b70826126c0a8837d086e079a058c34d040e0bcc08886cb266604ca050c5b30c91013e76b84351cbd010696480d528121f0a019c1b9010a256a00fc6ab1d15003e2a082be800f103c050801f001e01040198183009e0c4400380b10cde00ec0da40b1803e003c0c1804f0622001c019858d0de9013e02080090066163400f82dd09c6013c003889c809f028400f800f0082060c0988157061e0622007c0410306003c20783ed009e091410e824d0cde4d9c43f81870f5e092c12a827b0396075a027c28d081e00cc2c6828b1139003e02780b10082103c05d824504ce07e49b3800f10ed02ee20780bb09e20aea05dc40f069a092c1b1830f23d606d413687d704321ecc12e80cf04fd02c602781e1008200cc2078213030e001c0c782730b1a0b84056c66f0581013e10e835d045600cc01d82088083013c05d8041003d01963f487308083060c019804104fa084c0c3828705f2138c0538188808300cc0c180410426061c0328311051600ea032c3790425018603293068083060c01984a900c202b418883ed00824c1a056c26703f60d6c058406180c20fb401982a5015a07e407c86c5260e21dc43e87b30e9e04dca8980c904b2209c14c40ad86be0a942c680f911390186019821d07e6082202dc1af03620b640f2404191061f8443b87870da60ad4126403384c200cc0c1915d0082055c02780ad062202ec16e805b00c102b602d840f01f20186537801f02e20b02020c18322ba010403080f50541018600f82dd00b6123c0278ea706d61f6405d82c502e901062de8041046e05cc49a403383064574027803303be02b402d8061043a0a2415b82291d4e4fbc11340ad848a1de40c782570d6a0bec9f7827e80c3013c0308cad2a4a0a02030c3ed26ce19bc43f88830f5e1f84016818704f64db2019c183009e123c01980e90cfe02b4097802106fe057c7df80ff01f20182056c04f0306123c07180e903a60b743a0805b003e40a47fe8f4506160c1c0f487d7022a1e1c05688a903c605040d98457269e46f40ad839d084e177c31b41b38d221a84822903f08d20ff40d941d38e8240a47a28f1103e61a8481f81d3053a403c80d8395073e57020f9d46b0aa2221481a83d3203500ce0278741091e40a4748803307c60fbc1eb900f207e499c80d4033885a0e5413a900f101e00cc8c6838c834f56ac80d40f9851a03e40fc41a1869e0d34519413186ca102c0ee856903de45340b480df026104167f98e81020a4b247f7829b1ff21a84a0487ff293504163a292f5245103e614682da801f1ecc007813681d719bc02b8a6281cb0e3ca0d406d8a7a0162010c021013601b40d081ad034e024c995849707fe0d2412181f30d4a22e2010c09b020a008403681a1035a069c07c83df092e094c44280e5059203aa07cc59701f215c41ff849f0bc6221435480e481d72bf41da84b081cb101c80a902b079a401206ec0dd07c20f9480e40dda0060fac80040b58672407a023d035201e0f9481f4021880a026c03681ad034e03ac13280470042039406e809704a20f7c99583ff08221a7c16380750722322a010c047013609940d081ad0042011c04d8265110a101403681ad192a0944995849719161a4c20f84de804322144998020808f026c132888500da06840d681a704c602d40108407008e106c9a9848b0ae21bdc20a85e706020e9c39f82ed2509106e20a83a484c70994202809b00da2d0464a8251092e0ff4645841f203d03ae202809b01d601b40d081ad04c6296c4428a5f08360df48094407880e0f641f28ffe880f404c1e79002880b026c132888501d6101437b830100b110161ae80eb034206b416c80210002094402c8301029a336ca178bcc87cf15ac2f792f10c5d0f268b48cd687233224647840718a2543c1808c2a8693011c1d182c78b2e0e42159c09b06ce15bc36f82b3222a0fac88542b387aa0f3c877428386ce1b7c87c9139079a446a132c1ad0342026c036826381de094e2dc83ff09aa0d22128c06d035a12342f393530ae2024c2cc81a1034e090c04781f30d4a4a9a121d5470ec20c0a075c06d034e16741b8832120e206b407580b907fe094a082c06d034206b40d3810483db29d444e8a7882472a3444e8a80820b16ec0f783291e2a025c072846307fe041205ac2b31f5901b60368301030502c601d826480db024c04b809b016206840d382d9010201b4133821d030e0b1c1fe82470f521ecc09b80c9053203a405a406d834e06b40d080b10136024c1819447009e025c16c80810516048c07780e901c64dfc05a8ea703da) (ReplayFast.packedGroup 6 0x1c2dd8617091a045435286ab00724d4c45e80d7060e073422b828501be575478a4039800e16ec9a980270392015c5d4806d00ca2f4ca7e8b8c804f001c0138a3301ce0cdc91c81b30d4a00e446180a704de571a01cc0271752009cab280271772001c0138a3301ce0cdc35286ab036648e401c95d500fe023415680e101b2022c0b5839706aa07f40dc4039800e009c51980e70b3a16ec02b82f713a2003400482fd0072001c0138a330b3a039c00683370d5606cc91c85bb0262077403b82ad27ca01f4a50814f0902050cabf4039a45a074c2c882ef103d009e00385bb0132009c246861726a600e40d995d50d5604d201cc099000e16ec013861726a6143401c86a514ca035c0a680cc81af16ec9a9836508164c540f7854f02d20ac2066c191144202b61fe802d05f6235a01cc0070b76009c24693b923be076c02b8a6500632a04546803b1441009e04c8007092e009c3558031007206ccaea808d23be0364045816b072e07f40218284811b06cc003807f26f20ab42ce86f7011a25ac8ae835502f6076491e8e9307560112046c0070b3a153c1cb8373050901fe9dc931500fe153a018c0270d56001c04c803127720d942059315235a475400480e31442021454383fd060a3b32018ca650322001c2dd8057006228d45208a3914220b842c880ac8063299400385bb00ae00c450f8a19061a0c3a018ca6505f6111c3ec887900624d9c5394031811a001a013c0070b76015c24b83370bca16042cb8027015600c451b8a6314b203ac12583bb243900c600385bb004e037c8a6832903e23c5424b85e7066e00c400481a5033e533c0364031800e16ec01380df229a0d941ab8f15092e17942cb8099257200c419b817f019a035c0918149a89605ec0634123800e125c2dd85e50b2e16042f3833700ae026427d82ad050a1a5c0b881ed08d2539a06bc007092e0cdc2dd802701be45341b280cd1e2a05042f2859701324ae401885e70a1a035c27d82ad1eba3d6c1e88e66804f00c400384970bce14342dd85e50b2e0cdc04c80f10192009c9dc836503de050406bca7b150229cc5438425083e0c143a840ad948202b451c40cd819a285c1738a4e819b0be41718a14804f001c24b85e7066e009c29e814d0dee000202ac23507ae4262022d0c91d720f5c85f4027800e125c3ff80310b7617942cb833700ae00241838355008a09040134045808a4b241aa83070012076c0038031092e03c42dd85e50b2e179c19b8057013201544b9814906520c7c0bc833d05460a12022c355060e001c24b85bb0bca165c2f380990a9e1ffc0ed803101e2035c2b5833700ae011402a897306520c7cabf833d0d6e184a02ac597060e55841aa85812baa299414286a103720e0c0e240458012002c01381491d2605dc8c980548063001c24b85e70b7617942cb83370132038c074856f064a3c540f8914d247e44a4194835706ca01141c98a65060e0d543ac8581038a00c45234099800e16ec17b9221019a038c074809901363c540f8914d1cf20ca41ab836523b60c1c1aa94e90312048c5324115800e038c78a80e90b76185c9a986a5254a115a066c0070b76124c08a86170986033435586a5034e0c1c1aa86f703ae28840a690c920823ae486b829b047e42dc964906483af001c2dd9353092604d41fb95c6822b001c2dd922105ee124c08a859d066e06cc4e8800d0d5600240eb833f05fa077c0e9813103ba01dc18394a1029e1204964957e83a7074c1b587d9102e337c67d8cf5189e162c3b741df800e0bdc2dd92210926167400689d10012075c19f81d3067e0bf41b587d910f2506c9b38cd683a70c5418b835b0c6a18ac1bd8c13183e10940e941d7800e32b41a68ca717ee32446508b47049619bc2c880b10d8a018490e8c35020e02ac4804115800e16ec91082f7022a151c0048a2114ca0cfc0c882f902472a341b587d910f2189a08ac0070b76488417b84930bce1aac3528195023e4a5496481230012075c0c881df143e0ee4337811483bf4b2445b41d794b2285c07580528247299400385bb22a2076c24985e70d56065494a811f0bc2160491082f703ae0b6409141d7883a28820e9c5b310c1072e36d8bc683730e6c1d682a8826b06cc00394151186029c09a81f08367001c78a897301be10320d3c5bb06ca47540f78169073105c675b90c707ae42f209ac0e304de0a12086c3411021042e0b88e8681bb449488495a31f89013e0278ee4816b0c7c8dd4073821a01cc0038599016a00242cb81a70216176c35580dd07424ae42b785f301e20a8c0ca410b8bce03bc085900f206a3a444178134821b01cc003838701ba176c0779035021a3a4206ec073000e179c355804680e7001c2ec85d70366037481481b907c201cc8d8903e837340a41f18e908367001c2ec85d70b2e16640d941b5824e0e848fe862d20a106ce8079029232615bc81f83ef1d21037681483cb203502d6003853d02ce0c041f381b6808f011c2ed80dd0169030606081b3200a0f2c80a41b387c20f547ff41a78b3a001a08bc30104d21fc418f85328183404480083cf203d028e1e8910e80cb069c4d489cd13c227141ad823b001212342cc920f0a1a214439f89fb00ca1a944db92a708ae0bec016803b0fb627d43a782f723be0e7c1fe89f7043e485c38d40658476069c4d4800910a2)) (q (ReplayFast.packedGroup 6 0x24ca2385430ade00ba01fc6f719220d1c0e782c3083e43c41e7910c805f03041e285f307664b74117401f96562cdc0658b6a8037001400480070016007c2a38543007e125c0178285006e174c2ec80911a2646b433183bf003603c42fe85fb018e0704217403f874646bc03d4037800e125c8d6866324fa0efc00d801301e21ac406393d5067648544b3402f800e002400f8547001656ac00492f50d5600dc0d7817900e2001c0048037035e05e4355801f0a8e150c8c986a125ea125c005802f0dee0eac5ae90410862440a017cfd1007e011c0228271005e166c02ac1eb0e6d011e30c861f21d900fe7e895a5007e3afa022c06704161e543ce879f0eb6021c73d8ea51d920aac758402f8dbe04047118fc71db6442c710909f005e43ba01bc6ab000e002400f85470a86464c97a84970016001494080f1006a0cec4c286df0dee090408083ab02e6009e01390e507ae3b12013c3e302bd007e0058007001200140db801d01fa05f403e849726560066355819480170024003853d092e4cac355800b003206dc00e8195023e13fc240812080333efc003853d06b2038c074809b011e094c05491292899002e00380370a7a4cac355849700d2477c005809b001b15bc023400b836e007408f80fd0c090016003800d000a4ee4005800901a6209c18180e302ad002e01380070b76015cabb800501b24ee4112849723be076c006817f060e0d5400586cf06d23f7c7f987d90f0221e400c942f0f62523c5e3401997fe318410c8b56801700346488007000a4ee40bf8355060e125c8ef85bb00ae003401381c90032002c00f804503721a943ac4045a5920112005c161001617d47cb4045837e0a7cabf87a08033001c00293b902fe0d54183849723be16ec02b800d0dbe492c00c801f037255842408186803f001c00293b9060e125c8ef8027039216ec06f8f1503e2453419494f929dd006600385bb00ae0034002849723be492c9dc8355060e03a413c81b8800b001c00c800d262a001417b8027039216ec00f805704ed007e013800d000e006498a8009003e001417b804500aa0d6c13586db17910156022802706ea2dea022c045003e00340038019262a002400282f7004e01542728c1080ab011400f800d000e006498a8009000a0bdc013835b0396007c1ad9525004d011602f8006803f001c00c800d262a002400282f7004e16ec648801f00ae32b200fcc9b1942109438f85930376043c362838101422e8a00cc007000a0bdc00680270b76015c00c8cad003e151c0048c911942043c36283811751007e0028019039e001c2dd8057195a1bdc17b8493001a009c2f386a52082007c59d8c8b1912314417483da803f19bc5d44019800a076c013800705ee124c006801f0032026c2a380d1045a1aac08f92c9000100e61f884351e2e3c641188e6080031bdc00088b70755007e37b800906aa1b3c0008cd7285e110a002c007092e0012008ce770509001600680270392001c2dd80111e2a45341b280390292001c0088f151cee003401c800712d64ae401381c92b2e03a400885bb229a0d9400f81cf065e07c478a81c30656001437b8057055e0a140b986ab0bce0ab4afe804501e60e2436f8367013a01547794039800e16ec008914d065600e40788373012e15b40548192803f001c2dd8011229a0d9419481f11e2a009c0e4801f01d20804894803929d2016200fc0070b7600448a683651e2a003401381c901e2007c4b58148803f009c0e4800d000e00440789597003e16ec8a68365065207c478a92b9023e0edc15695fd299e016200fc0070b7600448a68365065207c478a8057004e072435585e50bce165c15695fd0a9e04cc02c4011800e003401381c901c6198c008896b003e016403686ab232603b2036c5bb050a0654ab081b528b5007e0068c91000e16ec008915101be1bdc03681cf1936107c79540118cc6037c0718011001a002433180e3004e01bc5ae80851d0a3a4474383d5003d01be0598bc3162a107c0428e8680db00340138c9101662ea201ccf1501e2005c037402d85f200ca008cf051e0e0f5c72c400d800e16ec30b86a500ee0034003848d022a16ec02b81db00222cdc63e82fb007631d44b5830702090046003848d0b76185c01c8057001a076c01681150d56009c1a5935305ca0dac3eb87b300da004460f803b1826477c320406d801a001c0ed85bb00ae12340138b730b2a22745b591df076500b65b38c6f19da302c01682fb00761f5c672806d23be1bac674407f96ca2d8444e91df16bd01b63e282b907f20c62008c24b043204dc36c80c91e2a4de415683fa801b2d1c003848d022a16ec30b86ab26a61664008800d01b24ee429e83fd044a0c1c1aa90c3083a3acc1f190b28023009c00385bb00ae32b42ca8617091a045435286ab0b3200e49a9850d00da073c37b807f05ee27441aa80110d8a328203fc3fd225e3ba41eb911d2baa198c78a403980722ea203bd3b900db069c06b4039800e16ec30b802700ae55dc24681150d56166401c935300da454400c8547006e076c8d68225050a4b2458a85470a1a0bec1fe8e9306d60ddc0d587db0faa4142036c007091a04542dd805700da4ee48ef81db060e0d5403b89ab138600ec4e04077804e1b6c0828b0e80db001c2dd86170d4a4d4c036854f034e1bdc221800080db) (ReplayFast.packedGroup 6 0x47c24083df195a065494a82150cee001c2f386a507fe001406d8c91006a04f464d863d0b2e00e401b8e968073285c02e8b08806f014c01c88588063059c8ef81b10c0e036c09e402781e2026c01080270d12059c4424027800e0ffc01385b90fc5009e04b80210136001c1ff802706920e9420d819d0be64af416940278042001c1ef8359003a002c01880ff1296009c176838b257a0b3a018c09b05660a0a014cc35194e2ea453280f51941009e071831a8017002c00ec007092e4842005c00b000e04a400e849300d2047c0ca8027017e0ea4ac884150e09009e03480f120e24a2c0928602803b001c1cb8497023d002e00380e301d203bc04b80931cf2002c1ac8029064602a2008c007092e001c00485430a8e000c002801d007e00240018019006e0114003853d0062058c00e85470022001c29e85430a8e07ac43a80270d423bdc1b34045800e14f40188059034a067c0b1801d0a86151c3558045050a0e2443d9589013a17cc1078e92808b0074003853d0a86017c1b3804480bf001c2e98056808b001c2a18547074218b42f981270d5614f402c805e806f00240018019003a001c29e85430a8e00dc02285d30d560a1409383a3072e0e8400980590be618b402b836700bf498442c8b46808b00240018037003a001c2a3804500be018c1e583d71d8d018e76983e321cd017e76f80a32001009e013910b1db60f448774045800e150c2a38005007f0e8c95c884301e100de00380370b3a151c29e887b007e06ac1b8930f08cd005642c8014807f001c2a3853d10f600fa00ac0151dce44b41f190f8802b005402290ff075e425c0318f5e808b0f841f48eda802b005487e403fa61e0b4a01bc0070a8e14f4017801d800e14f42a185470042024c0d1856f003a030416a8154803b46fc49982d28033000c0048019012600740d181a9022d007604980ef01d2038c00383ff06b20074047811b02390076180826901520cac19194e9033a529a00cc0090006001c19d8037000e125c00385e700320c040db8163003a04ac0b39153005e4ed401f83a8806f0024001830104d2001c19d85470a8614f4ab0849700ce0114142803700be1cfc1e2864f00dd01162a18547060209a4022806d0c8601be05a833c80db0c0413483330cbe0c7ca71819f0599019e43d83c3050a498496280d480bf01e406a4031833e1124838401587c20fa476c40038012000c00a8031000e166c0d6853d0a86151c181804506a60cd424b873f006e0a12022c6ab0d424642018c0310012000c00a80070a7a150c2a3850d05b20014022805f00de019c3378a3300da001403b8afd095e2e4a03bc59103a2126c072406d857a2c4401d8bc480cf017c002809500e2019c0368a8480e329fca178bc680cf00145828005012a019c50f8a530f962902033c89900cd01be0048007002a150c29e800500de2bbc66a8cd91132319a037c009000e00542a1853d000600c4022805f177200140c5805904e2043416c806f097a2274669406f831601bc57e803b152901be2da836b0fb221e4a62815314d5017e0028cad00be19bc6458ad518a2322459d87cb05e1017e5d18ba1171e2a7c58487cb16e9016e519866f14b101160d581ad000e14f42a181a50a8e1434022805f14ca017c65681a1195a165402d806f18a23224a5186c528ae208a037ccad0b2a01c40378ba080e332b42ca806f0eba2fba037c49b03a21b141fa405b8b2a2d0464e86c507fa016a02fc2d9021a0d7402f83690fae1e1c110835d00ce50dc036ccd9285e2f2a033cb99285e319a02fc05f150a287c53f8a5307fa1fea02fc35d00be202c535405f86ba16341604045835606b4003853d0a8606942a3850d05b2001457e804500be282c506866b1401017e002805f012a2bfc54c8aa7159e1bac056405f8b1e0014362805b05820ff41c24045800a32b456d8a0315262b1c0d0859507fa1bac362871925e61cca018c0030062001a00ac00700060054018c33b060500560018009002a011400384932712166c2c0895507fe16e445e809b05b2088c355811f259222dc0ed800516ba2d1c086836b0fae1e1c0188b0d151e449c583403186d61f643c0867b006100e63808038808b00540018009008a001c2f391df00421aac08f83a10d1a18b438240558cde2c22022c497000d005600180070012015424b8014805f46b433180d4802b001400380210bce005401783a30089015600180070012124c04d80550be6017c01a841880bf01542f980070926026c31180350329015600280070926026c2f38015008a0ea4017c005060604bc01781b0808b1aac08f4015802a004c42d81b102360c0a01fc5f3006b0f1c94580d4805f00d494080f0803700748d7811e801704648384003800e0024002800b0036038c07480ef0136024c001859b00ae1cfc8bd83df0ae646b42a1856f005e016401f86a100a900be0d4809706a6537419882028007511c049809b01de038c00380030bce1a6c35591ad005e1bdc6748c6f16ce1bac44b8c0a805f05d437b90c108ca11a410683eb2231000e04d80ef01d2038c00380050352150c838856f005e4b7c001804700b201141a34047a9c60a7ca9f865e808b1a8400385430a1a07ac1b38159008a05740dc841f0bfe033c7b74045800a2bf454f8ad515762b6c0e8849b02dd00be00380ef0136))) (q (q (ReplayFast.packedGroup 6 0x152014c025002603a403a4025804e001c29a853b0b7200040bf8005060e0c240398025010203a400b80570bca03e435586b5177204341b483b90fba0ff43d58f09042240da012c007000205fc01383070a760c2403980250d564d7a012c007000205fc01383070a760c240398013050a4a54012940305be22dc5ae40258a6a14ec1dc808502b5004e00385350a7600048c9856f24b20e8c1d080130be60e5c0129261116e0ee2012c0070a7614d41d08629004e00a492c91fd04e20e5c2f9860d074600ac95c856f2326000401780251fa200c404280830302082c3ca91b310a600dc2608f29006a44aa01bc50d01ba00d477e84fb1e4d00d60fa824f146602bc084844e806315bc7434025800e14ec000802507de0f5401884fb1cb210d41e040319cba10d47674025800e14ec0008025009d00be003853b1f0a3e241f78e6c80534b5c0004027800e14d429d8001004e464c2b7956123fa0e8c1d086292572004c2f9862d005e10240188eb1031a0f74014403187de396c21a8eb4805f0004930841d16ae2c8c08886c91f2d009e003853b004e3fcc7f783e107963fdc7898ff0804f001c29d8e81004e3fca014c4fb2175009e1f18fee804b407c1de83d709f64052011c0c3118602f409d940480430bfc0004017800205fc00380e9002e010a00ec307061201cc9af401992ea001a008cb4700130bf400040038002004417e800500020024008800306862ff454d400f87e627fa004c0010022000c1a182f917fa0024003849709c200143568a0f15521654367942f06d252f4aca82c115fa2bc43ec86bd015619a41278781001e340404292c910ae39f2004c00100220014001800700122a6c356817f0076007457e8aa90186230c0538417280e0c2456286a5016d000e00280091536138400180050012001c58289850e7e284c0818679092e45ec074828509a24da4a04800102fe0f7c2a7938d00320c240c74003801200145828011000a00045078aa915361ab417c942f15e21b3c57e8007092e1cfc001836d0bce150409f8cbe8007001c39f8011000200145078aa90d5a125c17c86cf285e2bf4578867d0005002600080090021007ea568b1916ae2da41358b0e803b0d0ca3782fd15522ae41878af08033001c8e180e9092e1cfc4b389850cf252c407d829707863a4a008c0190022000400e801f1752051c0968ca114ca052ca1a401f80320004003803d014e2ea45a38ca1195a02c461a401d803200040088147003a007c51b8b7517de2c5c1a582ff0a29007ea91878d0f020b2a00ec019000200440a385b5037a04b45fb8ca11922326c0e394350936162c212879302ca159c65687351a810066000851f000e165c008817f003245745d48b47003a30d40ec83090a82044a00cc007003e32b439f8018803f00440038497000229945d4801d06ea150411e8c908033001c00880010032150400e400b85fe002a00ec51f028e04b45a3943505fe0214a524019a656001a005c0850331002617e94872b1d000e0038ef704be0062000c065004a001c0018599091a4e2400e80590012150c2a3850d000a000409c86ad021a002c1fe82fb06d61f6c3a7871b0d5a007c57e94531609007e37586e5021a16d437d814109d6007c18082d310f63fc200fc6410886027c6374001800e01940018599091a4e2400280250762007408680590012150c2a38139000217941b6804100160ff417d802106d60c043eb87d9104221e400f83128043436409c86a1008e496c347400180ca009400380030b3212349c4801d00b204e400283b1021a00242a185470a1a1aac352800b07fa0bec1b587d70fb21f6c41088790e9e0c4c38e871b00021af437280e9003e0c0413481ff05a20b4cabf887b055d007e5808c19013e008a000c00700ca000c2cc848d2712009400e805908ae4b247fb802106021ffc000401d804a001c00480650a86151c0018599091a4e2400281c106764e3ca0a88c301860074190831f064e041c0d481ab033e174c07884550d56198c214828527ea10741668101003e2cc407b8b26804b001c00480650a86151c0018599091a4e2400280250382505446180c3003a0c9c0d481ab0ba603c422a86ab0cc610a414293f5083a2d1a012c027000e002403285430a8e000c2cc848d271214340028139195a1c7c0d08ae114ca329c6508c9b038e06f42ca93050d8a018405d8423020e316407483010049009e003800900ca150c0018599091a4e2461a8b4705ea00a2011cce519d2528c637401d891a0314061836080334e04003400980ca00240014011800a2b82004c007091a179c1ac93530b324e2400283df0d4a1aac020934f01d206542688009116e002e5b38a9b163a02245b94009968e001c2cc848d2712179c35593530d4a4d3c074819509a2037c1ac8041000a086c0e38ae08007001c00480030032004424b801d0016001c01380e9023e01340638023005e059c8ef82a6805f009c005801d01d2047c0269227015601640ca811f000e179c1ff929507be1a9433b8cad006a17cc1c583a90bd21c34083802f00a6216402d872903aa1e244418833186900be59d80391679009e00e800b000e00141ef802701c6047c0ca8031005e038c00383ff000a210c01a85f307161c341d4402f801600740138007000a038c08f803100b20654028802f01c6) (ReplayFast.packedGroup 4 0x5fc035800102fe001400b80228017001c00980150a6a029c09c801d004e001c00a85350a7614340008005004a0434007802d15fa4f3c3eb87db0f0e1dec005814517c2449c635400f800a28cc014800f15fa28ec0cb8a74805329e450681971481003ea29835d001d009600a8cad000e14d429d8024804f0004002802716122a4c59f8b2d195a285c1a682ea804f00140138000803b001c29a853b0a1a0004002801d168e009e3568a210d9e2daa00ec001010a0ff400e8cad004b06840008a650066328200ec001000a0434356819b06de236408387dd0fb61b943d5877b0e9e092412381990e3a081410b81410d7a41442f54015802a0002009c0010026005617f80108027004c01380070a7600040bf86a50039004e0098027000e14d429d85b9000205fc0128029005607042ce85e5012200bc34d86ab060e0c2414282692386500c1a884f5252a037c05c828f052605b400a83570216107c0188cad0d8a324a018c8b70006001c5af858b00fd00be0c280068057009c015800102fe001c184873f232100ae0128013004e00a403a80ab000e14d429d85b9000205fc183830900e609a42f286ab01220a14015830b0fb21e0443c87b114664d9c50f8a7f010a060a015c4fb09f20004656929505ae0cb427b80a5018e012402583c1116e)) (q (ReplayFast.packedGroup 3 0x4002866f1a7228cc3eb84e30f0e2bf45bb91271775005e00580070b72125c18e8291000a0004004802100261ad400b8a710d9e335200bc0050d6a002c00385b9092e05442f04013995a016c00b866f0025005ea5b8ba0801b002c00385b9092e005c00c85e123be1aac00640178016001c24b85e7000e125c00585b9000205fc35585e123be006c1848073060d002600580070b72125c2f080070b2e160400585b9092e0c741488001000a179c352902d002e1ab400486f50465005e000852b1941004ea5b8c888017001c24b80070026166429a853b0b7200040bf801500160c2400b85e50d560ff47fb40178002) (q (ReplayFast.packedGroup 2 0x2600080031799001e0008003194d000600385b900164d4c00385b9001a22f4004800b000e16e424b831d05220004002800f0022004c086838506d21f643c0801f1466287c3378a18801f002400580070b72125c18e8291000200140108013002e00640fb80710d9e003a00cc0090016001c2dc8497063a) (ReplayFast.packedGroup 0 0x1400180011602001c0008003002a002460c819719d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30188 : (runProg 6 (evenMask 217) (s30188,get4 s30188 0) p30188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h72 h80 h88 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R (R Z7445 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5061,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1852,(R Z5553 u87 87),Z1852,Z1852⟩,⟨(R u113 Z2514 113),Z6548,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z141,Z3878,Z7554,Z141⟩,⟨Z1330,(R (R Z5177 u63 63) u127 127),Z1330,Z1330⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5710 u96 96),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2787,(R (R Z6782 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4420 u63 63) u87 87) u127 127),(R Z7767 u64 64),(R u65 Z441 65)⟩,⟨Z1442,(R (R Z5302 u63 63) u127 127),Z1442,Z1442⟩,⟨Z2236,Z5960,Z2236,Z2236⟩,⟨(R u60 Z3055 60),(R (R Z6933 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z567,(R (R Z4708 u63 63) u127 127),Z567,Z567⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5433 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2329,(R (R Z6299 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3452,(R (R Z7191 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R (R Z7463 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z962,(R (R (R Z5087 u63 63) u84 84) u127 127),Z962,Z962⟩,⟨Z1870,(R Z5587 u96 96),Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z6617,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4104,(R Z7611 u64 64),(R u1 Z195 1)⟩,⟨Z1358,(R (R Z5214 u86 86) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2115 109),(R (R (R Z5737 u63 63) u96 96) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6807,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z492,(R Z4527 u96 96),(R Z7796 u64 64),Z492⟩,⟨(R u93 Z1485 93),(R Z5342 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,Z6020,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6986,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨Z1759,(R (R Z5457 u86 86) u96 96),Z1759,Z1759⟩,⟨(R u109 Z2361 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R (R Z7481 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1009,(R Z5113 u87 87),Z1009,Z1009⟩,⟨Z1951,(R (R Z5624 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u49 Z2591 49),Z6668,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4209 u96 96),Z7705,(R u72 Z286 72)⟩,⟨Z1394,Z5240,Z1394,Z1394⟩,⟨Z2165,(R (R Z5773 u63 63) u127 127),Z2165,Z2165⟩,⟨(R u60 Z2949 60),Z6841,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z512,(R Z4592 u103 103),Z7833,Z512⟩,⟨(R u29 Z1503 29),(R (R Z5367 u84 84) u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2279,(R (R Z6111 u16 16) u80 80),Z2279,Z2279⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z7078 u16 16) u80 80),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4959 u86 86),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1813 u103 103),(R (R Z5486 u86 86) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2435,Z6360,Z2435,Z2435⟩,⟨Z3569,Z7323,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,Z7515,(R u1 Z99 1)⟩,⟨(R Z1172 u24 24),(R Z5143 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1981,Z5673,Z1981,Z1981⟩,⟨(R u49 Z2682 49),Z6729,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4319 u86 86),Z7734,(R u72 Z383 72)⟩,⟨Z1418,(R (R (R Z5267 u63 63) u96 96) u127 127),Z1418,Z1418⟩,⟨Z2189,(R Z5817 u103 103),Z2189,Z2189⟩,⟨(R Z2996 u124 124),Z6863,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z545,(R (R (R Z4647 u63 63) u103 103) u127 127),Z545,Z545⟩,⟨(R u29 Z1565 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2306 45),Z6192,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3375,Z7137,Z3375,Z3375⟩⟩,⟨⟨Z724,(R (R (R Z5011 u63 63) u96 96) u127 127),Z724,Z724⟩,⟨Z1830,(R Z5525 u87 87),Z1830,Z1830⟩,⟨(R Z2483 u80 80),(R Z6448 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3619,(R (R Z7415 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3680,(R (R Z7449 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z906,Z5066,Z906,Z906⟩,⟨Z1856,(R (R Z5560 u87 87) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2518 113),Z6564,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z163 u8 8),Z4052,Z7562,(R Z163 u8 8)⟩,⟨Z1343,Z5185,Z1343,Z1343⟩,⟨(R u72 Z2069 72),(R Z5718 u96 96),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R Z6786 u16 16) u80 80),(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z460,Z4447,Z7771,Z460⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z5316 u84 84) u86 86) u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2240,Z5980,Z2240,Z2240⟩,⟨(R u60 Z3062 60),(R (R Z6940 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z574,(R Z4906 u86 86),Z574,Z574⟩,⟨Z1723,(R Z5437 u86 86),Z1723,Z1723⟩,⟨(R u45 Z2333 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,(R (R Z7196 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5091 u86 86) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u109 Z1906 109),(R Z5598 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2554 113),Z6624,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z4124,(R Z7622 u64 64),Z244⟩,⟨Z1365,(R (R (R Z5221 u63 63) u86 86) u127 127),Z1365,Z1365⟩,⟨Z2136,(R Z5745 u96 96),Z2136,Z2136⟩,⟨(R u120 Z2883 120),Z6812,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z498,(R Z4547 u96 96),(R Z7802 u64 64),Z498⟩,⟨(R u93 Z1489 93),(R Z5350 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2257,Z6036,Z2257,Z2257⟩,⟨Z3175,Z7010,Z3175,Z3175⟩⟩,⟨⟨Z606,(R (R Z4936 u63 63) u127 127),Z606,Z606⟩,⟨Z1763,(R (R (R (R Z5463 u63 63) u86 86) u96 96) u127 127),Z1763,Z1763⟩,⟨(R u109 Z2365 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3508,(R (R Z7299 u16 16) u80 80),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R Z1015 u24 24),Z5120,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1961,Z5638,Z1961,Z1961⟩,⟨(R u113 Z2612 113),(R Z6688 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z4235,Z7710,Z300⟩,⟨Z1403,Z5249,Z1403,Z1403⟩,⟨Z2175,(R Z5789 u103 103),Z2175,Z2175⟩,⟨(R u60 Z2962 60),Z6848,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z521,Z4599,Z521,Z521⟩,⟨(R u29 Z1507 29),(R Z5373 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2289 u124 124),Z6136,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3320,Z7085,Z3320,Z3320⟩⟩,⟨⟨Z671,(R Z4972 u87 87),Z671,Z671⟩,⟨Z1818,(R (R (R Z5493 u63 63) u86 86) u127 127),Z1818,Z1818⟩,⟨(R (R Z2458 u16 16) u64 64),Z6368,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3575,(R (R Z7398 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,Z7522,(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),(R Z5157 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1987,(R (R Z5679 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2734,Z6742,Z2734,Z2734⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4343 u86 86),Z7741,(R u88 (R u72 Z391 72) 88)⟩,⟨(R u60 Z1422 60),Z5278,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2199,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2199,Z2199⟩,⟨(R u60 Z3007 60),Z6872,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z550,Z4655,Z550,Z550⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5401 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2313 109),Z6216,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3408,Z7145,Z3408,Z3408⟩⟩,⟨⟨Z768,(R (R Z5028 u63 63) u127 127),Z768,Z768⟩,⟨Z1834,(R (R Z5532 u87 87) u96 96),Z1834,Z1834⟩,⟨(R Z2487 u80 80),Z6508,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3635,(R (R Z7419 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R (R Z7453 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R Z5074 u84 84) u87 87),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1860,(R Z5570 u87 87),Z1860,Z1860⟩,⟨(R u49 Z2524 49),Z6576,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z167 u8 8),Z4083,Z7582,(R Z167 u8 8)⟩,⟨Z1348,(R (R Z5194 u84 84) u87 87),Z1348,Z1348⟩,⟨(R u120 Z2073 120),(R (R (R Z5724 u63 63) u96 96) u127 127),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z475,(R (R Z4467 u63 63) u127 127),Z7776,Z475⟩,⟨(R u29 Z1472 29),(R (R Z5321 u84 84) u86 86),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2244,Z5994,Z2244,Z2244⟩,⟨(R u60 Z3072 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z581,(R Z4913 u103 103),Z581,Z581⟩,⟨Z1736,(R (R Z5446 u86 86) u103 103),Z1736,Z1736⟩,⟨(R u45 Z2337 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3465,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R (R Z7471 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z992,(R Z5100 u86 86),Z992,Z992⟩,⟨Z1936,(R Z5603 u96 96),Z1936,Z1936⟩,⟨(R u113 Z2558 113),Z6640,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z264,Z4163,Z7689,Z264⟩,⟨Z1377,(R Z5228 u87 87),Z1377,Z1377⟩,⟨Z2156,Z5754,Z2156,Z2156⟩,⟨(R u120 Z2887 120),Z6831,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z502,(R Z4557 u103 103),Z7808,Z502⟩,⟨(R u93 Z1493 93),(R Z5357 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2261 60),Z6060,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3182 u64 64),(R Z7033 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4941 u84 84) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1787,(R (R Z5473 u86 86) u103 103),Z1787,Z1787⟩,⟨(R u45 Z2386 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3533,(R (R Z7305 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,Z7494,(R u65 Z70 65)⟩,⟨(R Z1116 u24 24),Z5132,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1969,(R Z5654 u96 96),Z1969,Z1969⟩,⟨(R u113 Z2616 113),Z6704,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4252 u63 63) u127 127),Z7716,(R Z321 u8 8)⟩,⟨Z1409,(R (R Z5257 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2180,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2180,Z2180⟩,⟨Z2982,Z6853,Z2982,Z2982⟩⟩,⟨⟨Z531,Z4615,Z531,Z531⟩,⟨(R u93 Z1532 93),(R Z5380 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2293 u124 124),Z6154,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3335,Z7090,Z3335,Z3335⟩⟩,⟨⟨(R Z694 u16 16),Z4981,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1822,(R (R (R Z5502 u63 63) u86 86) u127 127),Z1822,Z1822⟩,⟨Z2466,Z6412,Z2466,Z2466⟩,⟨Z3591,(R (R Z7403 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,Z7532,(R u65 Z117 65)⟩,⟨Z1307,Z5163,Z1307,Z1307⟩,⟨Z1999,Z5687,Z1999,Z1999⟩,⟨(R Z2755 u56 56),Z6755,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4363 u86 86),Z7746,(R (R u72 Z401 72) u80 80)⟩,⟨(R u60 Z1426 60),(R (R Z5284 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2212,(R (R Z5842 u63 63) u127 127),Z2212,Z2212⟩,⟨Z3045,(R Z6880 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z556,(R (R Z4671 u63 63) u127 127),Z556,Z556⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5411 u63 63) u84 84) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2318 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,(R Z7151 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R Z774 u80 80),Z5036,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1838,(R (R Z5536 u87 87) u96 96),Z1838,Z1838⟩,⟨(R u49 Z2505 49),Z6524,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3642,(R (R Z7435 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R (R Z7459 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z941,(R Z5079 u84 84),Z941,Z941⟩,⟨Z1866,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1866,Z1866⟩,⟨(R u49 Z2529 49),Z6604,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4092 u103 103),Z7603,(R u72 Z180 72)⟩,⟨Z1354,(R Z5206 u84 84),Z1354,Z1354⟩,⟨Z2083,(R (R Z5730 u96 96) u103 103),Z2083,Z2083⟩,⟨(R u120 Z2874 120),Z6800,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z486,Z4507,Z7783,Z486⟩,⟨(R u29 Z1477 29),(R (R Z5333 u84 84) u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2248 60),Z6004,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3076 60),Z6969,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4922 u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1751,(R Z5452 u86 86),Z1751,Z1751⟩,⟨(R u109 Z2357 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,Z7248,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7475 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z999,(R Z5106 u87 87),Z999,Z999⟩,⟨Z1945,Z5610,Z1945,Z1945⟩,⟨(R u49 Z2587 49),(R Z6652 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z275 72),Z4184,(R Z7696 u64 64),(R u72 Z275 72)⟩,⟨Z1384,(R (R (R Z5234 u63 63) u87 87) u127 127),Z1384,Z1384⟩,⟨Z2160,(R Z5766 u103 103),Z2160,Z2160⟩,⟨(R u113 Z2933 113),Z6837,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z508,Z4584,Z7820,Z508⟩,⟨(R u93 Z1499 93),(R (R Z5363 u84 84) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2272,Z6076,Z2272,Z2272⟩,⟨Z3207,(R (R Z7069 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4952 u86 86) u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1800,(R (R (R Z5480 u63 63) u86 86) u127 127),Z1800,Z1800⟩,⟨(R u109 Z2409 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3543,Z7311,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,Z7499,(R u1 Z89 1)⟩,⟨Z1165,(R Z5139 u96 96),Z1165,Z1165⟩,⟨Z1974,(R (R (R Z5662 u63 63) u96 96) u127 127),Z1974,Z1974⟩,⟨(R u60 Z2648 60),(R (R Z6716 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4296 u84 84),(R Z7722 u64 64),(R u72 Z331 72)⟩,⟨Z1413,(R Z5261 u96 96),Z1413,Z1413⟩,⟨Z2185,Z5805,Z2185,Z2185⟩,⟨Z2992,Z6858,Z2992,Z2992⟩⟩,⟨⟨Z541,(R Z4624 u103 103),Z541,Z541⟩,⟨(R u29 Z1554 29),(R Z5385 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2300 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3352,Z7101,Z3352,Z3352⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5001 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1826,(R (R Z5521 u87 87) u96 96),Z1826,Z1826⟩,⟨Z2473,Z6432,Z2473,Z2473⟩,⟨Z3615,(R (R Z7408 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,Z7546,(R u65 Z127 65)⟩,⟨Z1322,(R Z5170 u103 103),Z1322,Z1322⟩,⟨Z2035,(R (R Z5697 u63 63) u127 127),Z2035,Z2035⟩,⟨(R u120 Z2771 120),Z6770,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4385 u87 87),Z7756,(R u1 Z415 1)⟩,⟨Z1430,Z5292,Z1430,Z1430⟩,⟨Z2223,(R (R Z5856 u63 63) u127 127),Z2223,Z2223⟩,⟨(R Z3049 u124 124),(R Z6900 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z560,(R (R Z4691 u63 63) u127 127),Z560,Z560⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5426 u86 86) u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2322 109),Z6272,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,(R Z7166 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5050 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1847,(R Z5545 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3649,(R (R Z7439 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,(R (R Z7446 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5062 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,(R Z5554 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z6552,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z150,Z3879,Z7555,Z150⟩,⟨Z1332,Z5178,Z1332,Z1332⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5711 u96 96),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2803,(R (R Z6783 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z447 65),Z4435,(R Z7768 u64 64),(R u65 Z447 65)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z5306 u63 63) u127 127),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2237,Z5964,Z2237,Z2237⟩,⟨(R u60 Z3056 60),(R (R Z6936 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z568,(R (R Z4731 u63 63) u127 127),Z568,Z568⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5434 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2330 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3454,(R (R Z7192 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R (R Z7464 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z982,(R (R Z5088 u86 86) u87 87),Z982,Z982⟩,⟨Z1871,Z5592,Z1871,Z1871⟩,⟨(R u113 Z2551 113),Z6619,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4116,Z7612,(R u65 Z221 65)⟩,⟨Z1359,(R Z5216 u86 86),Z1359,Z1359⟩,⟨(R u109 Z2116 109),(R Z5738 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2880 120),Z6809,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z495,(R Z4529 u96 96),Z7797,Z495⟩,⟨(R u93 Z1486 93),(R Z5343 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2254 60),Z6024,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6987,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z600,(R Z4929 u103 103),Z600,Z600⟩,⟨Z1760,(R (R Z5458 u86 86) u96 96),Z1760,Z1760⟩,⟨(R u109 Z2362 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,(R (R Z7293 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R (R Z7484 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z1010 u24 24),(R (R (R Z5114 u63 63) u87 87) u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1956,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1956,Z1956⟩,⟨(R u113 Z2603 113),(R Z6672 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4220,Z7706,(R u72 Z288 72)⟩,⟨Z1395,Z5245,Z1395,Z1395⟩,⟨Z2166,(R (R Z5778 u63 63) u127 127),Z2166,Z2166⟩,⟨Z2952,Z6842,Z2952,Z2952⟩⟩,⟨⟨Z515,Z4593,Z7840,Z515⟩,⟨(R u29 Z1504 29),(R (R Z5368 u84 84) u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2281,(R (R Z6112 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3317,(R (R Z7080 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4964 u86 86),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1814 u103 103),(R (R (R (R Z5487 u63 63) u86 86) u103 103) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2446,Z6365,Z2446,Z2446⟩,⟨Z3570,Z7345,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,Z7516,(R u1 Z100 1)⟩,⟨Z1254,(R Z5146 u96 96),Z1254,Z1254⟩,⟨Z1983,Z5674,Z1983,Z1983⟩,⟨(R u113 Z2713 113),Z6734,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4334 u86 86),Z7735,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1419,(R Z5269 u103 103),Z1419,Z1419⟩,⟨Z2191,(R Z5821 u103 103),Z2191,Z2191⟩,⟨(R Z2998 u124 124),(R Z6868 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z546,(R (R (R Z4648 u63 63) u103 103) u127 127),Z546,Z546⟩,⟨(R u29 Z1567 29),(R (R Z5392 u84 84) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2307 45),Z6196,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3382,Z7138,Z3382,Z3382⟩⟩,⟨⟨(R Z747 u16 16),(R Z5013 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1831,(R Z5526 u87 87),Z1831,Z1831⟩,⟨(R Z2484 u80 80),Z6496,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3620,(R (R Z7416 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R (R Z7450 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z907,Z5067,Z907,Z907⟩,⟨Z1857,(R (R (R (R Z5565 u63 63) u87 87) u103 103) u127 127),Z1857,Z1857⟩,⟨(R u113 Z2521 113),(R Z6568 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z164 u8 8),Z4055,(R Z7563 u64 64),(R Z164 u8 8)⟩,⟨Z1344,(R (R Z5186 u63 63) u127 127),Z1344,Z1344⟩,⟨(R u120 Z2070 120),(R Z5719 u96 96),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2867 120),(R (R Z6787 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z465,Z4451,Z7773,Z465⟩,⟨(R u29 Z1468 29),(R (R Z5317 u84 84) u86 86),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z5988,Z2241,Z2241⟩,⟨(R u60 Z3066 60),(R (R Z6941 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z575,(R Z4907 u87 87),Z575,Z575⟩,⟨Z1733,(R Z5441 u86 86),Z1733,Z1733⟩,⟨(R u45 Z2334 45),(R (R Z6311 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R (R Z7197 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R (R Z7468 u16 16) u80 80),Z35⟩,⟨(R Z986 u84 84),(R Z5093 u86 86),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1920 u103 103),(R Z5599 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6628 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z4152,(R Z7626 u64 64),Z247⟩,⟨Z1368,(R (R Z5224 u87 87) u96 96),Z1368,Z1368⟩,⟨Z2150,(R (R (R Z5746 u63 63) u96 96) u127 127),Z2150,Z2150⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6813,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z499,(R (R (R Z4551 u63 63) u96 96) u127 127),Z7803,Z499⟩,⟨(R u93 Z1490 93),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2258 60),(R (R Z6043 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3179 u64 64),Z7014,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z607,(R (R Z4937 u84 84) u86 86),Z607,Z607⟩,⟨Z1765,(R Z5466 u86 86),Z1765,Z1765⟩,⟨Z2382,(R (R Z6336 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3512,(R (R Z7300 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z5121,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,(R (R Z5642 u63 63) u127 127),Z1962,Z1962⟩,⟨(R u113 Z2613 113),Z6692,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z314,Z4247,(R Z7711 u64 64),Z314⟩,⟨Z1406,Z5252,Z1406,Z1406⟩,⟨Z2176,(R Z5790 u103 103),Z2176,Z2176⟩,⟨Z2965,Z6849,Z2965,Z2965⟩⟩,⟨⟨Z522,Z4600,Z522,Z522⟩,⟨(R u29 Z1508 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2290,Z6140,Z2290,Z2290⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩,⟨⟨Z688,(R Z4974 u87 87),Z688,Z688⟩,⟨Z1819,(R Z5497 u86 86),Z1819,Z1819⟩,⟨(R (R Z2459 u16 16) u64 64),Z6388,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3578,(R (R Z7400 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,Z7524,(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z5158,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1989,(R Z5680 u103 103),Z1989,Z1989⟩,⟨Z2743,Z6743,Z2743,Z2743⟩⟩,⟨⟨(R u72 Z392 72),(R Z4347 u86 86),Z7742,(R u72 Z392 72)⟩,⟨(R u60 Z1423 60),Z5279,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2209,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2209,Z2209⟩,⟨(R u60 Z3009 60),(R Z6873 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z551,Z4656,Z551,Z551⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5402 u63 63) u84 84) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3412,Z7146,Z3412,Z3412⟩⟩,⟨⟨(R Z771 u80 80),(R Z5029 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1835,(R (R Z5533 u87 87) u96 96),Z1835,Z1835⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3637,(R (R Z7421 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R (R Z7454 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z933 u84 84),(R Z5075 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1862,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1862,Z1862⟩,⟨(R u49 Z2525 49),Z6580,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z172 72),Z4084,Z7586,(R u72 Z172 72)⟩,⟨Z1349,(R (R Z5197 u84 84) u96 96),Z1349,Z1349⟩,⟨(R u72 Z2074 72),(R (R Z5725 u96 96) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u120 Z2871 120),Z6793,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z476,(R (R Z4468 u63 63) u127 127),Z7778,Z476⟩,⟨(R u29 Z1473 29),(R (R Z5322 u84 84) u86 86),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2245 60),Z5996,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6948,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z585,Z4916,Z585,Z585⟩,⟨Z1737,(R Z5447 u86 86),Z1737,Z1737⟩,⟨(R u45 Z2338 45),(R (R Z6315 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3467,Z7206,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R (R Z7472 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z993,(R (R (R Z5101 u63 63) u86 86) u127 127),Z993,Z993⟩,⟨Z1937,(R Z5606 u96 96),Z1937,Z1937⟩,⟨(R u49 Z2576 49),Z6644,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,Z4164,Z7691,Z267⟩,⟨Z1380,(R Z5229 u87 87),Z1380,Z1380⟩,⟨Z2157,(R (R Z5760 u63 63) u127 127),Z2157,Z2157⟩,⟨Z2893,Z6833,Z2893,Z2893⟩⟩,⟨⟨Z503,(R Z4558 u103 103),(R Z7811 u64 64),Z503⟩,⟨(R u93 Z1495 93),(R Z5358 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2262 60),Z6064,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3183,(R (R Z7053 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z614 u80 80),(R Z4942 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1788,(R Z5474 u86 86),Z1788,Z1788⟩,⟨(R u45 Z2393 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3536,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,Z7495,(R u65 Z71 65)⟩,⟨(R Z1117 u24 24),Z5136,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1971,(R (R Z5655 u96 96) u103 103),Z1971,Z1971⟩,⟨(R u113 Z2617 113),(R Z6708 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4258 u84 84) u87 87),Z7718,(R Z322 u8 8)⟩,⟨Z1410,(R Z5258 u96 96),Z1410,Z1410⟩,⟨Z2182,Z5796,Z2182,Z2182⟩,⟨Z2989,(R Z6855 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z534,(R (R Z4619 u63 63) u127 127),Z534,Z534⟩,⟨(R u93 Z1533 93),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2294 u124 124),Z6156,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3337,Z7091,Z3337,Z3337⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4990 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1823,(R (R (R Z5508 u63 63) u86 86) u127 127),Z1823,Z1823⟩,⟨Z2467,Z6420,Z2467,Z2467⟩,⟨Z3595,(R (R Z7404 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,Z7533,(R u65 Z118 65)⟩,⟨Z1315,(R (R Z5164 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2030,Z5688,Z2030,Z2030⟩,⟨(R Z2757 u56 56),Z6756,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z406,(R (R (R Z4366 u63 63) u86 86) u127 127),(R Z7747 u64 64),Z406⟩,⟨Z1427,(R Z5285 u103 103),Z1427,Z1427⟩,⟨Z2214,(R (R Z5846 u63 63) u127 127),Z2214,Z2214⟩,⟨(R (R Z3046 u124 124) u127 127),Z6881,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4672 u63 63) u127 127),Z557,Z557⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5417 u63 63) u84 84) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2319 109),Z6252,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,Z7152,Z3424,Z3424⟩⟩,⟨⟨Z776,Z5040,Z776,Z776⟩,⟨Z1840,(R (R Z5537 u87 87) u96 96),Z1840,Z1840⟩,⟨(R u113 Z2506 113),Z6528,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3644,(R (R Z7436 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z943,(R Z5081 u84 84),Z943,Z943⟩,⟨Z1867,(R Z5579 u87 87),Z1867,Z1867⟩,⟨(R u49 Z2530 49),Z6608,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z185 72),Z4095,Z7606,(R u72 Z185 72)⟩,⟨Z1355,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R (R (R (R Z5731 u63 63) u96 96) u103 103) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6801,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z488,(R (R Z4511 u63 63) u127 127),Z7784,Z488⟩,⟨(R u29 Z1479 29),(R (R Z5335 u84 84) u87 87),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2249,Z6008,Z2249,Z2249⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6970 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4923 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1753,(R (R (R Z5453 u63 63) u86 86) u127 127),Z1753,Z1753⟩,⟨(R u109 Z2358 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3493,Z7249,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R (R Z7476 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1003,(R Z5108 u87 87),Z1003,Z1003⟩,⟨Z1946,(R (R Z5616 u63 63) u127 127),Z1946,Z1946⟩,⟨(R u49 Z2588 49),Z6656,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4187 u63 63) u127 127),Z7697,(R u72 Z277 72)⟩,⟨Z1385,(R Z5236 u96 96),Z1385,Z1385⟩,⟨Z2161,(R (R (R Z5767 u63 63) u103 103) u127 127),Z2161,Z2161⟩,⟨Z2942,(R Z6838 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z509,(R (R Z4587 u63 63) u127 127),Z7821,Z509⟩,⟨Z1500,(R (R Z5364 u84 84) u96 96),Z1500,Z1500⟩,⟨Z2273,Z6080,Z2273,Z2273⟩,⟨Z3208,(R (R Z7073 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4953 u86 86),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1801,(R (R Z5481 u86 86) u103 103),Z1801,Z1801⟩,⟨(R u109 Z2412 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3563,Z7314,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R Z7500 u64 64),(R u1 Z90 1)⟩,⟨Z1167,(R (R Z5140 u96 96) u103 103),Z1167,Z1167⟩,⟨Z1975,Z5663,Z1975,Z1975⟩,⟨(R Z2651 u56 56),Z6720,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4307 u84 84),Z7730,(R (R Z352 u87 87) u103 103)⟩,⟨Z1414,(R Z5262 u96 96),Z1414,Z1414⟩,⟨Z2186,(R (R Z5806 u63 63) u127 127),Z2186,Z2186⟩,⟨(R Z2993 u124 124),Z6860,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z542,(R Z4628 u103 103),Z542,Z542⟩,⟨(R u29 Z1555 29),(R Z5388 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2301 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,Z7118,Z3357,Z3357⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5004 u96 96) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1827,(R Z5522 u87 87),Z1827,Z1827⟩,⟨Z2475,Z6436,Z2475,Z2475⟩,⟨Z3616,(R (R Z7409 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,Z7550,(R u65 Z128 65)⟩,⟨Z1323,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1323,Z1323⟩,⟨Z2041,(R (R Z5701 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u120 Z2772 120),Z6771,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z429,(R (R Z4390 u87 87) u103 103),Z7757,Z429⟩,⟨(R u60 Z1431 60),Z5296,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2224,(R (R Z5862 u63 63) u127 127),Z2224,Z2224⟩,⟨(R (R Z3050 u124 124) u127 127),Z6918,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z562,(R (R Z4692 u63 63) u127 127),Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5430 u63 63) u86 86) u87 87) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2323 109),Z6280,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,(R Z7169 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5056 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1848,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2511 113),Z6538,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3651,(R (R Z7442 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R (R Z7447 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z883,Z5064,Z883,Z883⟩,⟨Z1854,(R Z5557 u87 87),Z1854,Z1854⟩,⟨(R u113 Z2516 113),Z6556,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z161,Z3881,Z7557,Z161⟩,⟨Z1333,Z5181,Z1333,Z1333⟩,⟨Z2067,(R Z5715 u96 96),Z2067,Z2067⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z6784 u16 16) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z455,Z4443,Z7769,Z455⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5312 u63 63) u127 127),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2238,Z5968,Z2238,Z2238⟩,⟨(R u60 Z3060 60),(R (R Z6937 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z569,(R (R Z4732 u63 63) u127 127),Z569,Z569⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5435 u86 86) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2331 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,(R (R Z7194 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R (R Z7465 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5089 u86 86),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u45 Z1873 45),Z5593,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2552 113),Z6620,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4119 u63 63) u127 127),Z7618,(R u65 Z227 65)⟩,⟨Z1360,(R Z5217 u86 86),Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R Z5741 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6810,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z496,(R Z4531 u96 96),Z7798,Z496⟩,⟨(R u93 Z1487 93),(R Z5345 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2255,(R Z6028 u64 64),Z2255,Z2255⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6991 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z601,Z4930,Z601,Z601⟩,⟨Z1761,(R (R Z5459 u86 86) u96 96),Z1761,Z1761⟩,⟨(R u109 Z2363 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3505,(R (R Z7296 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R Z1011 u24 24),(R Z5116 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1957,Z5636,Z1957,Z1957⟩,⟨(R u113 Z2604 113),Z6676,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,(R Z4224 u103 103),Z7707,Z291⟩,⟨Z1396,(R (R Z5246 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2171,(R (R Z5782 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u60 Z2958 60),Z6845,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z518,Z4595,(R Z7845 u64 64),Z518⟩,⟨(R u29 Z1505 29),(R (R Z5371 u84 84) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2283,Z6120,Z2283,Z2283⟩,⟨Z3318,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4965 u63 63) u86 86) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1815,(R Z5488 u86 86),Z1815,Z1815⟩,⟨(R Z2456 u64 64),Z6366,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3572,Z7372,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,Z7520,(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5147 u63 63) u96 96) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1984,Z5675,Z1984,Z1984⟩,⟨(R u113 Z2720 113),Z6735,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4336 u86 86),Z7738,(R u72 Z386 72)⟩,⟨(R u60 Z1420 60),Z5275,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2197,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2197,Z2197⟩,⟨Z2999,Z6869,Z2999,Z2999⟩⟩,⟨⟨Z547,Z4651,Z547,Z547⟩,⟨(R u93 Z1591 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2308 45),Z6204,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3384,Z7139,Z3384,Z3384⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5020 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1832,(R Z5527 u87 87),Z1832,Z1832⟩,⟨(R Z2485 u80 80),Z6500,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3632,(R (R Z7417 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R (R Z7451 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z5071,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1858,(R Z5566 u87 87),Z1858,Z1858⟩,⟨Z2522,Z6570,Z2522,Z2522⟩⟩,⟨⟨Z165,(R Z4063 u86 86),(R Z7565 u64 64),Z165⟩,⟨Z1345,(R (R Z5192 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u72 Z2071 72),(R Z5720 u96 96),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u120 Z2868 120),(R (R Z6788 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z471,Z4463,Z7774,Z471⟩,⟨(R u29 Z1469 29),(R (R (R Z5319 u84 84) u86 86) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨(R u60 Z3067 60),(R (R Z6942 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z579,Z4908,Z579,Z579⟩,⟨Z1734,(R (R (R Z5442 u63 63) u86 86) u127 127),Z1734,Z1734⟩,⟨(R u45 Z2335 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,(R (R Z7199 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R (R Z7469 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z988 u87 87),(R (R Z5094 u86 86) u103 103),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1924,(R (R Z5600 u96 96) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2556 113),Z6632,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z255,Z4155,(R Z7629 u64 64),Z255⟩,⟨Z1369,(R Z5226 u87 87),Z1369,Z1369⟩,⟨Z2151,(R (R (R Z5752 u63 63) u96 96) u127 127),Z2151,Z2151⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6815,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z500,(R (R (R Z4552 u63 63) u96 96) u127 127),Z7805,Z500⟩,⟨(R u93 Z1491 93),(R (R Z5352 u84 84) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2259 60),(R (R Z6044 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3180 u64 64),(R Z7015 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z611,(R Z4939 u84 84),Z611,Z611⟩,⟨Z1770,(R Z5471 u86 86),Z1770,Z1770⟩,⟨(R u45 Z2383 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3528,(R (R Z7301 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,Z7490,(R u65 Z68 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5126 u63 63) u127 127),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1963,(R (R Z5646 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u113 Z2614 113),Z6696,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z317,Z4248,Z7712,Z317⟩,⟨Z1407,Z5253,Z1407,Z1407⟩,⟨Z2177,(R Z5791 u103 103),Z2177,Z2177⟩,⟨Z2978,Z6850,Z2978,Z2978⟩⟩,⟨⟨Z524,Z4603,Z524,Z524⟩,⟨(R u29 Z1509 29),(R Z5375 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2291 u124 124),Z6148,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3327,Z7088,Z3327,Z3327⟩⟩,⟨⟨Z689,(R (R (R Z4978 u63 63) u87 87) u127 127),Z689,Z689⟩,⟨Z1820,(R (R (R Z5498 u63 63) u86 86) u127 127),Z1820,Z1820⟩,⟨(R (R Z2460 u16 16) u64 64),Z6392,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3579,(R (R Z7401 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,Z7525,(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),Z5159,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1996,(R Z5682 u103 103),Z1996,Z1996⟩,⟨Z2752,(R (R Z6749 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4351 u86 86),Z7743,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1424,Z5280,Z1424,Z1424⟩,⟨Z2210,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2210,Z2210⟩,⟨(R Z3025 u63 63),Z6874,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z554,Z4667,Z554,Z554⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5407 u63 63) u84 84) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2315 109),(R Z6232 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,Z7147,Z3413,Z3413⟩⟩,⟨⟨(R Z772 u80 80),(R Z5030 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1836,(R (R (R Z5534 u87 87) u96 96) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2497 49),Z6516,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3639,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R (R Z7455 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z934 u86 86),(R Z5076 u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1864,(R Z5572 u87 87),Z1864,Z1864⟩,⟨(R u49 Z2526 49),Z6588,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z174 72),Z4087,(R Z7587 u64 64),(R u72 Z174 72)⟩,⟨Z1351,(R Z5199 u84 84),Z1351,Z1351⟩,⟨(R u120 (R u72 Z2075 72) 120),(R (R Z5726 u96 96) u103 103),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u120 Z2872 120),Z6795,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z478,(R Z4469 u96 96),Z7779,Z478⟩,⟨(R u29 Z1475 29),(R (R (R (R Z5326 u63 63) u84 84) u86 86) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2246,Z5998,Z2246,Z2246⟩,⟨(R (R u60 Z3074 60) u64 64),Z6950,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4919,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1749,(R Z5448 u86 86),Z1749,Z1749⟩,⟨(R u45 Z2339 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3488,Z7240,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z997,(R Z5103 u87 87),Z997,Z997⟩,⟨Z1940,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1940,Z1940⟩,⟨(R u49 Z2578 49),Z6647,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z269 u8 8),Z4167,Z7692,(R Z269 u8 8)⟩,⟨Z1382,(R Z5230 u87 87),Z1382,Z1382⟩,⟨Z2158,(R Z5761 u103 103),Z2158,Z2158⟩,⟨(R u49 Z2895 49),Z6834,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,(R Z4560 u103 103),(R Z7814 u64 64),Z504⟩,⟨(R u93 Z1497 93),(R Z5361 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2269,Z6072,Z2269,Z2269⟩,⟨Z3195,Z7054,Z3195,Z3195⟩⟩,⟨⟨Z615,(R Z4947 u84 84),Z615,Z615⟩,⟨Z1789,(R Z5475 u86 86),Z1789,Z1789⟩,⟨(R u45 Z2395 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3538,Z7307,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z87,Z3799,Z7496,Z87⟩,⟨(R Z1119 u24 24),(R (R Z5137 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1972,(R Z5658 u96 96),Z1972,Z1972⟩,⟨Z2628,(R Z6711 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z323 u8 8),(R Z4275 u84 84),Z7720,(R Z323 u8 8)⟩,⟨Z1411,(R Z5259 u96 96),Z1411,Z1411⟩,⟨Z2183,Z5800,Z2183,Z2183⟩,⟨Z2990,Z6856,Z2990,Z2990⟩⟩,⟨⟨Z536,(R (R Z4620 u63 63) u127 127),Z536,Z536⟩,⟨(R u93 Z1536 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2297 45),Z6160,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z7093,Z3339,Z3339⟩⟩,⟨⟨Z696,(R Z4991 u96 96),Z696,Z696⟩,⟨Z1824,(R (R Z5510 u87 87) u96 96),Z1824,Z1824⟩,⟨Z2469,Z6424,Z2469,Z2469⟩,⟨Z3613,(R (R Z7405 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,Z7537,(R u65 Z125 65)⟩,⟨Z1316,(R Z5165 u103 103),Z1316,Z1316⟩,⟨Z2031,(R (R Z5692 u63 63) u127 127),Z2031,Z2031⟩,⟨(R u120 Z2762 120),Z6758,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4367 u63 63) u86 86) u127 127),Z7748,(R u1 Z408 1)⟩,⟨(R u60 Z1428 60),(R Z5290 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2217,(R (R Z5852 u63 63) u127 127),Z2217,Z2217⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6886 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z558,Z4676,Z558,Z558⟩,⟨Z1659,(R (R (R Z5420 u86 86) u87 87) u96 96),Z1659,Z1659⟩,⟨(R u109 Z2320 109),Z6256,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,Z7154,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5041 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1845,(R (R Z5540 u87 87) u96 96),Z1845,Z1845⟩,⟨(R u113 Z2507 113),(R Z6532 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3645,(R (R Z7437 u16 16) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R (R Z7461 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z959,(R Z5083 u84 84),Z959,Z959⟩,⟨Z1868,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1868,Z1868⟩,⟨(R u49 Z2531 49),Z6612,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4096,Z7607,(R Z191 u84 84)⟩,⟨Z1356,(R Z5209 u86 86),Z1356,Z1356⟩,⟨(R u45 Z2096 45),(R Z5732 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6803,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z489,(R (R Z4512 u63 63) u127 127),Z7785,Z489⟩,⟨(R u29 Z1483 29),(R (R (R (R Z5339 u63 63) u84 84) u87 87) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2250 60),Z6012,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6982,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z593,Z4924,Z593,Z593⟩,⟨Z1755,(R (R Z5455 u86 86) u96 96),Z1755,Z1755⟩,⟨(R u109 Z2359 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3495,Z7251,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R (R Z7477 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1004,(R Z5109 u87 87),Z1004,Z1004⟩,⟨Z1948,Z5618,Z1948,Z1948⟩,⟨(R u49 Z2589 49),Z6660,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z282,(R (R Z4188 u63 63) u127 127),Z7701,Z282⟩,⟨Z1388,Z5238,Z1388,Z1388⟩,⟨Z2162,Z5768,Z2162,Z2162⟩,⟨Z2946,Z6839,Z2946,Z2946⟩⟩,⟨⟨Z510,(R (R Z4588 u63 63) u127 127),Z7830,Z510⟩,⟨(R u29 Z1501 29),(R (R (R Z5365 u84 84) u96 96) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2275,Z6084,Z2275,Z2275⟩,⟨Z3209,(R (R Z7074 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4955 u86 86) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1811,(R (R Z5482 u86 86) u103 103),Z1811,Z1811⟩,⟨(R u109 Z2421 109),Z6352,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3564,Z7315,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,Z7512,(R u1 Z91 1)⟩,⟨(R Z1169 u24 24),(R Z5141 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1976,(R Z5664 u103 103),Z1976,Z1976⟩,⟨(R u120 Z2660 120),Z6722,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4310 u63 63) u84 84) u127 127),(R Z7732 u64 64),(R u72 Z380 72)⟩,⟨Z1415,(R Z5263 u96 96),Z1415,Z1415⟩,⟨Z2187,(R (R Z5810 u63 63) u127 127),Z2187,Z2187⟩,⟨(R Z2994 u124 124),Z6861,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z543,(R Z4631 u103 103),Z543,Z543⟩,⟨(R u29 Z1556 29),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2302 45),Z6180,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3359,Z7119,Z3359,Z3359⟩⟩,⟨⟨(R Z721 u80 80),(R Z5005 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1828,(R Z5523 u87 87),Z1828,Z1828⟩,⟨Z2478,Z6440,Z2478,Z2478⟩,⟨Z3617,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,Z7552,(R u65 Z129 65)⟩,⟨Z1327,Z5172,Z1327,Z1327⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5707 u63 63) u127 127),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2774 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4403 u87 87),Z7760,(R u65 Z434 65)⟩,⟨(R u60 Z1432 60),(R (R Z5297 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2225,(R (R Z5868 u63 63) u127 127),Z2225,Z2225⟩,⟨(R Z3051 u127 127),Z6924,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z564,Z4703,Z564,Z564⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5431 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2325 109),(R (R Z6295 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,Z7180,Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5058 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R (R Z5551 u87 87) u103 103),Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z6540,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3656,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R (R Z7448 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z894,(R Z5065 u103 103),Z894,Z894⟩,⟨Z1855,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1855,Z1855⟩,⟨(R u113 Z2517 113),Z6560,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3938,(R Z7560 u64 64),(R Z162 u8 8)⟩,⟨Z1342,(R (R Z5182 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u120 Z2068 120),(R (R (R Z5716 u63 63) u96 96) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2810 u56 56),(R (R Z6785 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z459,Z4444,Z7770,Z459⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z5313 u84 84) u86 86) u87 87),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2239,(R (R Z5972 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u60 Z3061 60),(R (R Z6938 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z573,Z4904,Z573,Z573⟩,⟨Z1712,(R Z5436 u86 86),Z1712,Z1712⟩,⟨(R u45 Z2332 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3456,(R (R Z7195 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R (R Z7466 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5090 u86 86),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u109 Z1905 109),(R (R Z5597 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2553 113),Z6623,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4120 u63 63) u127 127),Z7620,(R u65 Z233 65)⟩,⟨Z1362,(R Z5220 u86 86),Z1362,Z1362⟩,⟨Z2133,(R (R (R Z5742 u63 63) u96 96) u127 127),Z2133,Z2133⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6811,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z497,(R Z4535 u96 96),Z7801,Z497⟩,⟨(R u93 Z1488 93),(R Z5346 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2256 60),Z6032,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3158,Z7001,Z3158,Z3158⟩⟩,⟨⟨Z605,Z4931,Z605,Z605⟩,⟨Z1762,(R (R Z5462 u86 86) u96 96),Z1762,Z1762⟩,⟨(R u109 Z2364 109),(R (R Z6331 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3506,(R (R Z7298 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R (R Z7486 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z1014 u24 24),Z5118,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1960,(R (R Z5637 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u113 Z2605 113),Z6680,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4227,Z7708,(R Z298 u86 86)⟩,⟨Z1400,(R Z5247 u96 96),Z1400,Z1400⟩,⟨Z2174,(R (R Z5788 u63 63) u127 127),Z2174,Z2174⟩,⟨(R u60 Z2959 60),(R Z6847 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z519,Z4596,Z519,Z519⟩,⟨(R u29 Z1506 29),(R (R (R (R Z5372 u63 63) u84 84) u96 96) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2286,Z6132,Z2286,Z2286⟩,⟨Z3319,Z7082,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4968 u87 87) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1817 u103 103),(R Z5492 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2457 u16 16),Z6367,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3574,Z7374,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3856,(R Z7521 u64 64),(R u1 Z102 1)⟩,⟨(R u29 Z1261 29),(R (R Z5156 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1986,Z5678,Z1986,Z1986⟩,⟨(R u113 Z2726 113),Z6737,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4338 u86 86) u103 103),(R Z7740 u64 64),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1421,(R (R Z5276 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2198,(R Z5826 u103 103),Z2198,Z2198⟩,⟨(R u60 Z3002 60),Z6871,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z548,Z4652,Z548,Z548⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u45 Z2312 45),Z6212,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3385,(R Z7144 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z750,Z5027,Z750,Z750⟩,⟨Z1833,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1833,Z1833⟩,⟨(R Z2486 u80 80),Z6504,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3633,(R (R Z7418 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z16 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R Z5072 u63 63) u127 127),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1859,(R Z5567 u87 87),Z1859,Z1859⟩,⟨(R u49 Z2523 49),Z6572,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z166 u8 8),Z4071,Z7580,(R Z166 u8 8)⟩,⟨Z1347,(R (R Z5193 u84 84) u86 86),Z1347,Z1347⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z5723 u96 96),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u120 Z2869 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z472,Z4464,(R Z7775 u64 64),Z472⟩,⟨(R u29 Z1471 29),(R (R Z5320 u84 84) u86 86),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2243,Z5992,Z2243,Z2243⟩,⟨(R u60 Z3068 60),(R (R Z6944 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z580,(R Z4910 u96 96),Z580,Z580⟩,⟨Z1735,(R (R Z5443 u86 86) u96 96),Z1735,Z1735⟩,⟨(R u45 Z2336 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3463,(R (R Z7200 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R (R Z7470 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z991,(R Z5095 u86 86),Z991,Z991⟩,⟨Z1930,(R Z5601 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2557 113),Z6636,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z256,Z4156,(R Z7632 u64 64),Z256⟩,⟨Z1370,(R (R Z5227 u87 87) u103 103),Z1370,Z1370⟩,⟨Z2152,(R Z5753 u103 103),Z2152,Z2152⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6817 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z501,Z4556,Z7806,Z501⟩,⟨(R u93 Z1492 93),(R Z5353 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2260,Z6052,Z2260,Z2260⟩,⟨(R Z3181 u64 64),Z7025,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4940 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1783,(R (R (R Z5472 u63 63) u86 86) u127 127),Z1783,Z1783⟩,⟨(R u45 Z2384 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3531,(R (R Z7302 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,Z7492,(R u65 Z69 65)⟩,⟨Z1114,(R Z5127 u96 96),Z1114,Z1114⟩,⟨Z1967,(R (R Z5652 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u113 Z2615 113),(R Z6700 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z320,(R (R Z4251 u63 63) u127 127),Z7715,Z320⟩,⟨Z1408,Z5256,Z1408,Z1408⟩,⟨Z2178,(R Z5794 u103 103),Z2178,Z2178⟩,⟨Z2979,Z6851,Z2979,Z2979⟩⟩,⟨⟨Z525,Z4604,Z525,Z525⟩,⟨(R u29 Z1510 29),(R Z5376 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2292 u124 124),Z6152,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3333,Z7089,Z3333,Z3333⟩⟩,⟨⟨(R Z692 u16 16),(R Z4980 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1821,(R Z5501 u86 86),Z1821,Z1821⟩,⟨(R (R Z2461 u16 16) u64 64),Z6408,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3589,(R (R Z7402 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,Z7529,(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),Z5160,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1998,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1998,Z1998⟩,⟨Z2754,Z6754,Z2754,Z2754⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4361 u86 86),Z7745,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1425,Z5283,Z1425,Z1425⟩,⟨Z2211,Z5841,Z2211,Z2211⟩,⟨Z3041,(R Z6877 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z555,Z4668,Z555,Z555⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5410 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2316 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,Z7149,Z3417,Z3417⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1837,(R (R Z5535 u87 87) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2502 49),Z6520,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3641,(R (R Z7434 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R (R Z7457 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z936,(R (R Z5077 u84 84) u96 96),Z936,Z936⟩,⟨Z1865,(R Z5575 u87 87),Z1865,Z1865⟩,⟨(R u49 Z2528 49),(R Z6600 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z178 72),Z4088,Z7594,(R u72 Z178 72)⟩,⟨Z1353,(R (R Z5200 u84 84) u103 103),Z1353,Z1353⟩,⟨(R u120 (R u72 Z2076 72) 120),(R (R Z5727 u96 96) u103 103),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6799,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z483,Z4491,(R Z7781 u64 64),Z483⟩,⟨(R u29 Z1476 29),(R (R (R Z5329 u84 84) u87 87) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2247,Z6000,Z2247,Z2247⟩,⟨(R (R u60 Z3075 60) u64 64),Z6957,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4920 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1750,(R Z5449 u86 86),Z1750,Z1750⟩,⟨(R u109 Z2356 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,Z7245,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R (R Z7474 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z998,(R (R Z5104 u87 87) u96 96),Z998,Z998⟩,⟨Z1943,(R Z5609 u103 103),Z1943,Z1943⟩,⟨(R u49 Z2579 49),Z6648,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4168,Z7695,(R Z270 u8 8)⟩,⟨Z1383,(R Z5233 u87 87),Z1383,Z1383⟩,⟨Z2159,(R Z5762 u103 103),Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z6835,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z507,Z4567,(R Z7817 u64 64),Z507⟩,⟨(R u93 Z1498 93),(R (R (R Z5362 u63 63) u84 84) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2270,Z6074,Z2270,Z2270⟩,⟨Z3205,(R (R Z7068 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4951 u63 63) u84 84) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1799,(R Z5479 u86 86),Z1799,Z1799⟩,⟨(R u45 Z2397 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3542,Z7310,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z7498,Z88⟩,⟨Z1160,(R Z5138 u96 96),Z1160,Z1160⟩,⟨Z1973,(R Z5661 u96 96),Z1973,Z1973⟩,⟨(R u60 Z2637 60),(R Z6712 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4288 u84 84),Z7721,(R u72 Z328 72)⟩,⟨Z1412,(R (R Z5260 u96 96) u103 103),Z1412,Z1412⟩,⟨Z2184,(R (R Z5801 u63 63) u127 127),Z2184,Z2184⟩,⟨Z2991,Z6857,Z2991,Z2991⟩⟩,⟨⟨Z539,(R Z4621 u103 103),Z539,Z539⟩,⟨Z1553,(R Z5383 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2298 45),(R Z6168 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R Z7094 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z718 u80 80),Z4997,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1825,(R (R (R Z5520 u63 63) u87 87) u127 127),Z1825,Z1825⟩,⟨Z2472,Z6428,Z2472,Z2472⟩,⟨Z3614,(R (R Z7407 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R Z7538 u64 64),(R u65 Z126 65)⟩,⟨Z1321,(R Z5166 u103 103),Z1321,Z1321⟩,⟨Z2032,Z5696,Z2032,Z2032⟩,⟨(R u120 Z2763 120),Z6766,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4368 u63 63) u86 86) u127 127),(R Z7753 u64 64),(R u1 Z414 1)⟩,⟨(R u60 Z1429 60),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2220,Z5855,Z2220,Z2220⟩,⟨(R (R Z3048 u124 124) u127 127),Z6887,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z559,Z4688,Z559,Z559⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5424 u86 86) u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2321 109),Z6264,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3428,Z7158,Z3428,Z3428⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5046 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1846,(R (R (R (R Z5541 u63 63) u87 87) u96 96) u127 127),Z1846,Z1846⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3647,(R (R Z7438 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R (R Z7462 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z960,(R Z5086 u84 84),Z960,Z960⟩,⟨Z1869,(R (R (R Z5586 u63 63) u87 87) u127 127),Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z6616,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z4099,Z7609,Z194⟩,⟨Z1357,(R (R Z5211 u86 86) u96 96),Z1357,Z1357⟩,⟨(R u109 Z2110 109),(R Z5736 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2877 120),(R Z6805 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z491,(R (R Z4521 u96 96) u103 103),(R Z7793 u64 64),Z491⟩,⟨(R u93 Z1484 93),(R (R Z5341 u84 84) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2252 60),Z6016,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6984,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z595,(R Z4926 u96 96),Z595,Z595⟩,⟨Z1756,(R (R (R Z5456 u86 86) u96 96) u103 103),Z1756,Z1756⟩,⟨(R u109 Z2360 109),(R (R Z6323 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3498,Z7257,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z1005,(R Z5110 u87 87),Z1005,Z1005⟩,⟨Z1949,Z5623,Z1949,Z1949⟩,⟨(R u49 Z2590 49),Z6664,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4203,Z7703,(R u72 Z284 72)⟩,⟨Z1391,(R Z5239 u103 103),Z1391,Z1391⟩,⟨Z2164,Z5772,Z2164,Z2164⟩,⟨(R u60 Z2947 60),Z6840,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z511,(R Z4589 u103 103),(R Z7832 u64 64),Z511⟩,⟨(R u29 Z1502 29),(R (R Z5366 u84 84) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2277,Z6092,Z2277,Z2277⟩,⟨(R u120 Z3304 120),(R (R Z7076 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4958 u86 86) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1812 u103 103),(R (R Z5483 u86 86) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6359,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3566,Z7316,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,Z7513,(R u1 Z92 1)⟩,⟨(R Z1170 u24 24),(R Z5142 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1978,(R (R Z5671 u63 63) u127 127),Z1978,Z1978⟩,⟨(R (R Z2678 u84 84) u124 124),Z6725,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4314 u86 86) u87 87),Z7733,(R u88 (R u72 Z382 72) 88)⟩,⟨(R u60 Z1417 60),(R Z5266 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2188,(R (R Z5816 u63 63) u127 127),Z2188,Z2188⟩,⟨(R Z2995 u124 124),(R Z6862 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z544,(R Z4644 u103 103),Z544,Z544⟩,⟨(R u29 Z1564 29),(R (R Z5390 u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2303 45),Z6184,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3373,Z7134,Z3373,Z3373⟩⟩,⟨⟨Z722,(R Z5007 u96 96),Z722,Z722⟩,⟨Z1829,(R (R Z5524 u87 87) u103 103),Z1829,Z1829⟩,⟨Z2482,Z6444,Z2482,Z2482⟩,⟨Z3618,(R (R Z7412 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,Z7553,(R u65 Z130 65)⟩,⟨Z1329,Z5176,Z1329,Z1329⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z5709 u96 96) u103 103),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R Z2785 u86 86),(R (R Z6780 u16 16) u80 80),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4419 u63 63) u87 87) u127 127),Z7763,(R u65 Z440 65)⟩,⟨(R u60 Z1433 60),Z5301,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2235,Z5956,Z2235,Z2235⟩,⟨(R u60 Z3054 60),(R (R Z6932 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z565,(R (R Z4707 u63 63) u127 127),Z565,Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5432 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2328 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3451,(R (R Z7188 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5059 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,(R Z5552 u87 87),Z1851,Z1851⟩,⟨(R u113 Z2513 113),Z6544,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3671,(R (R Z7444 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30188 ok30188)
