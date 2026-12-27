import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s25857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 86440483642843358226989070) (lf 7896161305839299887120) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8389107741) (lf 85221681266702) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 1098959680724140052) (lf 1990819) (lf 1990819))) (node (node (lf 1122313) (lf 94568939978796) (lf 1122313) (lf 1122313)) (node (lf 10920724715757726105608) (lf 117657945636950) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13356277897) (lf 1062939682415673380) (lf 13356277897) (lf 13356277897)) (node (lf 17114718383) (lf 7231952429390097743908) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222791) (lf 112163272884264) (lf 11745222791) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 117655261069352) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307415701) (lf 108862053679174) (lf 119311307415701) (lf 119311307415701)) (lf 2089087)) (node (node (lf 7822230220957683957892) (lf 117658683932758) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 123153624727648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956932425629850) (lf 9002803816279254106120) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473693))) (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 53328528777233) (lf 85772108529692) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819292319) (lf 972862741596012564) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 6789194535126662774806) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 10939990140) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 8264925057125391384604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 1071947981182058534) (lf 44535388921925) (lf 44535388921925)) (node (lf 16309182643) (lf 9076680879959936892964) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 918828892922937388) (lf 44531361882121) (lf 44531361882121)) (node (lf 91882494582086001678942224) (lf 1008900882853265452) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65426780905495) (lf 138004547862608) (lf 65426780905495) (lf 65426780905495)) (lf 8523620417)) (node (node (lf 118207768879239) (lf 139651063988348) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 891797947497889800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 7305649320498383061004) (lf 6510338135) (lf 6510338135)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 864785696656195628) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115490054320) (lf 85222218137622) (lf 106115490054320) (lf 106115490054320)) (node (lf 16040911047) (lf 828753594659684384) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136398098436) (lf 954870333855924252) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 810734801861902366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1062946279485440048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 1071984265669754916) (lf 8523800631) (lf 8523800631))) (node (node (lf 96766755192972) (lf 1144009973803499566) (lf 96766755192972) (lf 96766755192972)) (node (lf 16308936883) (lf 1008905280899776564) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 138004683096174) (lf 53332287348821) (lf 53332287348821)) (lf 3293443)) (node (node (lf 119307280507017) (lf 6346382602065745772560) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565532897460) (lf 85221546655756) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332689952801) (lf 6051207674188580175886) (lf 53332689952801) (lf 53332689952801)) (lf 3309873))) (node (node (node (lf 2617368583) (lf 783715955024183312) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 100065759592502) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369609413) (lf 15570526240) (lf 15369609413) (lf 15369609413)) (node (lf 62129722466349) (lf 747687703466000420) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980976582788) (lf 878307491057238046) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91277957943850287122169870) (lf 1008905279020367912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756624) (lf 1130534360702631992) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 974937) (lf 9076861030542101807152) (lf 974937) (lf 974937))) (node (node (lf 10182836931262867980292) (lf 1008911880586788928) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702591025331) (lf 8265096220299510841420) (lf 134702591025331) (lf 134702591025331)) (node (lf 1007699) (lf 630578716770140168) (lf 1007699) (lf 1007699)) (lf 3211535)) (node (node (lf 1269899) (lf 1008885487810969616) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 138004279689228) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 8781388847497343172622) (lf 843843) (lf 843843)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 855771350710796430) (lf 9371909838938003128336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 1071941932995690510) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 6493992586751244533782) (lf 7315693637) (lf 7315693637))) (node (node (lf 1188959098322862084) (lf 105564056256576) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3154485291) (lf 1144037460855996512) (lf 3154485291) (lf 3154485291)) (node (lf 15638143173) (lf 792724804284579878) (lf 15638143173) (lf 15638143173)) (node (lf 62129856946225) (lf 1044936279626022948) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9346855575561) (lf 117660831105064) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 123153624596520) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 138004280164422) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1148555360443547838)) (node (node (lf 47832446984211) (lf 123158389456992) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407757334) (lf 129752774959212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 666609716033650700) (lf 8389369941) (lf 8389369941)) (lf 3408159))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756950164884652048) (lf 864778000074801182) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 17114325151) (lf 1130533258775068692) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 792723697592205344) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 139648178307139) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 9371810766343270563868) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1107976778201088038) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566549) (lf 9076689887159191650340) (lf 8389566549) (lf 8389566549))) (node (node (lf 26940249612297) (lf 107213927350316) (lf 26940249612297) (lf 26940249612297)) (node (lf 106114751783057) (lf 8265006131814288850990) (lf 106114751783057) (lf 106114751783057)) (node (lf 135804250415315) (lf 135250333057104) (lf 135804250415315) (lf 135804250415315)) (lf 8389533793)) (node (node (lf 118208171532423) (lf 774702708455473168) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 972862740790706184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523603999) (lf 8707601870102859120652) (lf 8523603999) (lf 8523603999)) (lf 3375401))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 94568201551916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 1071941933532561430) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 127555160375328) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835723) (lf 89620667564060) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 963857189998084126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528134) (lf 1098975076504469552) (lf 130856783528134) (lf 130856783528134)) (node (lf 69826975031351) (lf 9076897052742051069988) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675923) (lf 1008905283517022260) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 963870384137617462) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054346977364) (lf 138005219967094) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3514795)) (node (node (lf 119309428007061) (lf 711647908646338576) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532881048) (lf 1130494775330652172) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510223393) (lf 828740400520101902) (lf 6510223393) (lf 6510223393)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 918841536031588368) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 1008911879848591424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 138004682096672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307833233580) (lf 8781397866791225835556) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 25839664226311) (lf 107212987826206) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318524510351) (lf 1008906378532012072) (lf 97318524510351) (lf 97318524510351)) (node (lf 16309215443) (lf 107762542051396) (lf 16309215443) (lf 16309215443)) (node (lf 958521) (lf 1108015258624950352) (lf 958521) (lf 958521))) (node (node (lf 86321931657363) (lf 105564056027200) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 963882478765523020) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 828737101985218568) (lf 1810635) (lf 1810635)) (lf 3375377)) (node (node (lf 85837127663781805736280076) (lf 7822194185559232315408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1466523) (lf 1130534357749841932) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 6051207677487115059220) (lf 1925349) (lf 1925349)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 711654513232298012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 738675560972320788) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 738672807629848598) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188972292932182020) (lf 116559172534356) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 8633859947400709554314) (lf 711654505716105244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557845958852) (lf 891803996086911014) (lf 127557845958852) (lf 127557845958852)) (node (lf 7584194641) (lf 9076626836764408348708) (lf 7584194641) (lf 7584194641))) (node (node (lf 18143082831881) (lf 10939760680) (lf 18143082831881) (lf 18143082831881)) (node (lf 26941189333009) (lf 8264952087519248678956) (lf 26941189333009) (lf 26941189333009)) (node (lf 9003002017000365523092) (lf 1130534361642156102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523849841)) (node (node (lf 10256777044238822162438) (lf 1144037461594194016) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669491) (lf 698140414741495816) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369885) (lf 828739301008474124) (lf 8389369885) (lf 8389369885)) (lf 3211553))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 86871620157470) (lf 319523) (lf 319523)) (node (lf 4362543137) (lf 1107970730417373204) (lf 4362543137) (lf 4362543137)) (node (lf 7986798663) (lf 90165322481696) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 89620666974236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 1008892085954936860) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 1130511270421233712) (lf 112713566560397) (lf 112713566560397)) (node (lf 134706416615636) (lf 1071946878650286116) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 82209907429036952849072140) (lf 1144021519279570988) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 97318457409680) (lf 963865986091106350) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804116066455) (lf 1062968269717995608) (lf 135804116066455) (lf 135804116066455)) (lf 925761)) (node (node (lf 7896026205551489900690) (lf 954846693550620688) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543159) (lf 1130533257969762312) (lf 4362543159) (lf 4362543159)) (node (lf 15101321375) (lf 1044926382410612748) (lf 15101321375) (lf 15101321375)) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 95667713081390) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 137999849668640) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 15569911840) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 107212853706780) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060967) (lf 783720896249823272) (lf 61026184060967) (lf 61026184060967)) (node (lf 130856783495310) (lf 101165472284728) (lf 130856783495310) (lf 130856783495310)) (node (lf 140204310192311) (lf 9076590809066900946982) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12013707411) (lf 963870386754863158) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 100063880544310) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272279) (lf 1130537662727225452) (lf 15101272279) (lf 15101272279)) (lf 3260681)) (node (node (lf 972878684850651272) (lf 7895918111459421437968) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417835) (lf 882790748511567884) (lf 417835) (lf 417835)) (node (lf 123709958095064) (lf 6493992582353198022670) (lf 123709958095064) (lf 123709958095064)) (lf 3506487))) (node (node (node (lf 13355786375) (lf 89619862355984) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 1008918476918358092) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504384708614) (lf 882795697320525860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307430383788) (lf 7305703376888051138596) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9961448974183116652550) (lf 94568939094056) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155279) (lf 954875276826345512) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972369477) (lf 138004280148036) (lf 48933972369477) (lf 48933972369477)) (node (lf 1040507) (lf 9076870070726705397868) (lf 1040507) (lf 1040507))) (node (node (lf 99516339658901) (lf 954875276826345507) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 112158508449868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 738665111048454152) (lf 1827019) (lf 1827019)) (lf 3424531)) (node (node (lf 846763051944411276) (lf 8264961079325340647440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056347) (lf 85221680873486) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 7231862348601457147924) (lf 1925351) (lf 1925351)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 35736342749201) (lf 819740904289386524) (lf 35736342749201) (lf 35736342749201)) (node (lf 12953575599) (lf 882790749048438804) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 8781388851895389683734) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731907717) (lf 123156242301024) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416805) (lf 918820090991149084) (lf 59926672416805) (lf 59926672416805)) (node (lf 127557845942408) (lf 127554490163238) (lf 127557845942408) (lf 127557845942408)) (node (lf 7986913395) (lf 1044942876695887908) (lf 7986913395) (lf 7986913395))) (node (node (lf 44532435656719) (lf 783720904101576748) (lf 44532435656719) (lf 44532435656719)) (node (lf 62125695672361) (lf 918828889500385324) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 138003205521488) (lf 52232775721031) (lf 52232775721031)) (lf 1040481)) (node (node (lf 87421443301511) (lf 139648916504688) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107859607) (lf 792718755695558664) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 1098955282677235724) (lf 14832804045) (lf 14832804045)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 117657945423912) (lf 1466531) (lf 1466531)) (node (lf 869299194305118384) (lf 738675561106538518) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 1071946878649925664) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 810737553593761820) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511117) (lf 918821190502776862) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464516) (lf 138000521101360) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 134705476960436) (lf 8707836070477622345764) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 97316510998665) (lf 963865988708352046) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 819754095744565300) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1108004265991782488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3187075)) (node (node (lf 84122774184073) (lf 83572548403216) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 698136016963354636) (lf 106115288719541) (lf 106115288719541)) (node (lf 2089183) (lf 1062926485121794060) (lf 2089183) (lf 2089183)) (lf 3457327))) (node (node (node (lf 1543577607) (lf 89619861667856) (lf 1543577607) (lf 1543577607)) (node (lf 56628540203047) (lf 98966247964724) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940561512599404548) (lf 107762541953056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941613) (lf 6494001601647080685604) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 783715955963707422) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 94565516541992) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 138004280049720) (lf 62128917192721) (lf 62128917192721)) (node (lf 1112522164304265398) (lf 9076861025044543668262) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 29139004465171) (lf 100066497888310) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 1008911877969543232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564368537) (lf 1130538762238869612) (lf 14564368537) (lf 14564368537)) (lf 3195149)) (node (node (lf 221203) (lf 810727101253877776) (lf 221203) (lf 221203)) (node (lf 1548459) (lf 85221547048972) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 738668409583337486) (lf 843877) (lf 843877)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 86871619690526) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061861) (lf 1008922874964869204) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503909063) (lf 137999715794980) (lf 15503909063) (lf 15503909063)) (node (lf 13503521126143666995246) (lf 8707655926492527198244) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671497359) (lf 100066497314856) (lf 10671497359) (lf 10671497359)) (node (lf 131403384971407) (lf 1144026463994478632) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 1130534361507938372) (lf 64327403610133) (lf 64327403610133)) (lf 2056435)) (node (node (lf 6641530511650192507012) (lf 112163273277516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 116556554960980) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 7969741112153366380552) (lf 2056403) (lf 2056403)) (lf 3277079)) (node (node (lf 1302559) (lf 7822338300747308433424) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 747682759824424974) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 1044925283435839508) (lf 1990891) (lf 1990891)) (lf 3260743))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 86441664369572614550798358) (lf 8265105194513416765456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953559221) (lf 127553751859214) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 9076861015148939018260) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 22541129293831) (lf 107213927677996) (lf 22541129293831) (lf 22541129293831)) (node (lf 10920724719606218145800) (lf 117657945735254) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15638143175) (lf 1071946881670430756) (lf 15638143175) (lf 15638143175)) (node (lf 1144045712696983726) (lf 7305739405685070168100) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745353871) (lf 116559171977256) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 117656066375720) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771093) (lf 138001997496390) (lf 134704738771093) (lf 134704738771093)) (lf 8523800687)) (node (node (lf 7822230220957885309060) (lf 117656066375747) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855654) (lf 1144037459111051360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 8707691939896383438856) (lf 1810525) (lf 1810525)) (lf 3490077))) (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 53330676293661) (lf 1144000077460652060) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325175) (lf 127553751908372) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 9076590800270807924758) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 10201563203) (lf 1006739467) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 8264952078723155656732) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 42336231399437) (lf 1130534359494672422) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056519836713138) (lf 891802891542118436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26940249612301) (lf 918841537910636588) (lf 26940249612301) (lf 26940249612301)) (node (lf 91882494649641645491159056) (lf 94566322405420) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151126) (lf 130852286480464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1024113)) (node (node (lf 118209782161559) (lf 702645114417414160) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 1130512367248523272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 738667310071709708) (lf 6510338079) (lf 6510338079)) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 918828892184739884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 972862741730230294) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 91264834125856) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 963856087936163868) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709976289488486564) (lf 8264961087021922041886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097415308) (lf 1130533260654116912) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986798679) (lf 1099005863434027044) (lf 7986798679) (lf 7986798679))) (node (node (lf 96766755192968) (lf 819754099167117364) (lf 96766755192968) (lf 96766755192968)) (node (lf 12282388627) (lf 98964368916532) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 134155989114996) (lf 5973401685) (lf 5973401685)) (lf 3326211)) (node (node (lf 119309428007063) (lf 7084252365015470014480) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845495992472) (lf 137998104789004) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288977) (lf 738668406630514702) (lf 6510288977) (lf 6510288977)) (lf 3375413))) (node (node (node (lf 4764852231) (lf 878297594512916496) (lf 4764852231) (lf 4764852231)) (node (lf 819750800901554310) (lf 100065759690806) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295801989) (lf 16846225440) (lf 14295801989) (lf 14295801989)) (node (lf 68726792233005) (lf 7969741127546529169444) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 1008895937332641822) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 98963563118632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716473473078755344) (lf 1130537659237564472) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974905) (lf 9076861034940148318264) (lf 974905) (lf 974905))) (node (node (lf 10182981046450943836164) (lf 1008913531800387648) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916265447589) (lf 954875278705459276) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608356753915930) (lf 639585916024897544) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244303)) (node (node (lf 1286173) (lf 79173159026704) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 1062934733606715404) (lf 1564827) (lf 1564827)) (node (lf 843811) (lf 9076536752677232869390) (lf 843811) (lf 843811)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 1008885488885170192) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058205) (lf 1130534357884059662) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 6789140491931134230550) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740061023700435124228) (lf 105563317362752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 10201563248) (lf 11745468587) (lf 11745468587)) (node (lf 14564237449) (lf 828753601303609382) (lf 14564237449) (lf 14564237449)) (node (lf 7584211025) (lf 8707691955289546227748) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143082831885) (lf 123156241842216) (lf 18143082831885) (lf 18143082831885)) (node (lf 26941189365801) (lf 8322416680) (lf 26941189365801) (lf 26941189365801)) (node (lf 8117540287063797563540) (lf 1062958374113345606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1148555359906676926)) (node (node (lf 47832447049751) (lf 123156242071648) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 698134917183275016) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241820701) (lf 738667307118886924) (lf 6241820701) (lf 6241820701)) (lf 3440927))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 10625756967207516225552) (lf 963857191877132318) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1581121) (lf 1071941933398343700) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 828752495148040224) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 734173611149213724) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 7896161312436369653788) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 1130538757541249062) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389566517) (lf 972867685371740196) (lf 8389566517) (lf 8389566517))) (node (node (lf 44532435656713) (lf 94568939749420) (lf 44532435656713) (lf 44532435656713)) (node (lf 106114751766673) (lf 7822338317239982850094) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653084887) (lf 138005219033168) (lf 135804653084887) (lf 135804653084887)) (lf 8389533761)) (node (node (lf 118209782210711) (lf 783709907710230544) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 127553751810056) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 8781388846397831544844) (lf 15101321431) (lf 15101321431)) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 864786796167823406) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 1107970730551590934) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1062946276330831904) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293082253) (lf 107212853608476) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 1008893185466564638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122059348295822) (lf 1107982275759226928) (lf 122059348295822) (lf 122059348295822)) (node (lf 113039213249465437307715638) (lf 6789194543922755797030) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 3422740499) (lf 98966986162228) (lf 3422740499) (lf 3422740499)) (node (lf 29140480991253) (lf 9371909859828724056118) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509781) (lf 1071986464089030764) (lf 123709622509781) (lf 123709622509781)) (lf 3178761)) (node (node (lf 119309428007049) (lf 6715326490739862650896) (lf 119309428007049) (lf 119309428007049)) (node (lf 499755) (lf 792718755963994124) (lf 499755) (lf 499755)) (node (lf 106389051217826615441096736) (lf 78070694543374) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3408183))) (node (node (node (lf 9597689991) (lf 1008895936393117712) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 105563317731392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 747687708499165220) (lf 1630279) (lf 1630279)) (node (lf 1067481769849749676) (lf 9002758795676143108132) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 25840603766799) (lf 89620801880094) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155303) (lf 100063074762792) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 138001863278660) (lf 14430134419) (lf 14430134419)) (node (lf 7852466233) (lf 9076861052532334362712) (lf 7852466233) (lf 7852466233))) (node (node (lf 117108257235091) (lf 105561438314560) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 1008918474234003532) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 882780298318970888) (lf 2056413) (lf 2056413)) (lf 3408145)) (node (node (lf 85837127663780156267462668) (lf 7895981161854204739600) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 1098963530625744908) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 738671705165398036) (lf 1990885) (lf 1990885)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 18144022470673) (lf 85772107841564) (lf 18144022470673) (lf 18144022470673)) (node (lf 4228309023) (lf 747682760227078164) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 7969732112650693017622) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731907719) (lf 116558433779779) (lf 9731907719) (lf 9731907719)) (node (lf 1417261) (lf 7084261378811794538524) (lf 1417261) (lf 1417261)) (node (lf 118760544960648) (lf 1130512369261789222) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584194609) (lf 7305793448880598712356) (lf 7584194609) (lf 7584194609))) (node (node (lf 26939175854089) (lf 13087244328) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695688745) (lf 7822338316140471222316) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834291348) (lf 1130537660177088582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8523849825)) (node (node (lf 10256777044239291965446) (lf 10939760752) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 85221278220296) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 76971182915596) (lf 15101305045) (lf 15101305045)) (lf 3244321))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 94568200896552) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 1130538756333289492) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986798631) (lf 972867685371379744) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 107212853018652) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 1008892086760243228) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629957) (lf 891809493645049904) (lf 130306960629957) (lf 130306960629957)) (node (lf 134706416615604) (lf 1098968476817162276) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 79724190736521) (lf 810743601377476654) (lf 79724190736521) (lf 79724190736521)) (node (lf 864788446912544912) (lf 1008901981559586862) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571270) (lf 1130533263338471512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 794689)) (node (node (lf 7896026202252887867526) (lf 963853892805378064) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655849) (lf 1071941932593037320) (lf 3825655849) (lf 3825655849)) (node (lf 1827031) (lf 8707655913298387664908) (lf 1827031) (lf 1827031)) (lf 3359023))) (node (node (node (lf 7231862348606289805445) (lf 107212585435152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 95667713179694) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 96767425511456) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 129749620490272) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 89620801191966) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060943) (lf 864785690750451752) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978770662473870) (lf 138001057972280) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1144050111280365782) (lf 8707691956389057855526) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12013723795) (lf 963877534855512118) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 918839884616663104) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509721) (lf 1108015258624950299) (lf 123709622509721) (lf 123709622509721)) (lf 3293449)) (node (node (lf 1269787) (lf 8264852992934283558928) (lf 1269787) (lf 1269787)) (node (lf 94905178124558540946620442) (lf 1130511268005314572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101313244) (lf 6789140487533087719438) (lf 15101313244) (lf 15101313244)) (lf 3211577))) (node (node (node (lf 10134610055) (lf 107212048400400) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061863) (lf 112160387498060) (lf 31339370061863) (lf 31339370061863)) (node (lf 1761479) (lf 891802896575283236) (lf 1761479) (lf 1761479)) (node (lf 1957999) (lf 792723699739787300) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879765196810) (lf 107213926793256) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 131403519221903) (lf 963882476215304232) (lf 131403519221903) (lf 131403519221903)) (node (lf 46734814781461) (lf 1062957274601717828) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007731) (lf 9076897092324469669996) (lf 1007731) (lf 1007731))) (node (node (lf 117108525703317) (lf 112161125695564) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 1144026463994773580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 7969732104954111623176) (lf 2056415) (lf 2056415)) (lf 3195157)) (node (node (lf 990895282651873428) (lf 8265006115321614434320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150015983770) (lf 137998239006734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 7305649324896429572116) (lf 1990887) (lf 1990887)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 53328528793617) (lf 864776900563173404) (lf 53328528793617) (lf 53328528793617)) (node (lf 12953575583) (lf 1130512368053829652) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 9002749780780306956310) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778629) (lf 123158389784672) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416781) (lf 1008892084880736284) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679563) (lf 138004279902246) (lf 1679563) (lf 1679563)) (node (lf 16577896691) (lf 8707745998485074772004) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398543) (lf 878297596391964716) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695672337) (lf 7896161321232462676012) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254343) (lf 15570526288) (lf 65426915254343) (lf 65426915254343)) (lf 1040449)) (node (node (lf 100615985504407) (lf 139651063988336) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 828747552714588168) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 6125057699778824273932) (lf 14832803997) (lf 14832803997)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 123155503644712) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 738672810515529750) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 1098968476816801824) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 864776894858919964) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812916909) (lf 1008893184392364062) (lf 130304812916909) (lf 130304812916909)) (node (lf 990904631520952460) (lf 972874286937866288) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 8781623046772594769956) (lf 2023543) (lf 2023543))) (node (node (lf 792713258540826760) (lf 1008901984982138926) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691421747) (lf 8265096207105371308084) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 129757942603884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139)) (node (node (lf 101715094462613) (lf 1143997877900525584) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 698139315498287116) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826975) (lf 9003074034455920082956) (lf 1826975) (lf 1826975)) (lf 3178801))) (node (node (node (lf 2617319431) (lf 107212047712272) (lf 2617319431) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 98966248063028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940565910645915652) (lf 138001997414432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930667) (lf 6789149506826970382372) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7527046280383705464964) (lf 810737553727979550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91276186993368266130636814) (lf 94566321848360) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513262256791060496) (lf 1062950677531951160) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1144050110474928310) (lf 9076626843361478115376) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 46731190509587) (lf 1144014371850010678) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568007182266614972436) (lf 9371954901322555981888) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101272217) (lf 1108016360619688046) (lf 15101272217) (lf 15101272217)) (lf 3244301)) (node (node (lf 1286299) (lf 918813493921382416) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 137998105182220) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 7969732108252646506510) (lf 942181) (lf 942181)) (lf 3391803))) (node (node (node (lf 13355901063) (lf 107212988153886) (lf 13355901063) (lf 13355901063)) (node (lf 26940786647049) (lf 116558434009172) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430036103) (lf 972867689868099620) (lf 14430036103) (lf 14430036103)) (node (lf 17114718443) (lf 8781442902787499622436) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745239183) (lf 105564055535656) (lf 11745239183) (lf 11745239183)) (node (lf 105015105872015) (lf 116555749425192) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 1098986071620747332) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 7822122132367603810436) (lf 1144026468625399884) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508503) (lf 1008923971792142422) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 8707610875103090622472) (lf 1728667) (lf 1728667)) (lf 3375389)) (node (node (lf 18144022421519) (lf 7896125277042280857616) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107765) (lf 792718756098211854) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 8707601874500905631764) (lf 1925315) (lf 1925315)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 86441664369572614550798350) (lf 963849492611383312) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953559213) (lf 138004279705614) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 738672804677025814) (lf 1876069) (lf 1876069))) (node (node (lf 22541129293829) (lf 95668451606574) (lf 22541129293829) (lf 22541129293829)) (node (lf 10920724719606218129416) (lf 123155503775840) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564253833) (lf 1098968479434702884) (lf 14564253833) (lf 14564253833)) (node (lf 7584211053) (lf 828752496758816804) (lf 7584211053) (lf 7584211053))) (node (node (lf 6420178585566483398790) (lf 116561319460904) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 1144031961552699432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134705007206549) (lf 972886381565771846) (lf 134705007206549) (lf 134705007206549)) (lf 115457101795695841518534718)) (node (node (lf 1237015) (lf 123156241973344) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1144037459111149664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 9076861008551869251592) (lf 6510321693) (lf 6510321693)) (lf 3522845))) (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (node (lf 53330676293649) (lf 86871619469342) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819226783) (lf 138004279754772) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 9076861016248450646038) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 13087473788) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238059478307651596) (lf 8264961085922410414108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140421) (lf 1098969578946330662) (lf 51132727140421) (lf 51132727140421)) (node (lf 2007157) (lf 7969885242734605287460) (lf 2007157) (lf 2007157))) (node (node (lf 44532435656717) (lf 963864889196724268) (lf 44532435656717) (lf 44532435656717)) (node (lf 91882494649641645356941328) (lf 8264952088618760306734) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 103367511405016791359471638) (lf 134150821412944) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1024097)) (node (node (lf 118208171532435) (lf 711652313672171536) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 85221278613512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 7969732107153134878732) (lf 8523604055) (lf 8523604055)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 963864888458526764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 127553751924758) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 127554489204768) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 1008895937198424092) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 8265006123018195828766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040681615) (lf 1071953478740197424) (lf 16040681615) (lf 16040681615)) (node (lf 7986667575) (lf 1108013062688784420) (lf 7986667575) (lf 7986667575))) (node (node (lf 96766755176584) (lf 954862087988478004) (lf 96766755176584) (lf 96766755176584)) (node (lf 8929043885775664726162) (lf 8265006136212335362102) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288983) (lf 138005085749364) (lf 6510288983) (lf 6510288983)) (lf 3350935)) (node (node (lf 101715094446217) (lf 7526974222785304559632) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040857240) (lf 738675560435449868) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287299617) (lf 747675606019473422) (lf 53332287299617) (lf 53332287299617)) (lf 3424565))) (node (node (node (lf 2617434119) (lf 810737552788455440) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652258) (lf 1144014371111813174) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15369543813) (lf 129752774836256) (lf 15369543813) (lf 15369543813)) (node (lf 110016382146554406048989228) (lf 1044926384021225508) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17043571204107) (lf 1008913529518686238) (lf 17043571204107) (lf 17043571204107)) (node (lf 91277957943849737030778894) (lf 918834384642424872) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 891820488761327684) (lf 5839167571) (lf 5839167571)) (node (lf 7986683961) (lf 9076861041537218084932) (lf 7986683961) (lf 7986683961))) (node (node (lf 10182981059645083369476) (lf 105564055928896) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916265447573) (lf 954875279510765644) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827037) (lf 738665108095631368) (lf 1827037) (lf 1827037)) (lf 3260687)) (node (node (lf 18143888187405) (lf 1143993478645350416) (lf 18143888187405) (lf 18143888187405)) (node (lf 2056383) (lf 1130533258238197772) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 6789194530728616263694) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 1008885489690476560) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12684992669) (lf 698140415546802196) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 7231862349700968775702) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188972292462395396) (lf 107215269855296) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11611234443) (lf 139648178307184) (lf 11611234443) (lf 11611234443)) (node (lf 15637979273) (lf 882796796832153638) (lf 15637979273) (lf 15637979273)) (node (lf 7584210993) (lf 8781478931584518651940) (lf 7584210993) (lf 7584210993))) (node (node (lf 26939175854093) (lf 10939662376) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 139646433361960) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834406036) (lf 1130533262130511942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9408965512754617893054)) (node (node (lf 10256632915856606773254) (lf 123153624596547) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 698139315229851656) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 747674506507845644) (lf 8389369933) (lf 8389369933)) (lf 3473695))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 10625756967207516209168) (lf 1008893188150919198) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35737953509409) (lf 1130534358286712852) (lf 35737953509409) (lf 35737953509409)) (node (lf 7449927751) (lf 882795691481792544) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 711654507528044572) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 8265105201110486532124) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 828759098861748272) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852433461) (lf 127554355331108) (lf 7852433461) (lf 7852433461))) (node (node (lf 44533509398537) (lf 107213927448620) (lf 44533509398537) (lf 44533509398537)) (node (lf 864788446912544912) (lf 918829989012013102) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441649815) (lf 127557845606488) (lf 119311441649815) (lf 119311441649815)) (lf 8389402689)) (node (node (lf 6715326495144419672198) (lf 819738704729260048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813353) (lf 138004279656456) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 9002749775282748817420) (lf 1843423) (lf 1843423)) (lf 3375405))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 918829991696367662) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630403) (lf 90170355646496) (lf 1630403) (lf 1630403)) (node (lf 15638249700) (lf 127555697311776) (lf 15638249700) (lf 15638249700))) (node (node (lf 112710479126669) (lf 89620667662364) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 1008893186271871006) (lf 1433647) (lf 1433647)) (node (lf 130855441318030) (lf 882806692436803640) (lf 130855441318030) (lf 130855441318030)) (node (lf 140204310421719) (lf 1044931881713664038) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 82814444134824463330082835) (lf 98966986260532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33538930286629) (lf 1008906379606097974) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384981) (lf 1130534364192292972) (lf 14564384981) (lf 14564384981)) (lf 3211529)) (node (node (lf 972861642219094152) (lf 7084261372214724771856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516147) (lf 1130500272888872972) (lf 516147) (lf 516147)) (node (lf 123709958095064) (lf 127552878542862) (lf 123709958095064) (lf 123709958095064)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 105563317829696) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468220762288046086) (lf 792723704772952100) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 130307833036972) (lf 6789194542823244169252) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 81604190059559036492267526) (lf 86869740642334) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 1144014369366392872) (lf 97318524477583) (lf 97318524477583)) (node (lf 8929188018558074372242) (lf 972885282054144068) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 729145) (lf 1099008067020685420) (lf 729145) (lf 729145))) (node (node (lf 99516339626131) (lf 107215269625920) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 1008918475039309900) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 127552475889672) (lf 1810587) (lf 1810587)) (lf 3457297)) (node (node (lf 103914386137229) (lf 7527055287578597376016) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 1130537656284774412) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 6125057704176870785044) (lf 1876163) (lf 1876163)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 35736342749213) (lf 774704908015599644) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228243487) (lf 792718756500865044) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 1044925283570057238) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268778631) (lf 116561320018004) (lf 10268778631) (lf 10268778631)) (node (lf 24741897609229) (lf 8264852999531353325596) (lf 24741897609229) (lf 24741897609229)) (node (lf 127556637982856) (lf 91269867634726) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129722499121) (lf 882795692287361060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361898505) (lf 139648916504616) (lf 44531361898505) (lf 44531361898505)) (node (lf 62125695688721) (lf 7896125292435443646508) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 1130538759688732742) (lf 1761367) (lf 1761367)) (lf 8523849793)) (node (node (lf 87421443301523) (lf 8322416707) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091735) (lf 738675560167014408) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 127552744325132) (lf 15101305037) (lf 15101305037)) (lf 3277089))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 95667712540712) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 85222217744406) (lf 106115557171377) (lf 106115557171377)) (node (lf 6912794663) (lf 127554354970656) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932939) (lf 774708756574732316) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390243469) (lf 85770229383196) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1130512369932877872) (lf 121509793800333) (lf 121509793800333)) (node (lf 134706416484532) (lf 1107975676206120996) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 97316511015053) (lf 819750800632234030) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995960976) (lf 1008901982364893230) (lf 105564995960976) (lf 105564995960976)) (node (lf 8191327264458147414166) (lf 1071975468972752984) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7584096321)) (node (node (lf 7896026205551489900678) (lf 1008889889079164944) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639465) (lf 1098963530357309448) (lf 3825639465) (lf 3825639465)) (node (lf 17114587351) (lf 9002803818478277361676) (lf 17114587351) (lf 17114587351)) (lf 3408175))) (node (node (node (lf 1105927) (lf 878287698908119056) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1144009973065302062) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565911115702338) (lf 138000520839200) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040943787) (lf 129757942218784) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 107212987236382) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841409253391) (lf 918828887084204072) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 972878684984377400) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144050111280365750) (lf 1098969576328790054) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 963875881695756352) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384921) (lf 1108015261108060268) (lf 14564384921) (lf 14564384921)) (lf 3326217)) (node (node (lf 237595) (lf 774698303698042896) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 891797947766325260) (lf 1564861) (lf 1564861)) (node (lf 15101313240) (lf 7231862345302922264590) (lf 15101313240) (lf 15101313240)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 107212853936156) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 112160387596364) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630343) (lf 1130512369127571492) (lf 1630343) (lf 1630343)) (node (lf 69826572574767) (lf 7969786163542802956324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961448981879765196806) (lf 95668450738216) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 96218744414351) (lf 112157702848552) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 1130533261996294212) (lf 64327403610181) (lf 64327403610181)) (lf 1007723)) (node (node (lf 117108257235077) (lf 112163273179212) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 9371909876321398472788) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 8707601867903835865096) (lf 1826971) (lf 1826971)) (lf 3277077)) (node (node (lf 990895282651873420) (lf 864770301614358544) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 738675560569667598) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 738671708118220820) (lf 1892547) (lf 1892547)) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 53330676293663) (lf 1008892088639291420) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 85222083919892) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 9076536757075279380502) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268844169) (lf 10939990128) (lf 10268844169) (lf 10268844169)) (node (lf 59926403915789) (lf 7527046286976412385308) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 1062940781927301158) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 8781532974780047196196) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 810742501865848876) (lf 18143082815497) (lf 18143082815497)) (node (lf 62126769446953) (lf 963864886579478572) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106488855) (lf 16846225488) (lf 48934106488855) (lf 48934106488855)) (lf 8523751521)) (node (node (lf 118208171548823) (lf 139648916504700) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 882790748243132424) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832738461) (lf 6789140486433576091660) (lf 14832738461) (lf 14832738461)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3309943) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 10201464872) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304816) (lf 792718756635082774) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638257831) (lf 1107975676205760544) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000833945388945089052676) (lf 878307490923020316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 8264925058224903012382) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 127555161251888) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800691) (lf 9076770951952484466724) (lf 8523800691) (lf 8523800691))) (node (node (lf 79724123619464) (lf 95668451278894) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282405043) (lf 963869284625989684) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 138004548878444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 119307280507029) (lf 5829873768000938803216) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719513) (lf 1130484879725854732) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587295) (lf 9076861010750892507148) (lf 17114587295) (lf 17114587295)) (lf 3211569))) (node (node (node (lf 4764803079) (lf 774708755769425936) (lf 4764803079) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 963870386016665654) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 10402529312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930637) (lf 7231871364596804927524) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980976582794) (lf 819744752982736926) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943850287122169894) (lf 1008901980485435432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052884082704) (lf 1130533261190987832) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 974965) (lf 1062946276331094064) (lf 974965) (lf 974965))) (node (node (lf 46732801122323) (lf 954868679756505152) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740197) (lf 105561438683200) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627905638552) (lf 1130538762373087342) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3326221)) (node (node (lf 1302683) (lf 954842291477217296) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 972862741059141644) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 1044925283033186318) (lf 827459) (lf 827459)) (lf 3440955))) (node (node (node (lf 13356032135) (lf 10939990056) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 116558434107476) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564253893) (lf 127554355945508) (lf 14564253893) (lf 14564253893)) (node (lf 17114718439) (lf 9002803831672416895012) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480971) (lf 107215269134376) (lf 10671480971) (lf 10671480971)) (node (lf 131404458746023) (lf 116556554731560) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632900) (lf 1107993270875504708) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389566573)) (node (node (lf 7822230220957885309074) (lf 116559172304980) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 30239992635415) (lf 117656066588758) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056395) (lf 9002758780282980319240) (lf 2056395) (lf 2056395)) (lf 3391773)) (node (node (lf 34636831121423) (lf 8265060158517142978576) (lf 34636831121423) (lf 34636831121423)) (node (lf 4094009373) (lf 828747553117241358) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1044936278552281108) (lf 1925283) (lf 1925283)) (lf 3342663))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 90119) (lf 90119)) (node (lf 105014031999119) (lf 963849493416689680) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559197) (lf 1062934733740933134) (lf 12953559197) (lf 12953559197)) (node (lf 7852630117) (lf 6125057705276382412822) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740061023700435124228) (lf 98966986489908) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 123155503874144) (lf 1400875) (lf 1400875)) (node (lf 15637995657) (lf 1107975678689460260) (lf 15637995657) (lf 15637995657)) (node (lf 62129856946257) (lf 7969822192339821985828) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 117658683621416) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 123152819290152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 127556637646918) (lf 134704470204565) (lf 134704470204565)) (lf 1148555360443678910)) (node (node (lf 30238650327059) (lf 123152819290179) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104703966975552176150) (lf 139646433460336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820749) (lf 6051171644292049518604) (lf 6241820749) (lf 6241820749)) (lf 3359007))) (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 10625612834976808796176) (lf 819742003801014302) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 17114325167) (lf 1062934734143586324) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041038983332) (lf 747687700647411744) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5033287691) (lf 139648916717694) (lf 5033287691) (lf 5033287691)) (node (lf 90673421238059478307602444) (lf 864776897878818844) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 1130537658029604902) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389566579) (lf 1044943976207532068) (lf 8389566579) (lf 8389566579))) (node (node (lf 44533509398541) (lf 94568939651116) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751783085) (lf 7896026214343152943150) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215052822) (lf 138005084799056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1024065)) (node (node (lf 118209782145171) (lf 83572547715088) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 137997836746760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054815) (lf 1044925282898968588) (lf 6376054815) (lf 6376054815)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 94568201453612) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 1062934734277804054) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 96762392346656) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 1008913529384468508) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709976289488486540) (lf 8265105202209998159902) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040648847) (lf 1130534360165761072) (lf 16040648847) (lf 16040648847)) (node (lf 69826975260727) (lf 9076861023945032040484) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1204243) (lf 963869287243235380) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 963870383332311094) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 135255500742774) (lf 6510288981) (lf 6510288981)) (lf 3482023)) (node (node (lf 119307280490633) (lf 8264843985735028801552) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565532897432) (lf 747682759690207244) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288929) (lf 792711602964267022) (lf 6510288929) (lf 6510288929)) (lf 3473717))) (node (node (node (lf 4764917767) (lf 878307490117713936) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 918839887301017664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 130852286480416) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307833233612) (lf 8707610890496253411364) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 25839664226315) (lf 89620801781790) (lf 25839664226315) (lf 25839664226315)) (node (lf 97318524510375) (lf 963870381587218472) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430150867) (lf 1130512371275055172) (lf 14430150867) (lf 14430150867)) (node (lf 958553) (lf 9076861042636729712710) (lf 958553) (lf 958553))) (node (node (lf 10182981059645553156100) (lf 107215269527616) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101716973625493) (lf 8265105227498765598796) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 747672307484590088) (lf 1810643) (lf 1810643)) (lf 3326223)) (node (node (lf 85837127663781805736280084) (lf 7527046280379342618640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1466539) (lf 1071941932861472780) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 9076861011850404134926) (lf 1892581) (lf 1892581)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 79173159616528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 85222083526676) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 7305649325995941199894) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188972292932182022) (lf 112163273506892) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 15772000427) (lf 139648178307196) (lf 15772000427) (lf 15772000427)) (node (lf 15638143113) (lf 1130511269750145062) (lf 15638143113) (lf 15638143113)) (node (lf 62129856716849) (lf 9002839860469435924516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44531361898509) (lf 13087146024) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695688749) (lf 7896017206044386557996) (lf 62125695688749) (lf 62125695688749)) (node (lf 9002984002601856041108) (lf 1071965573368102982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1040509)) (node (node (lf 10256777031044682629126) (lf 123158389555296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107957911) (lf 1130484879457419272) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241755165) (lf 792710503452639244) (lf 6241755165) (lf 6241755165)) (lf 3178785))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 86871620059166) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 1130537656821645332) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 891802890870751264) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 878288799225069596) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 963856090486456348) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 882802294390292528) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 1062939679261327396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509529617) (lf 1144008874291871788) (lf 44533509529617) (lf 44533509529617)) (node (lf 105564995961004) (lf 954858786031042606) (lf 105564995961004) (lf 105564995961004)) (node (lf 135804250415255) (lf 138004280311896) (lf 135804250415255) (lf 135804250415255)) (lf 925793)) (node (node (lf 7895918115861830975622) (lf 864774701003046928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 1062934733338279944) (lf 3825655861) (lf 3825655861)) (node (lf 17114603743) (lf 9076536751577721241612) (lf 17114603743) (lf 17114603743)) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682631049378) (lf 1008901984243941422) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 91269867290656) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 107757508788256) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 85770229014556) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189316623) (lf 86869741010974) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783528078) (lf 1130512370469748792) (lf 130856783528078) (lf 130856783528078)) (node (lf 140204310323415) (lf 9002803832771928522790) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10134659219) (lf 1144013272338382900) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 1008906380411404342) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441764505) (lf 1099008061853302892) (lf 119311441764505) (lf 119311441764505)) (lf 3227913)) (node (node (lf 972878684850667656) (lf 7822131135164449013776) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516139) (lf 828747552983023628) (lf 516139) (lf 516139)) (node (lf 123709958095064) (lf 6125057700878335901710) (lf 123709958095064) (lf 123709958095064)) (lf 3473719))) (node (node (node (lf 11208302727) (lf 89619862257680) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 1144019868669952064) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468229558381068294) (lf 828752501791981604) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1067481769849749676) (lf 7231916400593078714404) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9961376916589078724614) (lf 107212987924510) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403519221927) (lf 1008911876090232872) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 127556503429188) (lf 1744981) (lf 1744981)) (node (lf 1024123) (lf 1108015266275442796) (lf 1024123) (lf 1024123))) (node (node (lf 86321931657349) (lf 1144019866924638272) (lf 86321931657349) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 9371954907919625748556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 1062924286098145288) (lf 1827027) (lf 1827027)) (lf 3358995)) (node (node (lf 121506572181645) (lf 8264952072126085890064) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 1107970729880502284) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 6789140490831622602772) (lf 1876131) (lf 1876131)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 53328528793629) (lf 783712107270357020) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575607) (lf 828747553519894548) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 8707601875600417259542) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432581) (lf 117657945423939) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 774704900767809564) (lf 26941055082509) (lf 26941055082509)) (node (lf 127557845958792) (lf 972868789379727398) (lf 127557845958792) (lf 127557845958792)) (node (lf 7583965233) (lf 7969876235535350530084) (lf 7583965233) (lf 7583965233))) (node (node (lf 26940249612303) (lf 139651063988264) (lf 26940249612303) (lf 26940249612303)) (node (lf 26941055115281) (lf 8265060173910305767468) (lf 26941055115281) (lf 26941055115281)) (node (lf 48934106587207) (lf 118757658394704) (lf 48934106587207) (lf 48934106587207)) (lf 1040497)) (node (node (lf 118207768879251) (lf 13087244400) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505339063) (lf 747682759421771784) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101304989) (lf 1062926485121400844) (lf 15101304989) (lf 15101304989)) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 112160387203112) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 738672804676984854) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 1062939679260966944) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 783715955829489692) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577765) (lf 819741997224230942) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 96767425773616) (lf 130305886822541) (lf 130305886822541)) (node (lf 1103514964915290292) (lf 1044953871812329508) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 97316511015049) (lf 918829992434565166) (lf 97316511015049) (lf 97316511015049)) (node (lf 105564995944592) (lf 95665834033198) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076798002144061571222) (lf 1130534362850115672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 83572548304912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511056563710617616424) (lf 1107970729612066824) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14967038111) (lf 1044936278015410188) (lf 14967038111) (lf 14967038111)) (lf 3440943))) (node (node (node (lf 1006706695) (lf 878288798419763216) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 963869286505037876) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953868503918561476612) (lf 101165472088096) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9224444023324234301610) (lf 1108015258624950304) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 774708756708950046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34637770711055) (lf 1008900880973791272) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 127555698122808) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144050111280234678) (lf 9003074048749571244070) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1220629) (lf 100066497790006) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1008911877164236864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272277) (lf 1108015258960576620) (lf 15101272277) (lf 15101272277)) (lf 3178765)) (node (node (lf 253979) (lf 783705503087001616) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 1130512367516958732) (lf 1548467) (lf 1548467)) (node (lf 15101296856) (lf 7305649321597894688782) (lf 15101296856) (lf 15101296856)) (lf 3309881))) (node (node (node (lf 13355835527) (lf 89620802109470) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 963886878691082324) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 90170356006948) (lf 15503909063) (lf 15503909063)) (node (lf 110621361578709332567834670) (lf 1044931881579446308) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 96217938927759) (lf 98966985670696) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971431) (lf 112158508154920) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 1071964473856475204) (lf 48933972254741) (lf 48933972254741)) (lf 2089211)) (node (node (lf 99516339626117) (lf 112161125793868) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 1008922873085821012) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 9002749773083725561864) (lf 1728715) (lf 1728715)) (lf 3162391)) (node (node (lf 8117414155484147122316) (lf 9371810759746200797200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 1130493675953225742) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 7969732111551181389844) (lf 1892515) (lf 1892515)) (lf 3227975)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 35736342732817) (lf 85772108431388) (lf 35736342732817) (lf 35736342732817)) (node (lf 12819292335) (lf 137998642053140) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 6494001593950499291158) (lf 15906676901) (lf 15906676901))) (node (node (lf 684626317392527492) (lf 13087473776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90671650296583557193433100) (lf 7895981168451274506268) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 1130533259983028262) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 9002893903664964468772) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 819749701120606252) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695639569) (lf 1008900882047959084) (lf 62125695639569) (lf 62125695639569)) (node (lf 65426915254295) (lf 129752774836304) (lf 65426915254295) (lf 65426915254295)) (lf 8523751489)) (node (node (lf 100615582834823) (lf 139646433460291) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 1130511267736879112) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 7231862344203410636812) (lf 1826911) (lf 1826911)) (lf 3326245))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338053) (lf 10201563176) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115624272048) (lf 882790749182656534) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577847527) (lf 792724797103849504) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 954848888547205148) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 8264952079822667284510) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 138004279984176) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523800663) (lf 1062977066414997540) (lf 8523800663) (lf 8523800663))) (node (node (lf 792713258540826760) (lf 95668451377198) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148170899) (lf 1008905280094470196) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 130857454231662) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 101715094462601) (lf 702640709391581200) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 698140415009931276) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 6051198666989325418510) (lf 1843297) (lf 1843297)) (lf 3244337))) (node (node (node (lf 1543626759) (lf 774698305241579536) (lf 1543626759) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 1008906382290452534) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295867589) (lf 118757658394656) (lf 14295867589) (lf 14295867589)) (node (lf 68727060930605) (lf 7305658340891777351716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980775231620) (lf 864777994370547742) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957880799342247591950) (lf 918833285130780712) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396716473473078755344) (lf 1071957876786708536) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986913369) (lf 9003074054247129382960) (lf 7986913369) (lf 7986913369))) (node (node (lf 46732801187861) (lf 963875879145463872) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 1144019866925105216) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007709) (lf 1130538762775740532) (lf 1007709) (lf 1007709)) (lf 3162383)) (node (node (lf 1269907) (lf 963849490866176016) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 127553751842828) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 8707601871202370748430) (lf 827427) (lf 827427)) (lf 3473723))) (node (node (node (lf 7305658333200028598407) (lf 13087473704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 1008923974476496982) (lf 31339370061833) (lf 31339370061833)) (node (lf 15637995717) (lf 138004279885860) (lf 15637995717) (lf 15637995717)) (node (lf 16040911023) (lf 9076590807967389319204) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671480967) (lf 112155286634531) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 1144030862041055272) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771141) (lf 1130538759554515012) (lf 134704738771141) (lf 134704738771141)) (lf 114852565098911132447113276)) (node (node (lf 7822230218758660702340) (lf 116556554731587) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 1144031961553010774) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 1044931879700398088) (lf 1663131) (lf 1663131)) (lf 3440925)) (node (node (lf 34636696838159) (lf 9371864802941729341456) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107757) (lf 882790748645785614) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 1062930883168305172) (lf 1990851) (lf 1990851)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p25857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1adc27784ff205d40a602e901f01161d4c40d87a5205a0dd48198e6120523ad481bc6311f0940ce118863504bd40b602e901f01161d543f187fd205a40ca81ac63d1e9940ce7cf8e60a06313bc280902f88b63a52816c63d205708d413450298c7a08d41cf8268a04f10bc191501f8066122474a4f9384620ddc7c9808ea0373a8c02e8eab0dda3a1480f8e61046a18f4134839b2035407e80f8ea2a04b0b3c12e5023888a08c431a825f08e20dd4810c5150db1407e02e9018a03b3a8c755805d20373ad480887f310821d2c0475019811e405e3aa90158fc61ff47cf5013888a14742365011888a18c428d8470a01f0bbc7a5500d885216f47ad500b86ea0f1a804c2b905560fca803cf270fe9401675984fb1be914ee130853b0f4d400e3f187fca003003400c850306d605fa7ffc6d70db218fc7ac4ffd90361e927fdc1cb038a3aac6fa851d0292063a7fcc5f90d053fde1ce8eb49feb38c4103c107005e37d40a780331d2a112c7f3802b18f231dc09481111ce637640548029047208dc7f983f3040e0bc47da4ff3857207b47e44ff185a209727f7c4430c1a13d422d453b8fc61ff47ce45398a7215bc29d46218d3618843014fed801203ba7f5cfe31fcb3f940c84fe980b20644002808c9fcf00c40168da2831f1114238818f1fcb3f543fc4fe38c62148423843a790361d4a1d2c3a507be0e9a7f0c03f02663ec27efc05f03f6063a7eec7a31fb720ec3b14fd9802200340d64fd79f2202327eac8330ef13f4e2c985ab0b9d3c9603e8f249e6f16b42e94427884e3cda0dac03f013e005c06d41b1836a00640d84fd1846601241264fcf8936132a35cc14f02f11ad62c985570b9d19c635c85eb0d6919b633885e90cd93f3642587b190721ec2057c4d1099202bc0824fcb85120b8212ac62504a93f2605480d69f8f1a6c31086b2884b03f4014426b884210941354fc594d608645174fc38c0200a27e0c14f035d3efe2f38fbd8bd21a0a7ddc57309953ee620d843a848b08bc01b829d04893ede0a7817e9f6b02a40824fb38b6616027d8c0a901b51b6e34d86b68daf1b5c2f986da9f5f106c21e4f15950a086c5174a29943e084c5174a1d8896164c2ca8468943729b43948a6a841b16ec10645d79e2a286a2eac5d70aca17523e6c83f0f99286e50e82131459040e212810283eb076c0fa4183830608941108a1a942328a410c821f142128a650d821314513eb605480d89f5707840ed80d89f5308dc14680289f4f26944d1821713692ed65da86df17513e1602e8f849f4b0de412f4fa380ba00c47c247398e721fcc7ce4fa18036180a7cfc6351f3b11142374f9b8aea132a7ccc44500d211c27cbc37307913e5611a86430c053e4e12f8f919e021d2a7c7c64300de099a7c6c06b05153e2e04587998f323e26421874c8f7f20ec3df47bb90821eea7becf7d1f02022a7c3cf730ffd3e16222846f01163e0e3f98f8190821d2a7bfc6a9185d202641f88088d031a0408284ca8d3b180c37c869d0b013df622282310f421fcc12f86c508e13dee5588a0b04262b2a7bcc6370c993dde1178f1f04913dd622184589ee721043f94f719c9239141368e349edf15b42bf84ba9edb08bc1224f6b80d601c42654f6980ea3d9e03e84ca9ecb13dc53c4f63855a0fca7b0c5ad0b9d0a2e14580ad02093d7e0a7817a81c316f4214870a81bb037400780e0833710840cd4f5d8b32117c25d46d18dee16d436887089eb707741064f598b5e3d5e37b841d0e153d56391870f17053d4e5428f518e462a1a7a7c72315613c56110821b14212a265428a870e222a22723ce4716b62d5c3888b589c8f391c5c187151701391e38f872b170929a65428a870e5629a20c1ca1d043e29a20bec17d0022060a220c2330086188c1b48252887f11041ea843e8e7b002c39e873a9c870c9c78a4dcb823e0474090805b00ae01547238dcb1c860bb47a58e509e9b08d41cc82689e9708d431e82669e931a6c1ce86d89e8f053c0d9470d8dee1c323eac8330fa93d16225823300a200a2605c8430ee520c642088309813302c60485809e87206c3f7479f90861e623a2c69b0db10bae3a2879e8163078405842e785d60b9c1f948139066204a7a0c5951e7f126c25d4f3d8dee09ac32186470e193cee32382688f07053c0d641758b2e1e0a0b5c16b02ea00a279cc5f90d6507ce2cd81f2820716ec0ee8103041d3c8e0ed8f229e6f1bdc2dc86810e153cd611a864904d53cce203843c9e63101421d4f2f8fd61d6e41d875a9e5b076c7904f2b90661dd2415c83b10553ca634d86b09e4f210c3f44f258c9209a2407c82b10761faa405c84f10151ebe42387ae8fa3203c40f87d09e471674790c40703e93c7e3f7881b0f393be62ce8ef89e3b1bdc3834f1b85160c0a78cc5e70da93c5e31f86d49e2b101421b4efb877e3bea789c23704720fca3b6c1cd06be073a3a3c7470eda04c23bec8470ef93c4622784510b013c3e27285229e1b0cf4785c28b08120fca784c1d50b22079a783c40b02e23bd2782c33b0709066e0ee819b04193c0e3cb8f0190821e82410c739104217923dcc8390f711ece42787b29dff053c0144efd83ba083a3c3c84f0f0d3bee20184369df3076c06a8783881a07d23a4c7490f053bde098877d108e1daa0f9c1db02e607ca77ac1db03e5195e32b83ed0b01) (q (ReplayFast.packedGroup 6 0x9dc74280850106041c71881111bb2116475a883d1d463ad48448e1118f231dc0e1908d078e0f1421a8433200a0ba41f9836120c940162228f9f0fea210c3f48c7918ee0cc424490091d2a0d841af900508b542367518eb52112384463c8c7721170e3c1ca900921160ba41f98435066d422e1ca838f20120cc2844c635088a08c41bf85211fc61fec3fc881b10661e943bc826103260b340fc8fb488b3020431c84592089416e34f83f2a08b1934820c61709253c2e63c8c772081116631c82751ce609dc7428459073a14bc0e186d90e8a0f1c0d983c50d3e10d40a7837288b318e413a8e7304ee3a1463c8c7720b63c2c21a8433041a0bcc17484589e1709d473982771d0a31e463b904507820cd41788f0b066d11661f9869f0daa116436c4f0b8c723c2c34f85550db1416e63c8c7707220e5c8048337086a0fcc174820d841a3ed2822c2771d0a0f1c1e4833d04ea39cc63c8c77072e410680483368ea71d4c02d80571cc2376484385daa05b011c77f4ff59b46047471847539fea3a8c822902d1d6a420473086330462120c755808d0ea6206c3d2825f06f23a14820905b1d5d421e1768f4aa10b17d42fb80289feb01748168eb5210239848418e111fea0174840907f1cc1420e222837f1fc640cc7fecffd0ff542062ed8f4b05da41ce6ec906f822238c2816c63920b23abc8398e6100b641bc75184831d5641148168e8520820232258c4b509621602837d0731cc2016c31c901720de023283fd017011941f629781b2a0e718e411a90731d46120c755826908fe0e7c74a8e11088600cc02c808d0e9a210c3f48fef08b63acc2778f298c2a3ca2839c2351d5e18e4222805d04ce09a41ba839f1c2241cc0468005203e3aac28e81910ef220cc3fc86cb08e239cc31681131d620bfc6ec5073859a01743aa87e30ffa20dc3658e730226376417f8eb10c9e1a2431686788d97403c75885dd8c5a3e722edce730a7704a471844598b6a1c2a15dcead08b2181415d832f8c76193215dd0751d6a17748398e611d4641f482c85f70be218dc41e8eb104ea39cc13b8e8520fa3ad402d85db18f21c0c15d832f04ae0dfc70881c3078e10cc3838a55065226ea197ceb11d6a1c0c63c86cb1c22070c1e384330e0e299215dc5df0bb617641ba86cb1c220e3c1ca82bb0a750ab617482ac857731e463b82cd05b2376415683f3057610d419742ad855a02b4148507d9d6a41ee757860920ee3a5283cc1bb078941de244883ca0eb181441150738c0a4132836c60d1d6540e602e9010a03b40fc75545dd8bba416c2ec8ea30fae18e481c901ca09717647c247d78c0a19322eeceaf0c123a5423f85d91d4601742ee863d0c72398475a901d203e3df22eec05d1d5e182474a86071d661224755808f0eaa1f8c3fe90111d6a1a6c2ee85d90eaa1d4c3f1881b0ffa1e9423890230a2a14748258e6088b33ab422c87d688df0164836445988de41c475a8459090620f222cc46f20e23ad475190590be218f47308459107b1b84755445989123a5480f861300ba11148348459093e199a365c631088a3f8c29087fb0d96206c41e50718c26208e31c864c88df11bc4118eab207e11fc74a80331d5641c4730805b04ee3a1482f902ea0e318ec11a826907364082836c0331fde417e7c48088a04340a47424823890611be7518eaf08de3a1482f8e61204217cc2f386370c723ac43278822a0cb1b7475948239d6a18d4118805d088a419475590110fea1fcc421884110461d2c2f280890d3200cc0178eb31d2a37d4283836b0d6d419602e901f20c540868328eab207e417c730863520da0174810808920df00cc32686171d29408622287550fc61ff4830902108e141b61ba905d1c2241ae1ce903ea0bb0174222851d20ba11c2834c7e91086419e3fa8f9ea0cb407c82f8e6100ba418e80b8088a0c317ac326505f80ba111411a863d1e9a09a4708837507363ad47f1852120bb1fcc3fc884110661d2c3bc8089000a0642821c01f01bd11be751805d088a09dc13f8e611ce608d431e8267201e0bb41668eb11bb218b423787f30fee210441d874b0ec603c400180888faf3ab43eb84831d56410c81f505b8c764166309864ca08f08c402d8fa58c663e92048c6510cd5023e04780010121410e2418eab20b2398402d90470e9a210c3f486ed1d0a40bc82150598c7608d48168e8520af0e6c1345055888600cc22d50538a2a14747088f4783763d1a828c6351f09413e309904d8c7a1932825c6d9073e3842820c74d10861fa4820847f1d2a110c019845b08b23fbc27b902f09de12b47598df51d6a368c1b5837f008e38440dd8fb6a0931b9c759502f888640ba823c08b208b00cc821c47f1d29410602d82310e9a1d4c421881b0fd21e9412f85e10c663ad423f8e95205f00cc22d8fef09ee40bc759836b1be940fe3708eb4a07b131c0a14f899f121fa281dc1ed030140be019845b1fde13bc75986150db540b624190298dda3aaa80dc1fb1c611f5e7568ea3088a017480d901f01161d543a987e310361ff43d2902d06ea40cc73087d71d0a0e6c1cc8eb51fc638423ebcead00ba407c045875310361e948168375206639843eb87550fc61ff43a688430fd211148148e111fc63ad481d862d1d62403c8178e72a0773ab481cd01f1f0940be374842f1d660edc30a869b068e) (ReplayFast.packedGroup 6 0x67e751846f1cc218d46b882bb088a015429880730386067c0dd8dd91c623aac6fa8111005e02243aa87e30ffa11c43a990488a633a8c2378e610c6a35c415d844500aa38442988eab0a3a11c43f98841102238c40e68701a07e1b6e75585c70a921b9c2778eb30c2a0dac36d45319c22111480f81c91c6237d40a49017011a022413a811d1ce6368c2988eb50a423f8c1bf8fe48a63041c2988555072f18e41cb453198f231dc1de82f1066d11be15d805500f201d46ec8e110c7a35c4751846f2089144e298808888df18f480f8e310222022429885150a423ad41cd8397a0c21b6215dc2bb1d4635c41cb90211d0a015423780791cc2407c13b907e88df407c74280551c2211bc7308e851c22407c2228055001a006403a8dd91c6204440fd80890e9a1d3c289884310761fa43c9836102f6078c21882268daf184c048436186c240c2289c44500aa1d343aa88430fc61fa43fe8fe31d6a122474a851309de116c342c5d91f3914c63aa87e30ffa11b6222846c872f3a8c02a839700f201cc7308e851ae209dc6ec8e31022240621cbcd711d4638441cb8ea3039e01547428d711c22052c73080751bb218f400d901f01121d2c420875f0eee38c40fd853100ea376402a83751fda0632298c265059a03d2289cdf51e523acc30684fb08b50e5e1cb81ce8a1f03ac0c943979d0a015480f83971cc211be13b808d1f2203da1cbc07520e5058e30b86151d2a11bc759414b84ee18d47c940f786ee40ca041cead010635c424380f7020e020c6b88ead1d46111415d850f091e027c755848d002200ac0208e951bea13dc0a5903502c63984034863508e21fd442187e9072e116a0a5c0831ae23ab407b82bb020e123474a848f0295143e75680831ae203dc15d8107037e072c246814b1d290a060348281206503de0418d711d5a121c07b4505846a3c921c9c50f0ace144a1adc0690a610a0680a87a682cb101416040f79d5a020c6b882bb1d46123c2468eab1d2a03dc0a581bf013e00440208df509ee26c40b189b309ce142c2c989b90e4a26d20b1c5150a363fdc0d9414b9d56020c6b88ea3088a3844033851d029608c431a84710fea210c3f4873b0ee6059404f802b008200fc6fa8da3029213dc0058163016a115a0b2c51d088a019c23887f3108220443fa88430ee607147fd8df51c62052401d84f702c6085c2a4414b9d463aac708851d00ce3ab40418d71088a39840a582350c7a09a40e28375073637d475a81491fd503de75680831ae23a8c15d848d1d2a123c755809d02ca368c01c8281206a398431a80f71ce604dc3428eb10c6e193430a8eb30dae3fba07bd0351cc218d40348da300721114184814120d60f141e38347080603dc1b590531d6611c48038fee81ef38c431a80691b4600e42228c771bea07c427b81e502ce284c50c877504ae20cc50b87f901ee11c428a81b085033ab40418d711d460aec2468e9502ca368c01c8099013a123c755844518ee3844033851d029618d423887f50ff2210c41987e90ee61de47f78eb31c62083c6fa836b078a0f241ba8191028e05fc0bc85051e41083e01c814909ee07940b1414b9d463aac708851d00ce3ab404183ab088a398411a863d04d20dd41cd8eb50a723f8c51c87f905021b7c41987ab1d661de441c81910f8e052c0a4835b1bea0dac52b41659d460aec04e848d1d2a123c7558c77027204cc7398e311bb2018c1c98e610c6a0b3c3658e110dae1c041e283c7068e05946fa814f0f0606cc2db841b041d05960318445007613dc7f78eb30ea611c43fa87f30fee210c420883b0ee620443b1816502ce1524004821701d91d4e28a851b1d6a1c1e31c87448e0318d41188375073a098475a87a72006404236bcdd900c641a2365c063088a14740fd8471031e1fdc004883b0ec603b21c9cdd91c623aac7518c77046a18f47a682691c220e6c1c9851d03f614e41048a2a8d0b01a409c81371b46376405182d91f3a19de07885df9fb61fda2edc61510450aee15d8e848a771fa4421806920cd140e3dd87a08577123c814420790821dda041cead0576020c103863b0fad14062ef85d906ee097a1b0c5010a0641b474a42078106041c103853b1ce642047308e31022204746ec8da306c23aac1cbd075207d0d8613b8e851d46017463c8c77072e3ad48448e110386176c31b8eb121160f1c1e2843308061c1c3818a650dba095c7598a5506c20ba41f945dba0b241ea1cbd0711d5e12243048e94840f3a8c02e80830c0a041c2ed86771fce0e5c7308e310222081c6ec8e112112208c75a4397a03e3aac0198e95072e41dc75a467780ba023433b87551cc21f8c3fe86ca8a6340447fe85308cef017483f453184623e921cbc63900ba08d41348375073e1b2c70887f30ff2147442088330e961de47f4408381063fd2042c64f0cc9020e042808309064072106c36b02f9020e3a9808508fe3a548408e6104ea39cc13b8e850106020483884831d5e3aac81787ef10361e9441a820d20e50bc61c883972011083631d810718f231dc17884350866083416682f305d23ac41f9862f0c9e1a141c8869f0cee1c0436a420d9f6a08342dd84c70a620e7438586d685e3120c31d8231020e116416682f105e63ac4317906104c20dd41e083c70db23c2c298876c88b3041c19a40858ea6420473082751ce6))) (q (ReplayFast.packedGroup 6 0x368471781e51be50e366d2838d1c253c96719851d1c093c8675285c51c5d15de2bb8e889e1b16f41084c7598e631d42c04f0b9c2a07ec71a4eb58b76082a759ce0703f6389a705ce0b03f638aa758c4a91ee91a160318d9b1cba3a8c05180ef0ec23f6c79387f70d0a3dd2757ce5f1d0609cc7384ead802220ca6f6cded1b86043c6c54eab83823ada751cd9b095239726cece8109523672742ce8514713a5616c84e104ba1e9c4024e859f0e1382739cffd14ad398625484569c87018c7184c7998f228e22bbc6e51d8915be2b785770995368e6d18e748187030c0144e31947218d41678c789c23053c7e081b3084237d62d88efc9bdb04640928d869bb303c47ee825c9b47146c73f4d7180c628e431a82cf04e631e63fe87a704b931de73b82731cc9213e7b085ad103d211e266884385de21063218266907f37b40f28d9a90770dd40d848398b7610a477e4833835e06cc21088258b763bf240dc119025e37423f9cf610b5a1fca40cc0692045205e3198f7c832709d40c9418f80ce063a40ac2771f2509ae0ee826a900708d479e46578df6195a1ecc03f07b11f96035881886c31a241b0416180b60582280c0650a01188622586208fc701a484147e1888a3f8a07bc06901ed079e0ea81e68403075c100420583ae081237fc6ef0dfd09261178248848708bc1214247845e091a0f4c1d503d107ae0ea81ea88ab110c22a44578886115a22ec44308b9080e0eb820284c308c4130425b8462096a238c44508e10976118825c8e0b1bc438247858fca1e123a1c7e30e851d9e3f187668ebb1f8c3ae47558fc61d523a0c81b0e811eae41c87aa8e7f20fc39f47c5907e1f123b7c8470edd1f7642787dc829b213c0a647c9909e1f223cac8330f291f7e41d88028f2720ec3c9475990861d6239bc8410e6d179641285e48ac7205c2b147dd902a158a1e9c7e107a51f6e3ee83d28ee31f7c1e9476f8fb60f4a0a6c76f02991cfe3b8814c80171cfc00547378e6e002a3a0c74100151d0e3a1800a8bbb018c2ee4a658a963f4a52bc06920650956119825494ab08d47c742458c16091251cc0691f3d286620c8e428e1701e47a6417583b605d20aac1df02a91a8e37c86a2852308dc14847098dee1c22276c6f70e15099e11a826684cb08d413241f183b607c20fbc1db03ed094e1198252849f08cc127425184660942131c23504c511a62258468868b08e41a2445188a213b2126c2330499082e0ee820a84230774108420983ba08221cfc079073d284e03c9034855b08dc156483d80ea421a368c4230da1038637b80e0906f01f479a483580c601a46e74829805217d413343d98272027a165c59b02fd0b1616283d90595207e2b484ce903304dc04f4811826e04123f7c56307a61fbc40c480d8ca2199a3fdc5650fe715a4265441f883e3c323f7c81f0fc10bde0fd80ee84d301bc11a8f8f0c860bdc17e82688fd30d1c0bf47d980de1b6a3e3c1fb14491e9e3f187a6871b07ec05180ee84d309a41c683f28ec71fdc41d876301dd1eee0f280bc8f4b126c25f439f846a0e7c79d426b846a09ac10447a18aee14f23bcc2cd01e11dce11a839b0c8e0992173c23504d2099c1c682e68db708d436d4653888a1dca22dc44308b5097e118825e855b194c15647778212022a041c0590eea020c2954753846a1d4a3bac02f01191dce28e84708edb08c47f8475f8ac6203441f88168ea70e64792473b808e00a2380c40308791b6e32390568b3b3e043af452b82920642294cf91010d148600480f08a0707ec07a44d1908620a2266c4cd0ae21342237c1f9035d0f26078839790821d7a1b0c29b0c1212b4042435f8a060c82178c6790f4e1f8c41b42e98b5e174a15dc29b095a02fa0cfc0090319058e42787d907a5020e3bc88330ea101fe756808300fe01dc6ec80711ae201ec708863b09063aac326906f02c5064e1188113059e023c7c8825a80ff020c02a8ead1d46111415d807f00da01bc0358e111cc2376431a819f091e3aac28e84710ff220cc3bc8e3103f6063c0c9814906ea0bc46fa41ef883a10f20cfd01b1ff501fe756808300fe01cc6ec819f08de39846b882bb00aa07bc83782e90fe621043a58eab1ae202240178df5207e3aac1ce82f1878a0dac82442e99d563a8c8088eb50c7241120f7cea3203e405c837808882c308c413a902480ff11bc708819f1d46398431a8d710576111402a807f1d56147423887f3108220440f78e3102c21c046fa4161805e05820f7cea30c6a1114755851d08e21fcc42088110e9635c482e808906fe00bc75a8df50db638c203fc46f1c22067c7518e610c6a35c415d8055203e38c439d807f1d6a14840b08df52002419203fce311ae21cec0948e73023a368c083901f08de01fc708819f1d46398431a82bb088a0154006801918f231dc17485150a5614a423887f50ff6210c40d87e90f4a05846fa836102f605fc0f7835f0b020bc41e384332012126c7d842f184620dd417883b904c20b341964161888a11c43fc88330ef21fd442187730292063c0c8821306ea05841a383c485d318e40cf82bb001a31e463b83971fe60ba4178810106610ba600d8017078a0f1c36c835f086617e480483f305d20a421cbcc7918ee0e5c1788fc91f62167477a843508160f2239dcd71203e11bc7518e6100aa418a298c69b0da5) (q (ReplayFast.packedGroup 6 0x28603f80a11bee129c0728549099a13dc7bc86131bf5039628e8e1d1bd218e470d864c814315142a38a01006b1fec2b7850a802f0184048848d091e01fc17b8a390fea1fdc3ac8fdb0fbe00d40508e331d2e046400b81391b4a028c01c84a901de02f410b8df6814300d403f82f714721fd47938091091a028409c80e50b8a151c7168d8b00723982072c10714721ff43d387f71fb618d40308df7093e039414284a9094e36a43098f790c9a36ac2f882d90cd60984195900a850b01846cf80a3095603c474d82d90c263de474e40e58e86367425484a70729028601a807f05ee0244243848f0eba028407281191e4a01fc54087f309b229fa072c75d091a121c2478081050a26ca050c07f14721ff43d387f91faa18d403087d7023238ac7028f251d5900d603f82f714721fdc3ef87931fb61fd43ac8f270ffa1114030823101221234247809d013603947198e97023200d4709838d03f603d407782d90142000c75d8ff51ef218147ba40e5813a01fc17b8a390ff23f543fa8635088a01841188091091a121c24780810a1e06fc0e285db050a04646f58e051e4a052401d873d01ca063a142c3ab061201fc2e1807f1bee274425284a1050a1ea45b3851d0a32145c61b8c3b0fb92d9e3f98a028bb738347168df10a3a05247ef450f813a01fc17b8a390ffa1e9c3fc8fd50c6a01840488487091e176c3eb81190a1d1f5e03f86ed1c56382c2e2846e8bb7121c04e848d0e86123c0dc807f0fae046471586eb0dca38ec2ed8e3c8faf28e43fa8f2716ce2dbc6f78e9109ee00ec31c87d708b52dbe03f8b670dd62dbc38385c513a20ecc3f989f08e0f38f43838e3a96df28e43fe87a70c6a01841ba8261059a0cd419884171e612d9e37286df1d1e13344e4c6151ef11d0e74086eb0dca3a7c2ed8ea0872b36a43728613104636ba17bc091091a121c247807f1c5e3a947498f2102321bb4741874305ee024c09c8da1014612a47948a2d00fe3a4c6d084a91f8238447a38395073a3bf475485650ae216f425d8b6f0d7e2d9a17bce2f02323c8479782f68e87121c2478ea50dda3a0c03f8e2f02323c8404e81bf1c1e15760fd846f9d6a1fcc4e9409180fe11bc3a18f3b13923994031807f14721fd43fb8f271fb63adc2458e991c6a3c2c08c80f501de3f4c16682d9000604e476080911e6a13bc75f855d094e16fc6fb49c99cca002604e806314721fdc3fc8fdb1faa00240e381cb1c2a3c2c6fc8e8902920ddc0c640099c66384c08c81fb01de03d4004818d04ae272279dc46f0ecd269679d84dc8e8711bc75587430ecf3adc2428ea688df26947c3846f1ec2399403f853f08a6124403883d91bda01843b34f61813a01fc71a8f0b0232408c4e7c07f1c6a17146fc84f71d6a274c80a89ce93a314fc4ef89e10a863d842c989dc88df14fc4d28f8708a61244038807f203a3994030823107b211ba4d2d01f13a226947038eb30a3a3fae75a8a2a934b018c51c87f71fb6269408381391fa73c2c7f549a580fe3f4c8108f0b1349274603f809d204a389c7038eb302322742812cfe32047071480d4fe388d63f8c70a8f0b1bf214740a4818ea043170c03f501fa03a1d0e732807f00da0f646f68063088a08c451c87f70ffa3f6c3a1501d837e406e3768e889f0f3a642408ea69bef28e47c384da93a3147475a89d08f7713dc22b401782321eec00b800d00da0e347fa85c909b51eee1ec809f1b4a01043dd8df6a00313bc0bd4035823200d40dc8e871bee1eec6d285c90862136c116849f094e078c8008eb88f7700ec08c80a309521eea287ce2b1c0a3c941bb850e93671d74706851d13651d76036875c9e5f3cbc1ec42f79b4212a4051810f1d4a38bc7908f2905ee010404f8f2f80da383c0fd89a485ef3684254803900c20bda794cda1007237cc79484f7017a3cbc22b42f79c5e3684051810f0eae136c79487ff03720e5c17b8e0ea02f108c1f94f35857a0cc201ac06d037e0f646d280a301de07e40d78fc1028e00d46fb474380da0f646d380a301de07e40d78fc1028e37e401ac0350e8526d63ef84e2934b26d479a89a4945b14fc7178e0f03f63ad43f98a2c9d5b0ddc4d9850f8a1e09821c7c38f03651d9e6d38f0b1c6a028c25485c501de1d9c26d480586d61422237c46f1b4d1d76756809e8eaf136c05e875d100911be25480390146043c221901708de13bc27b87571bf202f402081e31ebd405e221810f014612a42379016a0333c2c5128e34a02f1f9c22b4a258b8a2892237c3970e6e03bc0a3846e93933ad44e450158b5a1ad2803c061200e3a947188e74a00f400c72190058dda3a0a801c6ed1cd9206e40d8dc2a0030af406e4ffd9ee628e27fdc5bd1df9024622b845b093e129c3028ebf057a02427fbc59509713fd624f84a701b60af475c4ff38ca218827f8cf8709b93fb6306845a9f3f018c7188f9f1cd93fae07780a31b4d3fa675b851f1d893f9e167825c9efb3df40784a25944a3cd451d4fe58232046c7144fe38c6a3a9a26fc69501ea137c3b3c76710093f760fd8a269fa7046471a4e1b8c2e18547068e1b1f4b00ec7f74e1d9c26146c70e4f9f86ee0a02792cf251c5d3e4e19f81548a6318e42984f8f846a00a263bcc771d113e062ec8f749efb3f6c0054f4d8a3a147c7544f3d85de295279dc7df0fd53cd62d8820a9e53) (ReplayFast.packedGroup 6 0x7b40c8814702f10706002818d1bb61bb46e9418d800a0a1207ac00500120bdc1cf8de31bba284c3728dd2806b001417b8005006a37046e1809d01ca375c03f853f0b8a14745b340f3877a10da01ac0051b8602740728dd7001201fc0e0839f1bb600d46f140e5800a024200bc0630bba0b4c33b4005801200143ec80171c7a38d424786e11c65005e00480050fb2005c031807f00de04640c6848f0c7a284c13382cd01ca403c1ca80f30fee3e7423686c31c3a147475e40f380de18f413382cd142604647ed87df01e603d42e2838d09c1063603f8009000a1f6400b806300de03943218a5520560b341cc818d1f3a11b43618ec4831b04643fb8fdb00c23852079c06101ea384c0fc81bf073206c2002c0051c5638d424786ed1c65001603f8017001201bc08c8005091e18f42468267059a09ac079839f01ca145c0c68e971cea384c75c8061094e1a541cb87ff09b9063608c80630b8a1bb47368e811d16382c25384de81e7002400b8005091e1234135807f0232018c281851701e63a5c75e8e751d7218c425386951fe23e72079c5170b8a1bb47488e6d1d023a2c80884a70d2a26d43fb400580fe046400b8063001201bc130848b01e63a2474c8e77085a1b8c7628647073e099c8158e151e160b341ba80f50ec21d947ed8f271faa1e543fb818d044e3e740a380050292078c2ec8df908b601040e390008a07039400b426180fe04642818eb70aee1714323839f04ce0b347448e77085a0982281c8431d6e15dc323839f04ce0b347608e150c5a1b2a1cac0631cfe382403085df0fc10c762ba857f099509ae23580ee84c33854785806104561e543b240f3802e11ac00480ef80de211a072c46b099900d628d85c516cd005e00b8034815719540558290802f005c00480ef1d4e03cc802863d1c5e01bc50987d901c903ce004801701de3a9c29f8309013a1bb47418a13072903be004848701de406c037864904ce040c29f87530fb238547858fe9145503be004807f0236121c2408e99013a406c3a981c51e16273a072ce0f04d607ec7a68a2a80c3017c2814017802e00d601a8ea7091e3a9201ac485090e3ada00bc07f006a046400b8e2e806b00d473884871ced00d603f80090a7e01bc07283d900c203bc753848d1e9628b4166803481df01bc24384810c9238d46d38e9904ce028c01c84a9059a040c26d87570ffe07941cb8df901e63f0478540e5801201bc03f884300c2133404e800900de210c29f84870c92099c081884f13a6407478540618a7e3c842e28017890e38d2004c07f002e002440d8060814309cc07b406180120bdc03f80091b9e005c6e880911bae01846e185c51d09018634a868f1bba377c28b8de080130184031807f002e3f940048e591c4e3994247848d1cc639742e280a109c220043ff8f271ee63e742ee846d0bb239a42a1851708aa129c73340a180fe1a543478e670a2e39a2004c07f002e3f940308063001218d451c87f70ffa3f6c3d380e5091e123407782cf01ea028418e82611c6607ec709426180c628e43fe87a70c6a0b3c13083750fee3f6c05080f501e2000c3ef87f51e4e3fbc1c684e10b8a1464702438d8d2a1a3c1c6850f0a2e07ec71b451986fe1c1a287c5171c2d0e3671c81fb1c310c7671681fb1c1903be51c87fd0f4e1fdc7ed8fe51c5239d473785c51bee129c73c80ef1c1214740fd8fea81df18d403180a105b2145c73d40e580c201fc51c87fd0f4e1fdc7ed8635002e3f94031800901ca0b3c07a80a11e15039600b8e768143039407a406180c2397c2438e6480c3002403f8061091e121c7908ea5145a005c0048061091e121c73882cf091a01b401ac07f1e4200d47088fc10206293a01ace931d4a01fc7908df30fe600d47b240618ece018403f80171fca002405090191ee2171473b8f0b059e03d43b283970f2a1ffc115831d09c10286050800901de06c41e3841b104903be1ce86e11d8903960fc883b04c1028600b800918ee01fc71a85c50a7e175451d4009813a005c03f8fe50012389c050848f090e398c72f85c501c90286732800980fe005c7f2809d00c203bc0e581bf038a0024243848d072a28e43fb8fdb071a28e43fc88131faa1fd479380a10bb50e5603f8fe51c1e3c842ae8e2e801303bc0e281bf00fe0e547f18008872b03bc0e58eb701de06fc7b08f8681df01fc00b8fe5013a0e542478487091a401c7578a3901de1fdc3ef850f0a32171473a82731d0d146671482731c55143e03f8df716ce1384253850f04e61a3c7458e8d0a2f184c7bc450f9b4641c473c439580c231dc1ca8f9f1c6238548018eaa872b31dc03f8fe5013a1d9c4ef854513a10e3673a8e331c260b3c28140ef9cde35c47404017802e03bc17bcddb050b123c6ee40ef802e370c6e7807f0a7e17140488dd7106a1bb46e980ef050a370428e85d514fd0a166e185c500da0f646c38ded1bba12346ea84a91bed03be31a81bf038a37046df851d08e21fe4409854909ee37542468ddc8123121c6ee401780fe024424380171cbe123472e848f1cc6389c08c85c501de0a1404981391d46366c05180390eae1a1441f81f91f823aca142c0ef00fe024424780171cc6389c2e28119090e397c3ae8b670a3a381a077c07f0122123c00b8e631c4e171408c84871cbe0274072cb670a3a381c0df86ed1cb5)))) (q (q (ReplayFast.packedGroup 6 0x15c08480890e9a1d2c3ac8397041e3bba159c2b306c60932107c0631b0a04240518057041e3b1c1388ed900fa1de47a5420f80c63614016861904a20a4c05f847f041e3b92135c0631b0a00b4777826b1dc23ba441e81211db209c402d82771d8e022477186190e9a094c79383691de611fc2418ee508df3fbc775446d8c92099a22bc0631b0a0e561068ee8871b0aa41f9426b80c636146ac8d5504ea09ec76c8ec700ea03ba106c62d00ba00b4090820d1f3909a60888e5684c3018c6c282611d8e09c476c827b1dc23bbc13e8ee30062018c6c2883d1bce015c5098e250c7a3bc472b811103f609ac166826920560dd402f83658e960222135c0631b0a20f46f381111e9601f41358ee685ef20f46f3863d1de2018c6c28d591aaa0b9c03e8ee71cae0444135cde700c6361411dc057047509a6778883d1bce01f477380631b0a284c71282cd1dd204542ee87f71fb606e2130c0631b0a098476c82751dc23bbc15a806484c33bbc30c904c84771774106cf830111018e1b280628373018472b4037806e0a5c7b6419f80760d3c123418f8c46094a031c0631ddd019e2b2853680c7121c03140658c320942031cee91dce09ac7728065013a024c0338ec70086018c7708d591aaa124407786191db2094c0c78ee304e6390c6f381331b7a06342548a36831f09ac77280671d8e3bac22083671de6380c306803b0719019e13580668143139c7d9406780ce38947728e57031e018c770826d1db201bc777863d20560dd413382cd04f23b8c01e861100ca3ba40cf8de702660274050419f9dd61714032810703f6017c3c787e7045204bc22d8fef03c6380c2778ef3038a083202fc05f072e081c0cf80ec831f019404e8ee91dd6019c712806500c602840998de71cae07ec51240a19dca08ec7708dbd058a063414b84a91485019e7728065020e3bac0318ee100da019c0c782611b7a04cc6f38e571dd2171417b8ee3085a02843c887d304d208ac0f181f9083e380c0dc8394883f00f4308812f069e1fc41758246872b1ae43c1834706ea0eda050c0631dc2019c01e86111e4e1e7c097845b048e380c277834701423eda17bc2f71db21d4c509849085ef018c7708e4305ed09a6216822c84c3018c7708067007a184414b8f6d0f3a3d0c7ba820f89523ba20c7c23b00ca018c770803f012e36f41628297146504be27b845a814306e40df8ee3069e380a032c06501423bac0318ee11cae3ba42e2812f0baa2782050c06d00c63b846ac8d5500ce3b1c02182611dc609cc1ca406784da09e47778ed914263b8a032c2f700ca3bac7128de71dd2083c72b4065883e36f401f8e251dd6018c770806b013e019c76c806504d23b9c28e863508e21fd43fe8f270f4e028477181c51c0605240c781f91f6a0b3412e826d1d8e3bbc220848d1de63e94772406785ee01ac0048ef1083e36f401f80a91c4a3bac0318d591aaa019c28e862d08e21fd47938eef091a03bc31e8ee51d8e099c308803d1eea0bd424f80db1f5a1034161441f85ee3bac712841f08d6147429c8eef016612347728ee9031a12a44fd441f80c63b840918e56872b3bbc76c80ef8c7a1864815826704a6107c12840e58c4a094a005c75b0015018e13480e500c603bc76c42f784d23b9a031c3651dd6018c7018eef091a3b9401d84f7090e3ba47738a390fea3c9c22d84570c0a18442548ec71b7a010c142c2b504a1098603681bf013d018e03183651dd5018e02082611c4a01b40dc809f01ca379c1308e2504d23b9c031806d020e04e47748e571b7a171405182851db23cf477885dd0fee3f6c07882cd1e963bba142cdf709520bda134c4871ddd098672b8ee901ca379c7778261041e09a2130c0e51bce04640fd81391b7a028c1308269890e3b9a130c05f0a3a1d8c236420f8b8a04640fd81850a7e11ac23740e585ee04dc03582611dc609a476c8395013e072c0df8eeb1c4a083c3fa8eef090e3b9c31a80e4841f0984771806b026e0e5404f81bf1c4a072c77581c51c06395c7938c0b050a083c6de439584d23b64015804300823b1c70186111dde123c2438eeb1dce0e3627b853b08b509a641e8eee84c309841c68ec71dde01ac09b8043013e114c24784870c323bac7738ee904a2094c15a83471b7a063425482691c0606e472b8e250a72049428e89fa84d300e427b80f504d21fb21c6c26f1dde20f476c426184c20d962478eee84c33bac1b28e031dde20f476c848d1dca00ec27b826100863b1c308838c84d33cac1348166871b121c22d853b1dcd0d96020826105ef3b94135c48d1ddd098609b87e51dde20f476c8487091e3b9c7758e5704d63ff43f382851c0606e471285390a3a09841d583a506ee2b9a142c03b09ee115c22d849f0c223f8415a8ec684d73ba42298dbd031a12a409289da84d3079472b4261838a3b8a0e3c03d08b6091c27787e883831d343a5879f1e02091c7b6825d04be0fdc1a5828908221dbc3e58384831b12f42b484c2828f18d403482d118f103d601d87ba8123192407d826680130bfc4204005800a00240488dd6806b13bc1a3817c801300d4002800900fe11ac2668f3d103503960338652806b001400480e51bae00d407a8dc100ce06346ed851d03821f646f187e10ff23f542668bf717ea01bc3218f3d04d240ac1ba852b1b7e01041b2809f0282) (q (ReplayFast.packedGroup 6 0x26a2063c0c7008e3b940e3c611038d143e2db8efc8a073bbc237c3950001108e777842308de3b92261c0631b0a09fc089805700620b9c3a584891ee63bac23f90131dcd11be30b820e88473bbc0318d851bce07b4770811300ae000401984231de618342618ee3072a3b1c13d80870e9a3c9c3cf824706a6380c0e4846e8987018c6c28033000209fc173874d0f3e03c41e0442388463bba25ec1e31cae07ec21682268847272400043c380c6361401984ef08b5031e023844b0a0e00a423480c7030106560318d8504fe00c40898057010e1d343cf874b1ee6091c2ec86111dca018c6c2805703290f0676383958c323de20cac47f03290c8e023903a85f71894028846885eb1954148420f9ef200020f6c00105de190c77782651ef206e600085e90d0616e42118708831f00b402b877681df01341b6818e80c30da4129400180023bba02fc49f1ee900060318d8500be3b8400081291cad000e308812e80033bc40008ee700be3b841078003028e3b62001c0611dca3bc40008ee70c5a018c6c28003041e35646aa807501de3e8c76340ef80a203ba030cef100023b9c31680631b0a083c0198f848003000c02f8ee1041e3bc40318d851ab2355403b8ee900c2000402c805b1c4a3b64047874d0e9e11fc79387df1dca06e476380ef00920e546de41b99dd208d403b844d057206e46de8e03015240b2030cef1041e017c77080631b0a0184701802f010e1d2c78081511db21d3c3ef874d1e4e000c77480771ab2355423f8ee5072a36f40dc8ec7009203ba0dcc0631b0a00bc30884c280c3018c6c28061006606e2030c05f1dc23bc40018ee90d1e01dc226820f00c63614045874b0e9e3c043df87df02a23b6411a81ed1b7a02a402380610052053c71241ed89ba12a40dcc47f1dc901860c28ef1041e017c77081511db2000c03b863b00c2099a0a8c62f0ed90186023805f1dc23bc40018ee90d1e083c6ac8d55059a0c841918293085606e472b842d1dc6054417d806082a307b402380a900ee1134789802902a205a40b683f305ea0ea41e141b981f63f22001c05f1dc23bc40318d851bce0b4c08980031dc612f4780839707823b6450981b91c49138626e84df8fbe1d3a25ec0031dc60f540318d8500be3b840898057041e1d2c04543d580c636140158031005e3b1c70183c98c320bde1b382528007018c6c2805f1dc2044c1078ef105ee000c1e4874b011d0f260318d8502260b4c02b83c8878318bc0b040f186a203c217bc05f1dc23bc410782d300c63614089805705ce1d3c3df868d204d0b9e031808b1b090ace24f823b8c223dd2078c60f048d017e1598ec71dd2018c6c2805f1b7a00b4078820f1de20484045874d1e4e0ae411d8ee48573184475842b380c6361402f8dbd04d618ec77384bd1de218b40318d8500be36f4016820f1f0909ae30c864c847711fc77381ff8c5a00b40908f84832b3e7477340f180c6361402d80571db220f46f340619db218bc12e405f9dd2018c6c2805f1dc6018476c883d1bce045407886ed1dd503c60318d85107a379c02b820f1de21224772803301161d2c7b985dd09063b9a030c20f1de2018c6c2805b0c5e01846f3811505b209743d18fdb01e2000c0e040619de218bc1078e57026a018c6c2812b134e216c42c80a900c6361402d8ee3102a023c712874b00e63c047fe825d1dce0b34241810503a2065439d405f9dd2083c77880631b0a017c21984351e3a395c345812b0b92018476c805b03fe379c09a89e50e1e278a0ffc62f1d2901866ac8d550c7a20f403084cc80bf3ba477880631b0a35646aa805f056a0ae4763803103fe3b6431e883d00c2379c7738115047507fe0318d851dd2017c15a8ec700620a4c1078ef100b618bc13580631b0a016c018874d0e961e7c780824304be0d1c1ba83c080bf017c0ff82b305ee0f5476c42b380c63614015803104a23b1a135c08b0256395a0ffc05f041e3bc40318d851ab235542f386191d8e00c41358ee700c207fc76c406180fa0b9a02fc20f00c6361402f82b31d8e00c41358ee707aa3b6441e8a1300fa379c7128f4b00ae045472b82cd011a167403043d5841e3bc40318d8503ff016c31781c11bce04d419682cd1fae09720e0c62f00b6045416c808b014f3e4412e405f87ea0f541eb83ab041e3bc40318d851aa6355c006802b009601240238ee51d8e380c308826b1dce18ec02f8ed900b618bc046874d03821e7c0c2824707520d1c1e0405f8c2208bc22180631b0a354c6ab883d1e9640ac5098de7059a0dd47128057022a0524046874d0e963c9c3cf873d040e017c7ba845b048e029c05281910b4e07fc25284f306961fba135c20f1de2018c6c2805d0c5a3e147ce8107022a1ff41968de70f4e0b3441e825d1db1083e77880631b0a083c0158eef04d636f40258049008e3b947638e0304e209ec3088ed91dc220f46f380571dd20454044823b0e9a3b9c79384c3825e115a135ceef0056018c6c2826b1dc209d413f827b023e3b647718ec7142601447128ee500b202243a787df1dd20e560318d85023e1a3c25484dc84d73bbc015800d00c636141358ed904e23b1c30c832f072a3b9a25ec11d1cad115e2418eea84d7018c6c2883d1e96379c166805701460424130c08907921d2a107cef104c236f40318d85005a115c773826b1bce) (ReplayFast.packedGroup 6 0x36f476380a3048e0d3427140f7836603dc0a781b11dfa16ec0d8414f81e203dc77181bd1cae3bac09e81ed00c636146f3805707aa3b94019808b0e9e1e4c3a68f271fde3bcc28c845b01e2053c1e18457038e151c1d8822c827b03c40318d851bce015c1ea8ee5006607b4045874d1e4e06f47758fef1de614641e18457029e06cc01a874b1e02031c76c8d591aaa295c12d81931dce0b34770844d00f60cd409e80c3808e0c8c0c08f13018503de77180631b0a379c02b83d51dca00cc0f6808b0e963c040638ed91c4a03dc7738eef039e3b8c0638ed91c4a0ddc0d98de71cae08247ee41b39dc6379c0638ed9044e395c14a81b31c4a0ddc0fd8eb5144d06ce0318d8507aa3b9401981ed018e3b640d990511dcd06ce11380631b0a3b8c72b829503620d240fc80f1029e379c02b83d51dca00cc0f6808b0e9e1e4c03d81b30a5a3bac29583b104550d26078814f00c636146f3805707aa3b9401981ed01161d2c78080c71db2295c773807b08e606ca14ac0631b0a089c6f3805707aa3b9401981ed01161d2c78080f1018e3b641ba83a50842295c0a78ee700f611cc0d742279dc6018c6c28de700ae0f54772803303da022c3a58f01018e3b641138e2501ee3b9c77781cf8906073a113cee300c636146f3805707aa3b9401981ed01161d3c3c9874d1e4e03c40a781bd1cae3bac7f78ef30a32115c1e1852b038e10c411641e38bf21ada0e3c0f103c615a40c040359dc6018c6c28de700ae0f54772803303da022c3a7879301e210ac72b81c7081e105c20d803503c6089c11681fb1c4a15740d8c0f1029e018c6c28de700ae0f54772803303da022c3a58f73018e3b640d681b100f61454773863508e100d60318d850856379c02b83d51dca00cc0f6808b0ea21f543a68f2701e2031c76c8035052a3bcc3068fef08b63bac0de8e250d5a11ba14ac42b01e2140422b80631b0a379c02b83d51dca00cc0f6808b0e9a3c9c28c845b1eea161c07883c3006a1d3c3c9879f1aa6355c7b6824707ee0d2425e8227045a168c0fd8e25029e06f40c08eeb008e13c46de84a3052a1fba25ec29308ae018c6c283d51dca00cc6f3805703da022c3a68f270a323dd424f80f1078615a405d8181208636f222bc51900c636146f3805707aa3b9401981ed01161d343cf84bd01e1071e0318d851dc6395c2158de700ae0f54772803303da022c3a787930e9a1e7c79380f10986071c22b814f0b7e08b40f18035037a3bac7f78ef30a320f0c2b48181097b0d1c25e456980c636141ea8ee50066379c02b81ed01161d347938f750f3e03c402680471d8e36f405d8f6c89873b8c21584c3006a395c0638ed91bce15a471283a504120ddc0fd8ab68ad3018c6c28de700ae0f54772803303da022c3a6879f1e4e03c40a781bd1dd63fbc779851901de0f0c7638247068e0604023813c8987018c6c28e570856379c02b83d51dca00cc0f6808b0e9e1e4c07881e3044e08b40fd8e25098615760de852b1dd5130e0788e571bce07ec712814f00c6361402b83d51dca00cc0f6808b0e963dcc06384c31db1115e0318d851bce015c1ea8ee5006607b4045874b1ee603c40638ed9038e053c22b84c394723b9c23a84731065115e07881ed038e018c6c28ee31bce015c1ea8ee50066022c3a68f27037a3bac7f78ef30a32116c26184568a571714774451987aa3b9407886110a0303bc76344e38fb61cfc39e44c380c636141ea8ee50066379c02b81ed01161d347938fef1de61e7c0788547075e27bc25ec24706da3b1a22bc5470a8627c40d18a02838f395c77180c71db2379c71283a504120ddc0fd89ca806b018c6c28de700ae0f54772803303da022c3a6879f1e4e03c40e3804d1d8e184422d8035048d071e0318d851bce015c1ea8ee5006607b404587510faa1d343cf8f2701e2031c76c8457068e11bc712814f1ebe071c2778ec708b60db43068ef288df0ddc1db445780c636146f3805707aa3b9401981ed01161d2c780874d1e4e03c40638ed902fa1ae42778e250a02116a1eac0f1009e0f241ea442382c61eb415243c981e2031c76c80631b0a09c413b8ec71dc60f2477743d59bce018c6c28ee9022a0f54031808f1b090f56777874b1ee6031c76c8a3908fe3b9a1e0c02f025d0bf62818ec685cf1894028825084d30d3c12140f181e2380a0f6c1ed1bcd03c677780631b0a031c76c846f1d8e09c40178de700ae03c4134808a841f170c27140f18e963dcc3a68f27018e3b640788a391dcd03c622b80631b0a00bc10786050c2e03c20f6c06304d23612078c12f1dc9031e0318d851bce015c00081ed1dc2044c77780c71dc60f544e48ef301e2380c1e082c584f6183c1a980870f32091a078ceef018e3b8c0f68ee100c636140ca8ec704f603c20cac04d079103c677780c71dc60f540318d851bce07b4770811300ae3e2c0008eef018e3b8c4e48ef30c1e0f547b6842303da3b840008a3d061e28d417e8eef018e3b8c5098e250846379c72b82090f8d031e2118eef00c636146f381ed1dc2044c02b827f0a063b1c01882e70e9a1d3c7938793018e389426181951dca0d1c1a786111c060f0c25e817c818f01e477780631b0a07b4770827f0a063b1c0188de700ae044c173874d0f3e03c477986151e4e108c11a8195068e0d3c701814f018e36f41628297027e))) (q (q (ReplayFast.packedGroup 6 0xac3c78f6c8e7f15b42bf8707008a13041ed83ed058e0bc439c86890c9e1cec39f87430c1609143c7c79b10561dc63b286648e8701143bc8c708e7f0114344873f0e8631c239fc04504da1dc4256873e8ee31a2458c47398e7615fc2b68be719061dc45d98045098233dc2568ad504da1ce23b8cbe70afe076c2b6827b152e1dc4615804f0f07130467b8779895a2b523b8c77117cd0bc638383db07da0b1c2bf81df03b615b40f08f45009a13041788cf717ce30ac256829b0eef2a743b8c1e518cd1ce66508f4b1a7d0bc62b6857f03c2077c7a284c10e0e010c1ed83ed058e193c344873917160bc43b3cbc704ce18f45ef42f184ea0bc239cc68905361ce43a1c4ad16311ce614d8b9d0e721cfe64682670c7a33ba39cc2d104ea2b42178c2d10c5e016c178825c8e0f0f6c1f682c70eda1c1c1ed83ed058e077c2ba83e303c21ce43b8873b0e7e0c0c11a802909da24c4387892c8e7f1cec0ef81e10e7e1d0c3b38d4b05a2327411a88288ecf1cfc3b3857f03be15d40f084ab1a461324168844d1f1e32523a1c73f03be07845f18be70d120b445e38235125200a239dc7430e762f8a3b8c57f0ada12fa3a1c29705363202169c74305a60b3c65047438afe15d42b6857b17f20b44604473987b60fb4163857f0ada33043a18bca8e0f0f6c1f682c70afe15b43838cc117961ce43a1c4bf18da0a743b384ab196d1ce61ed83ed058e1db2383c3db07da0b1c3b683e307b60fb416387430e720c04383857f03be15b40f0877705361dc439f8029089613043b384ad191a0b3c5ff4777978e2ee45e282cf05321cfa3b8c70705360f6c1f682c70e0e1ce41f18743060223c43a181df03c21de414d873f062624a43bb476d83be07843b647398e0e0f6c1f682c70e8615fc2b684bf0e721dc43bccbc704da2f140328bde8ee3077c0f0829b0ece1d942558f45192a09b403f4739898e077c0f0877105361d9c3b284ab1e8a3254680807f0c6a01a412287390f2d1dc60ef81e117b21a543b88bc505321d9c3b2844b0eef249c014477183be07841198f4500521d944ba476d84a208cc2f680288ecf077c0f08921124600a23b2c7650956129c5e8476597b212b467447638eba12343b0c76104da09ec5cb476198d609d45ca475d98fa09b464c470787b60fb4163874303be07845f18c9d0e0e00a41198c81052e09b4478470787b60fb41638be30afe15b422584c119e61c1c3ae8c808e8715fc0ef856d03c208d4014844b0bda13043a18be30ec209446404761889633cc3aec29712461d5e2548d1e8e8715b42bf844b09821d0c14c869312511d0e2f6844b0e860a6c49184ad04a231c23a1c25117891cfe0ef81e112362464014473b85322f12383c5ed04a1185611286148d970da412746c3817607a235cc223134506a60d281a900511086225844f097106ae21085b703563d6a2f9c5f30bce1ada342c58504421952105c5b7033a082a153c5b7033a3d6a151c2a707960a8a0b9c54f02e519de2d987a109a519561fe80b703d1194e30a89c3042e273230ac22104362a4a2fcc877043a22622f4c5b90e11177e18582890549176e2cb85d282e705cc28545d1883a161a2cec64704c90d66357835882ab13ac0aa43c98b2e101c77a841d0b5e0f2421d458788060efc21d457780ea098a2b4c7c506ad157620e843a8a8f16d47ab452b8c3e0942113c3fd044e1abc3c2884d08dd078e30d81e30cd514662f98ff88a07165c174450182c61eb415044f18b2e3cda271c5b91ead130e30f824e897b0f441ab40cd819a3c8a251c289061e0a92237c6630b1a1bfa22bc49b097110c627285430a4503ce20b80f288570cac21e43d5877e10fa1e4c1c90ba10f0e3e6878a8763190c13243a580ea0c120fcc40d03f10d361388ecc83f3165c0fc4349858e0b0430f8252867305c41b84323880a0c9c11642fd84ae0e0a16bc7b90f9d0b562d8819a852b202427e422d883210f2115c33b02c5089e1fb85870176057c0f542098c46093a0fcc0cb03e907b6026824c839f186412741c7849e09342f3800d04cd06f62cb81f48373105c1de843a8367184401b41b180ae044c043419f833e1e64047419380e63bfa0a7c63504b904f601b811f1f1503de2ec825c81e30bd41f94063811a372c0474035806a0004263806281870b843dc877080c73b9c77485031d8e000401a80091db218d40318d850062030c72b812b1f09031e27d8fec818700d400080631b0a002476c827105f9002603a8008806b018c6c280c71db203c401a827107920134763403580c636141ea8ee5006603c46f38057000207b4045874d1e4e00d406181c91dd63fbc77989c91ddd030e77780c71db2018c6c28de700ae0f54772803303da022c3a58f010186097c1ba80350e9a1e7c07881951d8e0f143088347048d030e01a80631b0a379c02b83d51dca00cc0f6808b0e9a1e7c07885d91dde06547638247068e0f140318d8507aa3b940198de700ae07b404580c71db23bbc314874b1e020dd412d82cd0372193201ac0631b0a379c02b83d51dca00cc0f6808b0e963c043a6879f1e4e110c0788157018e3b641188d531ab235546ab8ee3006a06cc07b8375074a0e8c1a1825f14ae096c09e818506720cf42ec8ee7059a0b3c16a82d708b63bbc226807b1dc213bc241833502fe3bac061804d09e2) (ReplayFast.packedGroup 6 0xa74636804d182a010c5cc802b1eea1fac3f8875b0eaa001c08e8c52800f022400382430179014e2b6857f08a6130401b8bcb198212b4304870700560f6c1f682c700a6010c0268b99197a3dd43f88755010e120c6598cb700ba04840444087982a114c2b6857b010e32ea029c56d0afe114c260803717963304256870700560f6c1f682c704f22e6402983a7173231b42568cad04fa2b521d3c4ad0c120e9c0dd8c3d18a6016408e905f1ee90e9e2568a4284f3076c54e8041182a090e0f28c528363114c13c8f771ee900de38383db07da0b1c2bf856d006e2f8c0d884c119e6090c5d780430e76026468f82f1824e12a44f3426b890e34ea121c03707b60fb41638707036233cc5f1802b048632040268d3b19e6090c640826b0c3209d48268c9c84d733cc1218c810c32309c031874d0e961d447938f730faa031c6a7826b1a1628e464e863d049e1b2c815834719b60aee1ba842f076d09ae2418c2719e634c43ab80f4848709ec0d9879d1e860ae468f41b197c6014439d8045175e047c0288c8104f600ac2328463011e1d343a5879f1ee63db4121860f068e34ec6a7847f0912342c69890390d6e1a6c6aa40378e0e0f6c1f682c70afe15b401b81b1053609ac02284c101320aec6748765024e279a15dc29b095a279c56a831f163102fe051810d017d09ae383803707b60fb416381b105360f6c1f682c70afe15b425f8ba50956049c15d41b18afe15b45c5804500860104260873b17be1d942478bbb17a215b42bd8bdd010f142c27b8b12806f00dc383802b03be07845ec8695025a021c7a28bd10eca18244d28f74810f00dc1358bd5010e1c1c0158bc50c1609ec268879d074e131c0d88bb884d700dc04387070cae2ee45ef863704d600ac089805d01161d34793879f05e22f1430584d085e300ac0ef81e11e8a0bc2135cbdf04f609ac5e246578056117433c82750cad19e67c286350caf00245e344d18e763db45e2445d825a2f621b0c4c71a0d09263ce83a700c500de2bf856d097e00dc08f829b01020f6c1f682c704920aee0a289e6849312ac68d40378e0e092413d860b006e1e6c3ad811f053600ac15d80bf000e04f215dc27b0c1600ac255876508fe04f402e8d0084f3076c54e856d0af6057c5898a430ab2142a133cf8901150926124829b01020f6c1f682c704f21d84133427985361c1c1ed83ed058e15fc0ef856d0af607847a2804d0c32130413c82bb0d9614441b08275191a304c65284ad09f62c4a1b0cad515b6197456c42bb8536322c66682750ef109e614d83db07c60eac13f8439085e2b4a133c69315b109260438637023e0a6c135800901020f6c1f682c70afe15b425f813f00fe12ac4f340878e0e004c00a83db07da0b1c2bf857507c615b41f4857b0cae099c1818087049209ec13f836104f2320c69f82bb19bd0d861f4857b178a2f7c5e782bb8c3218f436d82ba84f315b42bf870707da0f8c1338087049209ec13c84c1060a0f6c163811f0eca0a6c07d89e685d7079463042bb8c061b2c351427980a22f1463e847f18e6083403f42498aea15fc1248279175611fc264427984922e2c14d83db07da0b1c1f18267060a15fc2b684c1173a12b407d876713cd09261f683e304ce0c1407d870700861cec2b6857f008a13041ed83ed058e0f8c1338303010e0aec0ed85750af6092439f8bd104f233bc66687d91426123c67e8c3f19da14dc28f8a9f162a02e44f5424987da0f8c133870700861cec2b6857f008a1304020808706060b3401583db058e09245e284ad13ce049c03f42498d1209e43b286090c9e076c54e8665104e20b441788311e860bac33c845d049218a4315815f2056305c1cd8c30857715fc0ed856d17ce2ecc14d80450082130467b8c2b095a1dda043c3ed04ce0b34383802b07b60b1c04382bb06c21cfc14c860b1eda1e6c41584d11766011467b44d18e7e182c14c864f0d1219943b380450ec90d861ed83ed058e0b3415d857f0ada114c260836109a21d9e5c58127174913460218bc5024631321b0c60900560a647b6879b10560d843bc8be686c31824229864f0d121dc215dc02b05761a241b08b8b008a010c5e8873b178a18241908f6d0f3e1ef21b0c68905360c843de84d10f3e0d84122873f8e7e01440228b948e7f2e740218c70857715fc2b68be717660a6c0228782810f099c166870700560aec39d80870c163db43cd87bf0e720c8434486951a450aee1f682670e0e0f6c163857f03be15b40f08f4509820aec39cc12d023e2f6215dc1e103be3d14166802b05761ce439f474387323f6239cc68903c2077c7a2808b0e9a1d3c79387bf0e711cfe5f38cf705361de215dc1e103be3d14003808f0e9a1d3c79387590f7e1cfc5f382bb19ed1cfe344873986420a6c178cbd10c121d947ba408780561cec5e28c83023e1a2419087bd0f821d641d38087000e02fc255807e84cf0bc439f874304ce0f6c1f682c70e0e1ce4344873b15b1099e3b082670c7a31f23a1c73f05e21d0c3b0827b04ce18f45d547438e860f6c1f682c70e0e0bc439c864f0e761a2430582450f3620ac33284ab0eca15fc2ba84c908fe346a3a1c73f07b60fb4163870705e21ce4344873b178a2e2c13d83db07da0b1c56c473f87b60fb4163870705e21ce439d873f178a1d0c13687668e87182c02286890c9e)) (q (ReplayFast.packedGroup 6 0xe6a0adc46b07b60fb419082c1028a002c12480070afe15b41d3852d085a10bc25d875d024e076c0ad8099137e276c05d89d482b71d740ad442f8eba01140adcc7d052e056a216c00707b60fb419082c100161b5c2468f6e874f2f1c5e2826d074e3dbc2468bde874f051c5f3839b8dae2f7a190c14503c2077c7a2857f0ada12ec0058249000e0c840f081df0466010c014844d0afe15d426483258a2e2f7a190c1e103be08cc02180291e8a187c1908c8d0086076c2b6857b18b20c942208cfb04a60d9c60c851103ca230427c8cef091e33b2192cc5907b60f8c21b8ccd04e610b447e4321824e12a4434809d111d09a61f683e303c2077408284c70605051664a8bd9001609240ef81db0ada15ec0f0814504da09cc68d807f19a208cc7a28043032a11040148ce9183a349428884fb1182079462e41458016001c0ef81db07c607840ee8c5d028a08cc30f80430052094c45988d5042a21fc77d88fc828b2f64005824907da0f6c160807f052e05140adc1df03c223c44798028828b076c0208c1d03ca2a5a09fc46b0a5903d6646808784ea4142027c08b0e9a3c9c8258f7480170924005804f000e020e2bf85750485018e6418cdf032a30aa027cbdf1756341c39c81df03c2013c63e8f450929013e02e802d04f6412c09e400b8492077c0f0844d010e08d4014802b028a2f7c5d58d1b0e72002c69f868f01ea3d140278c7d184609ec14b847d1a5a018c3a6874f0f3e1efc134832119ae0b3441b837507320e6c6228d470a3e020a07ac249028a346c0058d3f0d1e2eac39c8bdf03c2077c2268087046a00a40158cef095203d422e8c4481eb07840ef844d046a00a40158bdf1a3612a439c875319ae09fc07a400b849205145d587391a362f7c0f081df089a021c11a8029005615fc0ed856d001612ec67784a9017e31f40268c23001204fc17589c4817f1dc433c400b800e19440a28bdf03c2077c2268087046a00a412483ed07b618747a282c118fa08bc14b866f009e308c5d5873917be00ac0ed849f08ce131c09f8c0313d2270442f8057014602fc0ad800a828b001c28b81e103be11340438235005200ac124857f07da15d41f1856d0af611fc25d81450ea611b424186db060a1c3429b8091064a1ce41d38d231a2e31042178d28874f15d42bd853707c61c341d38cf719da33f42178c3e874f15d42bd853707c61c3421c8bdd1a7212a41d3443987c615d4386843917de356c62584a90d1e117602c84dd09be022221cc3a709522f9c5df842f8a3e1c0c50443a793f61afc4ff43258aea15ec29b857f0ada12ec5c58ba5173a2e443b38ba9176e12a428f89fa828b09240a28739090615fc2b6847f09760f6c2ba83e3087217341d3832519a2337c6668cd509521a3c2e18b6a864b09fc047827f03b61d3c3df842f1a461a34192442f8d2e1d3c3df827f03b60c962178aa716a602ec19243a78ada15d42e68bd917ce2f3c5ee868f085e170c5ab41458906182c5d440f589c2018a043c14501ea2e945c5845d089a15fc0ef856d0af607841d382331e8a00a425d8b9d009a12a45c68483010e2ea21d3c00708ba14a432886130afe0fb41ed856d058211fc1d3452981ea2e5c5d2845d04920fb41f1830317660b44347847f174a2e2c2bf856d09762e742548b2c828b03d45cb8ba51716117400382490afe0fb40ef83e30ada15ec0f082730ec22e6c7a28195090612ec5ce8b8d0a162ea425484f70a2e0c0c5d982d1165503d622e82490afe077c2b6857b03c21ce407a827504fe1d845e38c9519163d140ca8483097632342858c13192e12a427b814513f103d6124873908ba001c07a8bc700b6195c3ab808b0e963c040a8851717cd06ce02d852881eb092439c845d000e195c28b802d089a077c0f081b3046600a4026877700b6022c3a6874b1e4e3c040a88d2319ee30ac25480f5090634d23bbcc951942323434784a909c2023a3b2c483192d06ce0168765192a323463581b30ee33c7c15c4765805a016c045874d0e961e7c7808151190606cc67b465788fe117612483ed03be0f6c0f08bdf1756346c64c811f04ea1d9469f865719de3d141608c7d052e11744ea46578eca34fc02d8275023e00b4254808b0e9a1d2c7938f011eea17640b086568ecb016c13a811f005a14a62948150827704ec4eb475b84fe335a00bcbc71942324400b8bf88eaf00b40198bd08e7f3ce4334473b8c5a3e12383cf0304b91a4e018802d178919e613d81b28caf131c601460b8dda2e6a296c57f0aea132200bc0a3021a005a22ec4c7027d018e047806308b9134626886430c7e32a2268cd5b0c8e3282232c53f03be15b42bd81e1195e118c60a850b09ee2254448802888c7077c0ed856d0af605ec40281788493092465e445383be077429681ae876f077c0f085ff1f850e9e25d866a84f3077c0f090848493001c05ec0bd20b109162418243a0b218dc26440bd8afe15d431b863b0991021e28584f715e1014e2418cb303fe32da01bc1df07c60fa40ee81af036e070c1d1400787b60fb41638707006e33045e58007195e014c2448cbc80a701145cc804f182a32ec0288c6d053a00ac0ed85750af6014c13e827108c632f46568c890db6284c31e8ccb0a6e30f4815851f153e291458d815f07762c3a029c2490489001e01b8bcb19821c1c30484ad00a6) (ReplayFast.packedGroup 6 0x2f8c09a80b500d62ebc0448c81006218d47c2812b18c902d62bf857503c2077408282f309910006044800717c615fc1f683db03b615b40f083090586000405a80df0972030623f8d3a816b00040448c81000e2f8c1f683db06120b0c0868133175e09ec083804b008e33cc6138611011e1d3479383c11a62120c69d4001811232040038be307da0f6c18482c3021a04cc5d7827b0062041c05a81df03c2342c060805d011632743a5823500ea3dcc014804b008e33cc24a8c270c22067c66d8a13188e002436d87e1000103060038be307da02241ed830905860304086c57f03b615b40f080dd01ae012c25c40c1811232040038be3020e04cc5d78031010d02d60ed856d03c2005421080de8113001c5f1857f03be076c2b681e1046601240448c9d016a3d140148cf3097211347d580df1a16041c15a8cc1018204cc5d78033010d03060038be303c201242bf81df016a08cc01480bf889a3e6a05ac0bf0afe15d4265800717c601240ed81e1016a330409a82b501ad02d60358baf011232740968275011e022464e80b50e963dcc15c8d3a816b001c5f180490afe076c2b681e10972037c15a8cc1018202d462340c1817e342c0448c9d00e601b46038baf04ea390a05ac00717c601242b6857f09723eac0838cf3017e01540448185021a301c0998baf023a125430c80b504a502fe69d8619065d02262bf85751ed2022205ac033032a0da46138d4f20be031a044c00717c60124119857f03be15d40f08029089a132c0038be303c201242bf81df046600a4226857500121322003c0b3021e301c04480071939022612f8baf00b602fc0878c07016a09dc69d8cdb0c32022403b8d0b041a061a044c0bf032a309c30c825f175e00b409081df03c23d1467984a918ca0794044874d1e4e1d6406380c11a9e0a4c36540b5817e08cc12f8baf0242043c603857f0ada02cc25f81df03b6078405a8f4519e612a44808a99005201340c78c64816b00b402d808b0e963dcc780874d046215fc2b680b3097e076c0ee807700e6342c62384450c6a295c238818b03122ae454880b50e7902fe05f8d3a800f01d400382d985da01d4421842c817f043c60380b3017e327441e8075001502fe64080bf19e6097c5d7827104be2ebc02d802d0242022c3a58f73057311fc51c8d0a817f097c5d7802d0242043c60380bf057233043f8883d0eaa327402d826b84e2022a12fc10f180e15fc059857500d6117400382f304d61322087c57f021e2ebc2ba80e304d6132a0c7c1e5184d043e071857f016615d4087818f1ece002a0c7c10f01c615fc2ba84cf01c615fc2ba82ef0642132a087c02d00ae043c051857f0ada02cc25f8c9d0462097c623818f04ee34ec1388cdb1902065430c8c2708ce05247be84450886342c26f8cf2831f028c0878057193a0b646a5802d031e1d343a58f271ee628e4685846d1a75137e2b6857b00a2189417d847d00c3018412983670a1911b6320847f0c9a33cc3028eb084bf3274016805708da063c3a6874b1e4e3dcc51c8d0b09c23c0412f837509bd13862ec8d3b08fe3ac467944df8e963dcc0ef81dd1472342c03d8473036d0b6616c862f1bb111b664e80e30afe15d469d8271190218647bc84ce88cf0b640c3cf791a9503b611883971e02097412d80ed0bc2061c39b445d83c207740358811000d10b62bf857506421322178c1db03ba2bbc54d8215157505160ed81dd05e2076c0ee8144874f170c4f043618e321ccc4fb435f83be078404c809d00520c960ee85f911110c8603e846c85e30bc44de821d138d0bc6111821513a5092664c82751979052e2ba856d0ba504a62bf8575099d047664e8c471a16052c66d411785a20d7c0a8410d81c60c72085c10d0016045c5e5811d02162e640358bfa822f04a40918117171601ac5dc410d8016314c5e0810d023e2fc40358b928363076c0ee885510ae085443341458ca627ca07dc5ed0bde00a204bc70b1889002e00380fb0016145c68d400b800e025c2bf856d001608d41cd84bb01f6145c0048249028a0fb40ef83db03c233bc2548039063a1134014804300820b0463e8c23052e18440d8414581f60c9400341418052113426540fb8282346c0058097046a15fc0ef857503c203ec021832081f709240058097028205142bf856d046a0e6c25d83ed07b60f8c160852d08da0c145ef8cef01f60bc2190c029089a13220a2c293028a056e021876c828b0e9c5ef41418afe002c2ba84870991025e005824907da0f8c0f081dd064205040a2815b060614b4082844d012e121c3ae409783be078404b88f50051025e04b8a3482b705040ad842d06c105160a0815b0492051421681410492002c0ad8145090e14b20a2c36119320b4469f414187b60fb419082c10492001c0a082d3028a10e660182cf193110be63582cf17e905162bf85750dae3dbc23f84ca828309240a083e307da0c040ad83db06420b040ed8145123222dc14b80bb18e624dc7b7847f18f90516124814107c60fb418083db06420b0400580070afe15b41cd84bb028a1d7456883a7852e31f20a2c57f0aea05121cdc1df03c2112c0228028828b1b5c267414187da056c1ed83210582002c003857f03be15d42b681e117aa11342678141005201141cd4141828a0f8c1f6830104922f1c5dc811b059e0504430439b8976))))) (q (q (q (ReplayFast.packedGroup 6 0x2eac6968c2317be350c67784f70c1a0f043f68f2b05d6059a041c0411756010404c80c1001a01d46018083020e04240868bde8107046402280410132020c6228d2d018201f4683851d18fa00c402c85128183046402280410132020c6228c7d006234b402c86db1a8e03041b2851f00b23dcc1cb82072072341c1908505059a0bb41ba8c030a420642060c0410132041c0a28c03022a346a041c1df0aea15ec0ee8079073e0e643a98533036d01160208083008a335a041c04101da020c00688430181020e0418baa8137026c5ca8b9704de2e6a08cc0410afe15d408e8245023104762bf856d01da0adc0248051031104662bf857501320b6408e85750afe3d9c04c410d83b607840c340c18aea15fc16c84ce813302645d540838106335a04dc09b04fa09dc635409b991609c46374099993209c463e409780822eaa041c277193101165d5827d18f90106020810d0182020c0ef85750ada07840228097090e123c2e7814b023209bc63d807f0b8a050c0958095013602d4014809917e904662b685750b9e325c64a85c5192a077c0f081430256025404d80b500522fe404cc11910d9011604185750ada011422684850112173c04c809b02550116022810c828b07840ee82ed0209011679e852c80830434041804507b60f8c66b815d17fa01ac05f804108760cda020c06b017e07740f0810503b60af450c81450082026c5084041979e01ac05f81450082305c0f281db0136268a0a2c145013d0576071815c830f0af406b415d808a335c2bf8575090e132a086c15d0219056e30f82bf04a1043604183e3008a0f6c21b85750ada002c01f810d013e174c0ed835f043a061a086c00b007e056c04183e3008a0f6c21b81df03c2063c0148235021a05162478144831f020c1f1804507b610dc2bf8575089a074c0c781b0843b088c10a821d118d088e45e821712c5074e0ed81dd03a5063e05f84ca830f076c0ee88e1115e088c472414583be076c2ba856d03c2077404e85cf028a061c0a18029031e2392041cc610106413c6274083808a315c139826f010507f60ef81e112a2254c014409798fa09bc64c4083989a03046294045808a025c041904f046a077c0ed81e103ba027404d8279005240ac1de8c610362074e0c788e1043e22ba0c7c213043222f20c3c1db03ba18540a240838106121c04b8083089a01140e58c611a5a02740ef85750ada07842e7809b0052050c2e28d1a8287076c0ee886b024b231410988e28107025c0ef81e1063a02fc04181251e8a02d40864125808a072c0418490817f04cc09b800a812f0254022c57f0aea01140a18125008a077c0ee800b007e09e40ad8097091a123c2318187035e06b41ce80be830f15ec2b6850b0aea173c61a8c41187e310c60685c51ec9025e04b810c82b70afc0ad4125824a01142bf8575028701ac038806d188a145c26941258afe15d40928143029715fc2ba813709950496022814b024a31141ec845317be34b42bf85750ada120425d85cf1a3633bc25485c514e104960ef81dd0c26208c05f81af07b22efc2bf85750ada1934246848f04f212ec6208c3f1886173c04c84a9024a171c4fe414b808a077c0ee8c3500da06bc0d6839d017e3182060c04301d902fe2ba857b090e123c2994045817e061c05f803f01821944022857f0ada12ec5e08c5918ba052c2548c670aea0f8c276868b16d61c645b940c1817e03042bf80450ada00fc0c4c4bb0cd9061e2ba856d0ba602640954143816a132a060c0bf008201142ba856d0182174c0958143091e31820a1cc0f18b215b42bd850b18be13dc62e89b114f6136453c412b83ba076c07dc5d71f4d030605f800d007e002c022857f0ada0cac25d80bf0082010c1ed83e90cce186c7cb40bf81821f9409583d9013e09e40a180fb0c9a07840ef856d017e00a42ba831d090a061a05fc57f017d03ee0ef81e101f5061e2e7832518c1050e2bf8575065619b47b78481099504ae03880c10fca0c72060c15d028604ac0c285750af6027c0058133030e0434243848f0a6a118c060800504da119465d41878afe077c2ba81e1046a05020a1c12b02ba0e6c11a814282bb15fc2ba8f6a828712343b18cbc825715fc2ba861f01da094415f8f6b001504363ae8cbc81db0adc29540c18af615b42858575030a14d464b8c91191a304c28e84f714ed00060008d1e814b03b43a540078a7608ea000c0070182000418e408983be078411a807d0051001e000831d011232046798611007a110c2b6857f09720004603822f000e2f8c5c481d303b607840868107030e2ebc02b812b0116043c3a6874f05263c9c3cf879301be08ec22d8247008e129425083f7184e13cc1a5815f02ba1cf4052814318ca0c2421182a503fa1eb411485c10fb9061e1f683db03b6078401f81390586037a095c001011232042bf857504f609c46608c9d00fa0472086c56d0afe12e46798001180e0224640800717c60fb41ed8575021a3eac14982c3001a00fc5d7811500ae043c1388c9d023b210c267410f8c2200f47c58f6c80030224640800717c615fc2b681e103ba00046608135021a0a4c08780770182041467984b9059a0bcc176803d0c223eac6a58c9d007e18bc5d7827100b61c1c7b6410f800e2f8c0008cc1026a022464080b500d62ebc03a8c9d04e2342c0008cc1000e) (q (ReplayFast.packedGroup 6 0x1742bf857503ba041c08a8bfb1f6a132416682ff008a322201bc04b0afe15d42648041009632cc02e805f196e01642448caf0066024401b8ccb0c62014c7c281dd020e04545fd82ff1f6900de665863103be077464487e3187a00dc28a855508e206b43fe83750f4e295a048cccb012204545fd807500e632243f18c3c812340dc665405380b2017c00080411796014c28b8cc480bf32dc000804b1966017402c86130102010465d849300be042c5e5802d03fe022c662874f0ca21f7c2e18667093e136a02fc0010006012c659805d0082076c0f0810d096e037c7d58293057e041c636808b0e9a1e7c8258f6c809711d422680030112322402d8059008200040ef81db03c2002c014810d08fe08cc6578c6d0c2202343a68f270f3e08ec7b6802b893e04aa001c0590002413c001809119660034005804b195e01246368611008e30540158059008200046448cb700b6017c66281c117f609a4083808b0e9a3c9c24183c119750246006800b00020164048813e818f0b3402240978002145c02c405f801a0244005400380060034005800100b2024429640458c6a31e2001c00d00160164022848300b618ec0248047009600ac00980150002184c020805f0006304460e812d0116043c3a6874b05263c9c780823b02a2127c36b8c2a8007016c024802b008200043ba874d0e963c9c7808151000604b404b83c11eea31ec69a849f021e0a4c36b40978092000430880911905000e03f80031a2d024630986510cce034c334405f80b601040008c1918e233a4096877503660b143a58cf719f63c0432886030d3633f43198161098e2ffa022c05f00b200340058049008e012c02080010aea0f8c2b6857b0906142c048812d19d2307468b809709ee145c02284ed1a4634a43818afe81230164006800b0092017c241804b00560104063809101da023c3a68f270dda33340018c6e81db33b463d8cd50c22067a048c57b0ada0034005804b008e142c020800107da076c1f185170a0a0c84182809113ba26fc0af89a707762762063c059001a002c02f8001008e120c02083ed0aea0f8c2b68c1d1842145c19083050b9a02441d3409799d2307403f8cd1083e345a02fc059001a002c0248047009600ac0208c8d182631ac3088c95025a023c3a68f27025e1d9202cc041197a016464c80c71a0e017c09d86350201017e02c8c9900b6025c65e800100be020c63e40c780b2326402d8097197a03b46778033008200040ed81e1018e003403b813b00be300c0458c7d0e9a1d2c15f8f271e02037c7f3849f1f01031e226809703be07840638c7d0466012401440c7812e016464c8cbd0082016c0768cef006604ec045874b1e02054469f874d1e4e02040ed810f04760a4c24f903d01b9016604b8cbd01da33bc02081dd0286113404480470092308c63e86110276067c0638cd700b231143a181c3011e34b43a68f270781031e04b8cbd01da33bc0a1844d0112012463e8611008e308c01980410002022c087874d05263c9c3cf8f7508b6031c123849f09de350c1a381e2828703b4040849480bf03b46778611006601040ed81e10276022c087874d05263c9c02f80de827704b468d40ed808200040ef81db03c2112c30e804b096e11a406f8fab05260afc0838c7d006204ec64c8235011200a4683805500ea01e40458c03188a1d343a5879f1ee63db42ee87e10c1e34fc6a384d101d904ee01881070102016c045874d0e961e7c7808f6d02a217643078d3f02c2350c60184ff098e125a089c113180104360ed81e1021904ae14980de823b12dc674410d8056043208cccb3046a01d47c281df03c200ac0198029089632ba086c033006232bc63684b7057e037a080c02b1f09025e005810100ea025c0858cbd1a0e2f7c64c802d010d040604b831c81db3fcc6a140bd97ea177464140a5980231045ec8c95011e00b405182cf0149025e65e800b00ee01f4020843907c6002c03b83ed00fa0c040858081027501060008041017a025c12481010106002c03e80bd012e0404041800b049201d40764101997a09ec63e40ed812e15fc2ba80ed09a5025e05e809681db194405e83e90af60924076810104f6341c6018c7d00ba044c30f808300162f7c00e800d005a028c7ca825306d21a8c3b982cd04c1040605e8cbc81db1d6c65e4017802e3222041c04902b501161f683e30ee60e9436d4041800204640228041209e41c404180ed02021b84654410184e21b8464340ed992e09c463d409b989a09c462740838c260adc07680c1009241642f88f6f0cd50106309904d00820464309808301362e445d48b970aea0f8c1f4857b104614dc1d48bb706fe147c0e68a5c813701040418b91172e04645d4861307da15d41f183e90af6047404d88230a6e0ea45db837f0a3e2d1c08681fd0a2e2ecc3868b4b0cea2c9c0808306821b25444a980410c26208c5db811903c200343268bb506d617cc0b583c481070104041810d0136047602680ec821b046430981df0aea15ec0ee882303760434231800d035e0cbc2994083810604362bf857508fe090a060c05101d9020e0208b8d02322ea42b6857b0a162e7427b80411752184c2ba83e30af6208c5db864d0a2e18ec5d9870d174214cc28d870316e90116000811900820114041861f01da0adc02680490d9600ac028824f068e) (ReplayFast.packedGroup 6 0x70c7ad414d88e613320a5cb1f017a2ac2095c12b166505263a3878c81ff03fc2124145882a08120a1c2db07a20e2a0a0cde50aee3b2a069c0eb082a034a09fcdc90aee390209ec7b10f0104ee1258fac826316f40cd412f901e1992095c0eb159501d640180751ff504a64c289890c05047632f8b1681b73bd40fa804701b5046e5948aef0622371c08ccaef16522d142bb810e82273d1c1b9410f84ae0c4471f410d86820fca085c5eb0bce1b62080c40906ba0e3207bc72316ad03d61ae83f281db109c59240d38b4e0812063c049050902fe0c585a7040502f62c88654814b0b9c1288043093101ee038807a80ab168402a40a389ce05ca050c2250d71025e2058338812b054c1c7409383b20532025c401009500f601e823a81230ffc237408f883637d2044c40703e5021e028825480f716f4070804f033618fc36c407188360a9a037c4bd053d01b62c786c2806f163c01b40638ad607da02cc5bb00af03e477e40558a823c3a027c5bd08521c22025c59103d1011626b8130807f18641644037817207a2015c4291e19005e25784b30b01001e1c483cd070d00162cc849b0141000e0038003000a2ea42ba856d174a2e4c2e785c5000a000c5c9804107b60f8c21e82f0800b001400b806b017d005e0028041012600fc2bf81df0aea078404e887d0281001601f80410002077c0ed81e1000a002c7d580d700b2127c25b8293009600ac11a8029089a018c00b885a805700fc0f081db000a002c06b829300023eac25b849f00b201040ee802b1f6a09a41668055006e0112015c005001600fc00080591f5612dc02581e103b6035c149849f00820fb40ef83e30602005c015842f10c2218c014402b8082000401f800500163eac24f84b703c2076c06b8293009e00dc2438cee802f00ac01b8016800b00fc0038041000215d42bd807100de0254035806d0a6a269c0858fab00b212dc002804f83c2076c06b82931f56127c00080590082012c02b80378c22013a003c007090a00da02fc0cf0ccd00de003800309062eaa003c007008215fc2ba8037197a341c02f807b1932132c031c57f0aea02fc03184c880f7017c0f081dd00d2390c60180bf018e041202fc06f00d632647218c02807f003401f800a80b3076c0f082bf01ad015e6728c8d1c862ffa022cce5008a323202ac57f0aea15b42bd8c7518d601160348044809f00f4076404b98da32bc01e804a806f001c0018baa800f000c2478b99008200dc003863720b2000201bd04f000100ae674811b17fd005e03f811b17e9001e5d08bb3028e2e5a001c57f0aea000c04b84c88007001c01b800300b201040ef85750ada0784226808908fe11d4014802b04d2041c02b801719d23164241805519d9005e226808903c2077c0148233002e00cc045874b1e020544263804e802f005c64640578aea15b402d8c95189e120c64b80558b9e1714485402b889a000c044802b00b6015c5fc402b87c61134001808907da0c0401b805f03c2077c23a8029076e001c02c847f00562ffc6468ce9059e1a5c49e402b8466016423f844d0006022401b80410066022c3a6874b1e4e3c0400b802b093e08ec7ba842f01ed00ae0208003089a022402c847f0466005c019808b0e963c0431d803703b6078406f8293021e11cc217825d04b618cc1ba86d9190d005e0ed81e118d6005c015810e809f076c0f08c8319ee00c4087808b05261d3406f8f270565005e6358c8d0062099c11d400780f601040018037000e002c085804f002e015400080590c262f54016808b0e963c0418e8075192205444068d0e80f7002c02c80770002145c094404f80aa0074680808900f601dc05240179ede127c00580550216001c01b8059008211fc2448bd51a0a00b4045874f0fbe1a5c1074007800601640ef81db000e00b401780170eae1a4c5dd8489032a2f745e7808703020db4027408780b2005c003802d005e2eec3ab848917ba1a4c0ca8bcf0a0e013e3758bea802f000402c8003000e00bc018803308d600dc30980410afe15d400b807f18e230440968489096e31ec23484ef0a0e3214265805d03be077462685c5011e1d2c3a88f73102640442a48c870dd6145428e8c6f187201cc1ce81b6802f020c0004007827e005c23580370002016430980410aea19443338669093e12dc14982bf019e013c7e78063010e04b464a80070239021e02e810f01e9018e0f081dd05fe01d4082405f825a044a027c05d00fe31c4096804e80a700747d040178002016428b805d0082042c04587510faa1d2c7b98f010e9a002c22280370006000402c86130afe0fb42ba83e30ada15ec0298305002e18f403c8f850bb2178c3168be71812312409e80a3017a1cf4129814904ca0d1c15d806280a7042c005807500a5005e235801705a6053a029c0871f0a18b4650404b808200040ed81e101b2035c24f8293057e31b430880ec806f32dc001804b19660164020805f091232bc01980370c72024413c403780a6016402f8489195e00cc025857f0aea00dc06984c900360074000861300821944301869b0cce19a4664849f05260afc3068c6d01db3dd478f8f6c81a7016402f803700a6122465780330006012c659805d008215fc2ba83b701a6022c3a58f011ee6206464484cb0082012c0008cb301a6016428b8cc50c5a0462069ccb71966))) (q (q (ReplayFast.packedGroup 6 0x1bc00282a9056e0ad40f58327080a050420e810f065e0f142f48141083a062408786f7013602f408483f30d3e0d1400882530bce046a084cc4f02122fc208dc1410b72043c34f83450db2054c2758555041d04260e68150817b107437b8107003202f41f98bc108ba31740908b928137107437b81dd20b601ea002c141083a17a40f582a3021e0cbc1e2814100de0c9c20e818905c21bdc083800503be06cc31c85eb0c2e184c36c85b508e63f3c08d810902b6026c5c9410982120ce208dc4730aaa06fc0b041098572042408d42b99b8609c46e2415b85724022002c1eb021e0cbc1e2814100de0c9c20e818905c2101437b81070b723d5c31f867b098a131c00c80bd000a06cc28b85eb0c2e1b6419b85550232056c7c682c8800b31840878107003202f47b180048033007c00c8104800b0a8c728810706820464002833e8683041c1648f8d1ada048408dc11b1b150cfe7da90090d3e014a002ce51021e041c2f586d9000a19c4313833f096a0b247c68d6d0242365219fc5810f4a13ac1a290088673358c6b78d6b1ac207342568b6c866f126c25c818d0ada40220efcdcd039a077a197c1eb065b0ef47a942e182821074087804f01c216f441c8f5b073a131c1e2814f037e056c24b41eb8282041c0f5823a849f014c01181048477109c19a4229868a0fca0f5c14100de0706202855c82b741040d940ed82a602f2037c06f01ed02f634f834480df3d4c0a0841d00de161c0768b41017a0c02076c141083a3d4c037858701da2e045598b2104760c6c1098acd009e03842de88390d7619cc0cd8f5b01c62d3c0c2813f166a0564584807b047a17ac0d9824f1ced04fe19d83f903aa0a2420882e101861ed43db855f0efa1ebc3e681eb053e0d3c1c240ed80de041c05e87231ef502f60ad8141083a3d4c2c3810701c216f441c83251eb6002421f81bf00f617ac0d9824f043a0702037c141021e0a8c037813f16222d0455183ff0cbe02f405b87810f62177c076413f854604fc0878229164208ec11e832d1b1e3f44714432d8282041c0a5432582b20cc2114c72300df043c0a0810717022cfc58f806f087e052e213833080df0eac03782a304523d3a037c2a3027e043c5c08ab1167e2c7c0a582f1080202dc3c0877f0d561ec43e2806e863b07540eb8a94860f2a941098ac286032afc1098aa285ff2a6c1098aba85f32af41098aa084530c7c11e865f04510bd6326821c85e32c1c11e8b1e8297052c5c042eb8d522cea0ccc0ff033200a2171c6450d390b7e14483f70edd0b6e2038fae84b70fec37f411d823a2db459086611701047612d865d0239096e12d8b1e85b3187c33342d38042006c08242cf8d5a2dda159c41d056508ae208822a858b1a8427583448577159440f42b9868a007c00880d8808b0c5402242b3880a10f20a0cf5502810ac62b487da82b30384179883881270564049413d8c76180a036c4a3027a01b20a0c141170102b617c80ac854b186c39f42a383822c22142c61904a509e617183cf05bd021e04386211d1d09a60af835884cb0fe42c5815f03cd02fe20980be845302dc11480bc81cb014407242618efe1f141aa425f8022006404f41e38b2210040f1804a83bf2cd40758acc8323077c0c88adc84bb008400980d8821f09740878b81084e050212ecf55084e043a12dc66316d5092e30981b282c316cc0b0424587860e02086c6f90219056e09f8ad706362c1a09fc317063e2c7a087c245021e0ee41dd8a68821f091409f810f078d03de0ad80f6827f04fc08383310496095620e87008497092c72340ad815a0bd2087c13f020e056c196810e849709141df8a88848b056c122424986de188c1b84245848a03de07b8b5882bb16ec0ae424787fe0a947e686fe848b10fc083813f0661025e04b83df0b0d08162cc84b8831f10543c387b3040a0b842cf818e84871b1427285430316148a0f1c78503c508ee59080b7156508be2bc856b0a1508a63c087b10545067e0cf8e4c844716f4788411b84e2363208ccfb5001a3eb2087cb4515de2ca408c811b021e03ac1318ac50333066475a421d9cee0d346bf420f88e614d20fbc2bf03ed061e204835d030d081e00a802702f507f6321868283230c4418f8b32816303140584173880200da09fc173027e10740c8413f9eaa04fa0b9c173084e056c0fe8b5b0e1e04fa0fec17308120c9c21e417382e606460ad819083c7213437f418785620fca0b9c173030d07867ad80731df905de204817701a207c20efc31506222c1a0ecc5b3099106de358837280c7102408082b506ce018a0b9c173027e041c19a83bf036d074e12b8b4c839b1c8c09541c18e462c1a0dbc723150906ce3268f790c723c720d8c67309c506be0d7827d04ee389a0d7cd6704de35920cfce4504ee35b20b9c17308b106465ab8723027d063e33984ec827f056c5ac813f077e2a1a0c3c4090879050638b8b84827f056c5ac8409027e105c21d413f830e2b3409f815b16b228645a78b09166a054407583110766050209fc187169e2c240ad8b59064e0ecc09f41898762167478e418782b62d6420d8173881210ea0b5c773076220dc131857702cf01e433b41618ade14d203ac5bd085201d20a8c151169d05761ef833f01fe3bf20adc7270e622e0209fcb35159a0544075813e82a32c2412b8b34829f) (ReplayFast.packedGroup 6 0x2bdc37b870f15f101261358c1f054a09240248af115ee054c7bf4249983e0a94135856b0af21444117824918490a9625384a91852020c5de42498dee2be42a68af30a621afc619404984d6307c12486f90d62307c23586fb0df20f741f5823306e2094c00a80430092180c5c78495177a07fc31b8c2c84930f742b583eb0af2187c3118249185230bc28884a715e22bdc3578ade85472be43878af684fb188c13e42a199361aec1f283eb19b20e8c13b837915d50a4637e8d4483fb1bec37b82ef03f90a1e02682f684870a1c0a98242850f1b746a2428384ee411a13ec6f901de08bc358426b8afa15ac25d8083097109861f783dd049a094c30f82c6849f07946314117827a08cc312811d19360b9c65f8275022d092e2be856b0182062425f42438dc6336211dcbad027b08cc30c813c823b1bec37c844d0239054e37c836902a5045e14981eb00b632fc3208d4104762f8415f8d3d1a3a1a240968116847707ac3208d410526016c65f811f022e1a3c68e41839ce6060a09ec6fb0df2113409e420f80920ad409a8fb0840b1be435841f7895a3dd20f8c6230d6107ae37d86f90466112c312860283bf181c27a84a708a906060bd85870301074e20381f0839b16c420d8f5a83231a3c08b4031806209aa0c4c2b505cd061e02d82750115060e31a8f9882c738ac72082711ad105865398a470176287a0aec15d1aea360c1378d7a82bb057413e82771ccd057674582711da5056e35f85268237076c0c3856b023505462d38242812f0efc04b406980d2205a056cf7118c20abc63180ac828b03ac0a241418ae615f4267413b8b6614d208ec6490c05046e204836703ed044e2568d9281f308cc07c411188120b0c09d82c6821f15cc2be84c881f308dc16140f58cb2000a061c0c31af209b46b940c384f609d4731400f8bde17f4337400d801e003408240ad86c603d2055c6f7067a405a050c5bf0142060c4d740a388220bf2048c0f9107101b605d866100d9007e00f8113167d021e20e815a803f050421385b9021e10743848087003e06240488407019a3ccc21d832b0cda04741e280890146046c39181511dad02460a0841d021e056c0438141084e05740a084270b7210743848f570ce6043c02b8087003e0244189801f0282109c2dc841d0e123d5c339810f00ae021c04883b50d7602b420a80ab169e2c840a8833b05120b7416b838281571c8c04340918d762b5c56e830f063a2aec54d8ae915ae2b74584833b08220a2408880c2803f050421385b91eae19ec087841d0e121bdc04881db080e3ccc0dc843b06560e4400f83f301560a440f881f5001e0b2a048c141021e10740ad808701220ed40438141083a02447a883bd0e462acc590823d02c2058c0e78fd103da36dc0f28dfc82c73a241258e8b0d2201fa0b0ce2b039e39320aec723166902b63918acc81231c8c58440878282109c087841d1666021c55880cd1e662e045b5830906560fec1788b1f023a0a2415087b110961aac04840878282109c59985b91eae043c02b8acb082a2c1c20e87090d7619cc0438b4d015a0eb419d82fd0f9e1ee40ac8b1f02b7101421541598616056a043c141084e2ccc2dc8f570cf619f420e8709150a0ef40dc840517021aac2c88b07076a26141788b1f06160a24043815916d6047405d824682b3126c0ac8e8f0ce20a94102410f800a043c505415b85120b720acc2e709863f440c6414f82be0984132412b9ef218dc7de41138e462d02088c3f90dde164432f81630a0221141a8825a81870c3c14483f903ae104419d86ef0b22197c0b187db018614043bd88450f9a096c1c2835303f63c2204dc09b05b5043e3918a0c80af16ec20d805680c70cec16f400581ee018c0a0841d000a043c2c38112800b050420e8005080e10f40a0841d084e053c0c480050b721c247ab86bb0ce6018c083833102220eac77c83c50112028c095811b0e4605445b684d71da904ae0c88b3302562c1c56580ad169a2cfc20a827906760b5c17e414f865a0442051c0a3029d054e31186b2829f1a6c35985e70e89046e08d82cf1681046e35582ea814719c47e3859b0145044e7a88f148223050400280f1880e1572076c2d3049e180a00fc01f068603c2056cb3303a62c1a031c00500c60b6c07b407b81a205bc0f8406380f6050402780e10c7e10a42de800503b61bdc08384071e263ee441c81e11eb6026c1df832500c605dc07e889b073a06a40ae87450225026e02784071f7210a42de8f5b073a20e407081db0dee03b41f980ad201241e40f84005800a03da03dc141020e056419a4005800a01bc0a0841d080a10ec191843d07560c2403d82f90bae0bfc0dc8587060e0c0419d841104ae026c08887cf07061aec36287090b6a2b1c1098aac82231eac3dc8283022209e204dc1b1028101ee0a0806f080a107421d8323087a0c241d5804f01c216f441c8f5b0d7619cc0718185073a026c08d858700f5046e52f8a4f04ae042613c82d7000d01ee0a0806f009e101420e843b0b7a3d6c1ce80e110720f1403d814f017a17ac26381b3092d026e0278405083a10ec2de8f5b073a20e407180e10ce60c8c21e830914762ba454d8add0b0e026c0ea841116122b8414386ef08020cec0614005800a03da05ec1bf1eb50016002806f05660502008c043013d00160a081070476)) (q (ReplayFast.packedGroup 6 0x32406781eb00a2112c2b98579046611f4019810f0c7e14f40d480730cfe0412019c0090c4a1be4008845f0d6215442aa847d09120b9c2be856b0cb212fc06a80c9019e092c0f580e500a2112c1ee857307ca0fac2bc8233006600e431f853d1ebe06a41b880fb015a316c6288c551c862fca01cc57307ca192c297821101f6318a019c00903d6189422586fb07de1be42b983e50af23e5432383050a7a01e47a281a704c500462a682fa80130024029832100fa0294119800900a604743028049027a00e40088cf1197e00cc2538f75025a1a544d240538092002409e80390022014c6788cbf193600cc30484a7025a022c7ba40538092002409e8039002233c40198609094e3dd43f587df00a61a4426e4053801204f401c801104d604540908c05041e2f8201dc2d100750126004813d04d6065469e40098012342401c800919ce00cc008826b046618640248d0d0c12129c7ba87eb10560194149808500a63442042c687010901960048ce70022012468684a7007200cc3048f750fce3c0430c84430df61be411981cf00ca005430186390c7a023468a8c931a260a0c1b48cce807300441358009046600e430c813d19ce012468684a7021e014e37d86f90c6e180c37b80528073002401c8d08809309ac0ca403980721134008826b0df60fbc37c83e5046634f46788bad0106187c0248be1023a180c65f84a9193619040938d4106060b444f6809d149900e6226801104d61bec37c856b0af208cc01c8bad19e2350425386410c06188c6a284851a5e142427a8d2f0ae615ac63185cf0b8a2d82052c84305da050201ccbad00860044343864f19e2182425380a5197e029c12880c7052600e45f040a78c4612146a2801119e2129c30484430c9e09ac2b585791a5e142427a81df12e21f9c05388210c5e18ac3758c9b1a921f6466c40a789ea1a9c5b240a599e209ac2b58579090a34bc05286231a8a142427a8b62814b09ac184867307ca08cc08e80a519363c6c1688b2c811b18a431b86390c7a344468a8c930c9e1a64118882081173e240c3403b84ea047c02d80a7030d00460048d03027a3472004c0090022347201cc12f007100462358395021d002615c839500220b0c15c8011007609ac23581951a7a022c0468cbf00121a5464d8b7104e6125466c84410521022e0ca8d3d0c1207f464d80ef041e2f8429d803880a725ec3878978802309ac37d8cf10c32022c6788ceb08d61bec2be85730dee0044343869519f232c431b868305e6132a008c2b901de1964678861919d609ac37d86f9046618dc301801117a612ac4ba401199e2186411986f90df618dc301801504a609440048c8f00a600ec13583ef0ad6031c6588275173e04cc0088f07022103be235808d8afa3eea024c6fb0c3e0adc337403b807633c401d826b0df61864024808b8cce33d2024c03b04d61bec37c82330c32012467f86390c06244c480865d121d017631b810e809300ec30c8ceb04d61bdc12484ab17a6031c6588695161a413436086bf0306323a01dc26b088a1bec37c86f70466012401d808b0c1203bc30c805d094e2bdc48088ff15f23dd430187e70c5218dc31c8af50d0e196c6ae86bd10410176077861901161824024803b02ae09ac0a9820509de08bc22d87f10eaa01742478ba680bb0174046415382ae15ac2bc85111a4e13ec0bf8afd0cba2bea077c08b0092055c135856b0af203bc31185111a3a351425384fb15e103be0458609009200ec13584450df61be437b82331a3a129c57b890111fe2be47ba8af50cb6180c3f386870c523c046a088211f2a18fc64d8d490d8e295a045c26b0df6022c16c8d208117022c13e804902ae022c117826b08d6054c2498491032a0b3a045c04904d6022c0778153036a183427d81951a7a0b3c0f641958df60b620a9c4a915e213ec6a882b90a2e3512077c6f903e1022e024815704d615ac2bc85110a9a054c311846b0df615f437c857307ca1bdc1f5808b0d7603bc4848b050d822b9c1d18f95099103be35d86fb0df20f9437b83eb0d7e1b1448b8aed0746032e7ca810e8117188c37d86670dee34f42988034809309ac37b80cb009212a415140498196012407785790ad6022c284826b0dee065425382a2832b065415f41b59aa2020c5f6419589de03bc0ca81b5091e0b2c0f680830c1a35420f6c6190596020c0638bb1198601740199055025a099a0dac4a715ee1bf415740cb809203bc69381b51a39022e024846b0116032c24a80ef1a4e06d60ca82a48197022c024804d04d6032c65c81ed17b60ad409c824d036a05c406e41ed811609ac02482d31a4203bc69384ad02ff2bdc3548af081970134184817f06ce07140f680cb04c105fe0778d2719a605fc3758d1882ff123c68e40cb82fa05fc065825e807300e40fb42d381de349c30f8287054b1ba4669408b809203bc13586fb054a129c25482c30c32022c33382cf8c321bec37c82331aa22f940638cc3059e180c31e8637193e051c6a642cf920a123c27a8d328117186407786fb0df208cc1658083018e35445d88cc30c1a0174019812d01161d34793845b0e76353431b86030d52244a165c6190df6199c5f242c38952129c15fcbe1010634f215cc46b021d0abe67189010df61be41f283eb04661864301863d0c720e8c6538d5f06f22b92152c26b0493) (ReplayFast.packedGroup 6 0x41614e829b1c5103fe626829d000103be4a686ad12f90396354894481ab0c5c06a40d9886a3c4a06ac31f124d033e47880b71161032e399872512d103262d984731f9d03060c583af0d8a104c78240ab8e4a2d42054c4070b2e06f40548ef480b71b3c366805a81530734008808e814f11cc09d40a58b5e1074384408d86f60ddc76840819c460de470f4079920e249411e8946808f199c33482bd1e7d00460548047002101a636c80ab0da50046008819280cb00440cc4061802203fa02ec0111f51016e008860280530044014403180b600c2028c26d193500ee273854b0a1100e67248d6d04ea3912019c419064e3c6a013c41d1e39008e0e581bf0a7100761ee843c802b12a42538d96802303240308011003a032c00a85f50bda00cc348864d1ca900562ad889e8023007403080cb004e16bc0198039002210a402c808d113e035426b888e802300cc032803b0022164c2ad889f01ca005439188ee802b019403480390bda00542ff8023042622944478853112a197404386a901be220c05d86b11b7500ee2b682e8806717ec2f686590cce165404080030021009e05385c9003b018406580270066007403c80650ab601a200ec03b003a018400a844f0896008c0288065019e3fdc06f4051804e01e2019c02700f2014403084290182007400a802300ca016401980ce80a3018421480c10b7a00ec013801d002a008c03c806500b2164c046859501b2081c02e8db91bfe0794028403b803a17ec2f68668804f032401d80a500c2107400e85fb0bda009c00a8023030219a479b859501be01746dc8dff019e079446580e58e462342067c5fb0bda19a437b85af019e165402e8e52819f17ec2f68669089e112c78884c10002017602e8997125a19844bc403b819600ec2ab80a6814b0294030401d80c20074052c065019101e603c80a6803b00740678061010e03ba00ec0cf00c2032c07280ef0b72107438484050bfe10ec00e855303723ffa00ec5b9083a1c2405281cd0039039607280ce81f7101407d40518b5e22f4028808d10e903ee19381ee81df1c8c398896c819f033c0538725132d033e03085af1196033c046889e819f16bc227844d0996112c00e88e9019e03bc4ba85fb0bda112c33380fb042a021c4b340fb9c9e044c72940ef826a265c159872712cd033e0678f4081cb1cbc053406181ca018438b89a081cb266c387899681ab1c8c439406d87fa01b2065c5d50193029c01dc725007501e63998078803b16e4226801d089e008c34084c8811b013c0cd808c8183077406040c78b721a0c26640c18dee088a056c3b51c55029e2fd85f50bda17fc0948723131d0296013801d073a41f2046c5f50bfe1b6436a808b88520a9a042ce7d1cd609d46bb406980d221ea041c1af02c502062fd85ed089e112c25c84bb057a19a203ec2210b9501e6397896680d3223410a887480cb076c2cb801080c31c8c387899a80bb01744ba86631251017632e865f1245014e20d850e80a3014410f821510ad014642a8219115d00ee39789968073165421040338b2a0362017c1a31e2d004637b85af1e21002601780111a3200240f580e50072334c1b48d270dbe00ca01cc6e5006734ac31c8d1c805f00bc2448008805f004468e402d961a1c4c5854011805a004400481eb01ca1894173844b0ae60f942b58579007212342458d3d1a1234bc04180c117c200bc2208287023635142868c2509f200cc01d863f1a9214cc28d824f155500ee64d8cbf07de0f941818d410d1e0b4459740338df61be4065402f805a002424680111a7a030465f848b1a5e00e468481eb0c4a112c37d86f919b200bc0658c9a805f09cc1ad81471a9218fc6a0402d80220024312802d00660a1c028802f027a045c0608d3c805f00240f586291a1a342460d8083018218dc31e802f17ae32d4688803b192501460168050806700b4019805184762e8a019c02d001207ac019863d0c923422019c03300c200b400482e7052607ac08b8d09196a333c649863704fe016c0c88d10806700b400880090182343409e8d3c805b004400481eb005a06240608bb117ca00cc66e80511a9a07fc13b8d3d0c7a327a028c6371a7900ce00880090182092c17d8033091234f2016c46b0df6002422586f90c4a032c008800903d601740168cc3197e020c31b8bcd041a331a016c00903d6017403080110c5200b431b8d3d1936020c13a80511f0900b6008802d193e328c041820d179100b60308011001207ac13a81471a9a3504041863900a63574016806880bb11ac02e8bac80c3004409681211986020c5e64053979a051c5f44051805a2f8201cc4810011004600481eb00a6002400881eb021e18fc1218d48802300240088481175900460088081001207ac01c811700ba125a01cc011010200240f5824b05f600cc028868700c2125c320803880c318dc31c8d5d1a6e1b9467040518022002412582fb006607ac312844b04660144029c13d00b9014604086fb0afa0fc42b9856b092e047417182a11a9100ce004862500a215ac2bc80608023002424480110312092c17d84ff0d222f846a284ab0dfa2dc2008c00903d600cc31f864308fa122400886f71a1232fc64d8d490d2a09d45868b010d920a02024c5730ad6174a01cc6871a8100ce004847d021d004600482e7002215f42b58659097e)))) (q (q (ReplayFast.packedGroup 6 0x1cbc016411589ce15340534111846e08e437b841d07e50416007841d020a264c087c70f1331041639180c281eb24fc49e87111281017e2fe85ef046e08cc160805f01f103964b4872312c9003e06f800f0e4625a206fc00f12c903562ad85d4819f0494110821b1155020605c8080818304b4473408d87f200da040c01701d60522028c1bf039614da019c405046a00cc193841901f203d428b805080f308dc11c8c6718d20fca031c5510ba900ee0ee86f708523c4a01ac7330e4e262a007c7310e4e264a001c035001e000c20c8417083a106c2fb801b004a180436a8079125e250401d806307aa06b2031c23500c60efc45340798c02000c20e84170bee1b5401a800f083210fc1df807910fa2214185888080f321f436082351da2095c442406380c601e40408e2080f30dfc0468eca80c73b6c0468e22806b000c20b841d12b61c5c4ab400f8006106420b85ef0c0208cc00786b3006a247c4a1893511f20c2c11e8e7c806b000c20c841d006a253c03c892e806b1c3c0018419082e106c01a88d711b6237446c806311a500d60018419082e107401a894f125e256c03cc941122a018e11a82330616095c11e8e5880770c3c4cc4035801e000c20c8417083a00d448c8933126a0fdc19d88f5047a0eb41ab87c30f9200ec0608938807724d42fb85ef0c0208cc36a86c10e323b2449d8a650d6d00d601a86f103ae000c20b840f129a24ac0318958806b00d438b894a806b000c20b840f006a00ec38b889c80771804001841d082e17dc36a895906761f2c42885a90006103c11980c10d820ebc382838305a2175473f855300f100d63e5871912aa1b041d7833b05fa242a00bc5a304360512007c6a50006106420b841d0836103c090807f006a003c01d899d129a23ac4ac893f0de20cec0eb82df0f961c640608181002e260201dc41d0d561c3c4a740178b320f941f184e7007616ac00b40358c02107420b85f70daa060c061865f0069030e38b899c810b1c644ce4035806a1aac4a786c1128501be360895880a332fc11a823300a231fa00ec0e51256249c32e892080070074001400b9162234c10b890a8007000c088810f010a10fc00584070806045408880030bde08d4300823303961acc061811700fe0e4c24680df1ee2027408285d500de035411088cc818717bc30086b3002608cc01080cf0185037e0058403087e02142038111000612342f786010d66072c11a82330baa037c25a80c3013a045c0c18181020a3dc4110813c81bf12342f786010d66196411a823301be030c25f8117030606042b88f71027a197c10b80bd11d5037e0098021019f027406b400b887e02140018659002608dc00d823900420fcc2b681db0afe002c0c380df0972046c04e85ef0c021acc08f80ce823717bc00980250c0208e411983bf08be05ec0db4115802600940e281788223044449340ef8bee17bc32640e581aa264c330897681ab198c32f89728187030c14e829b1cf9030e6d682991b690216001843d0806030c2f782350c0208cc3598085122223c432f890c8187035409086fd01862534356855912f9035637e88a0818708d411986fd129a2444373823d018639d2067c2331992321414c888080ff03bc35580e48007000c78980cf00fe0354203840307ea17bc11a86010466046c3598115129a23dc04286a9128a1c942ac85d5129104562f786010d6606240918115024208f435586ad12fa058c18c818282c708cc37385591ce9048e2f786010d6608d4119812311e2021604281631d9e09c46c041238bde1804359843f077a0eac091891110b223e42c8833b0dfe211442487c90f8a09a4481805711a6085c060817f14ca241a0c4c8b50322048c458411b8c0217bc20186b31102100c43e811b023e048e11a8233024505fe11a8233129206044858123847a021203fc0031e26033c06a840300fe048c247809d0baa05fc44c412380063c4c20180cf01aa10fc03f8123031202744404189813a17bc30086b3046621f408f823d1d8505fe45087291139048e201894d0236072c2ea87251291046e201888680ff217403f810590ca17bc300823310b208f4359817f1d8501fe4328233091e216411e807f0baa172443540d581aa17dc2f78235046619347b840d591e2101c20183f5116223dc488859101aa1e1442686ab04b5035648885910bfa17bc11981e90cd20412067c0031e26048c0c48407080603540098021020e035c067811a831317f42f786691c95048e0018f130806101c0098021020e035c2f786010d6606240ca81930246060c6dd41958bfa17bc3344193831217bc30086b303063b7a0c4c5ef0c021acc0098021020e035c2fe8669031236cc76f8121016e22e40c8c6ab119906262fe85ef0cd218043598123063604846dd41878026006c01081db01ae002a07ac2370472101407c80f507e5060e4a586ab132506064a486ab131505fe43886ab10c9058e13d826d1af9054e2ca8f36828f17f42f782370466097433382c8828335b472282711c6904f6466865f116904be4738213119104b643780eb1279049e4b487311325048648e86ab1255047e44386ab1141047611a82331b1636341378d90823723dc48885ef0c021acc3558d98822f23dc08ac6ab1221044e488872711f50446391892a821f227432f88a0820b041471b82971c95) (q (ReplayFast.packedGroup 6 0x2c04d802180422a343948a8e80431c4c38e8a8a8017002c029400f801e1ccc39289f4801f003c1128a1a801700a4005400f80b6017c15383df0416067407e800f0042055202dc10300b602840458061044a088438c8aa880c3016c050808b06c1016e0d585b700e2014c20d80e31eb6061402d8061135a269c4d589b70766095c189804f01c21aec339810880c301c4110872f143d016e02d82210e32288a02dc9bb0e3a26da01dc0d10005004e11f82410025001603d800500d200ea002c07b16fa02a403d806f16aa026458e803b00f22abc002805b00ca02dc05880c11592084c030815316d103062e88b3d014a1aec7ac8673039a0b540c2813f169101be03d806e80f301ec5be800500b601e41e480a88163038c07588391591026603d8b7d0076016c0028079013202a638b8b7e8133101437b841d1eb2029428182b3064606e4085859d155e2cc45818f7916923ffc12b869f02a632648048b69017236c203cc07b00f102161fc81e88103086c26a808080f7021406a805a80bf103403d401380be004a013c25704f2045c33986bb004d0216042872516f50216091803a80ff05bc06881d280f32d54037c73116f9016e02d8a8280d301bc598842700d101be1888b0280d301a45bf4061883a140c0308aae80d31c5c5be4065884e2cc2030c0b901d601840228b7c80c303ac01bc7690ed6063c3be83cb006d004e00985e480bf004c3a0405b8e462a0200dc405056610ec1ce8745012a006c7a3810106e5012e77b804a809b12740584041821a01a2002c041000a00ea023c40704590106392803d8e5e2df201dca050e46281a01ac24d04120132000c67b000100ce24d8f5c806311cc24d81d88027004c018898d0e5e2654018c7250061002e0bb800a8063004c3918986805313ac0d2816d1f25001e12b8006804305a400740118b2e10340ba80111de9004e2ea80210e4e175400980290ab6222a014c5af0066110c2248445014a1aec01482e90d6a17542c18597117e14fc2a888ad118607340c285251016233c354880709f900a601480a50d7616bc01986b50baa14fc2a8855b006206148068878806300d40188892806b112422288071016149444b40318b22110c22486a909f900a62ea80218ab6228a009c033089211142238021005223b44cf8013039a16c437888cf030a1ad40ea897f0b16175429f8551130616943af811a805317542ad870f115100864b7896b0042018c4af40218066237c01088bb03aa00a42d285890a8600c2019c5d503ae14fc2a885570ab6225c44985a711461624018c4430892111c37786a9052a158a014d01512b90096392871916bd007620681f48037070c1ce83c48003000402d401180020042009c0010151003e0008064801700040304003805200060058001001e000c202801d01f21964020811100660074000805f01ea0c44189886e80170004007843f0002003c0018405003a03e432c8041022217dc2f782350466002c01d82f503961752005c001001e000c202801d01f219640208111001608d4009801b046603bc10e809f026600ec2ea8f37090a1fea010c5b10bb50076089800100060acc037400b800208dc11981650005000601085fd0bde0004334832b001d00060238035001601e4000400b808e00d401d85b90dee0084194801d00fe1e9409c8135007a11fc22f849f020e08d401286010466032422884b10132002c018407f80fe011e00e85ef0026287479b401d808e00740a9845700ff003c01d856d022201e6201807e803b011c010800f0656000400e840300f201fe00f872f0e4a264a03cc5f70bde180479b86b30b26193403f8eec800300842fe85f7046a08cc194832b003a000408886830076012479b8f13057610cc09b815d00df24344888711122900ee01d85fd0bee17bc300899113161c4409440478042065419585fd0bee17bc30080470cce032c2ca80e513161cac09440478bfa17bc023403d8bfa17dc0638fce8017015c0a980cd001500c611a8233189e31345c980310e9a3c9c01e8c5908fe318201dc0850e5201e2010c03b01be008401d8993023e1804060898500de04bc2d881cd113a066c0ce8fff014a043a037c03b132601bc08740c18442030c46440218076037c01d811f0bde004c30080210182100c203840503061acc46480d7124e02dc6cc40c1807617f42fb85ef0c02033c0ee83e301b20c9c07680c1024103660ed85fd0bde004c11980210cd2035c49380ff1781033e01d89930222043a061c06f00f31c4c4cc406f83b6101c088403b8e46049c391806f131601e40378723023e17f42fb85ef0c0210740a58405064e044401d893f03b603b447580cf01d6048203cc71d133901be03c8723023e030c4668213114223ac03881dd08360b540818959122217dc11a8601127e0cc412b840502223c4c4ce86d300de32aa061c72303b6101c08880c280f31c8c2fe85ef004203640ed84070b2e044403c8419064e3c4c33480db0ae615f425c85cf0912318a03cc99d0bfa17dc49f86830cea041403c40d98e46233408f801300422444092892b01ae0cc405b841917822f0c06c811c824b10140a9814682471ca4002412197e22fcc789411f90de1c8c4384035819600d44b0404d85ce01341c9411b8b4a056a08bc41102850406004810080b716d402d8708805b) (ReplayFast.packedGroup 6 0x12428180368033009c00c802f1516006c022402f80321c5c017801b8b260ba200cc4f1007226dc0258a8b008a2a2c50f80b91eb2029431f85b1083607840e681dd0206006400d85d480731c5c27885ad00a6106c0e6810303c21c8c79b856d137229f45478a2109ae02e47ac80a50cfa01540ab815f14b6100c02081ef08760cc41f382a9007101560528055080601040f7843b06620aac1dc8f471b11015653e867102fa296c3568e0080a71c8c4dc8a3104262882025ca29136d005600a80631ea5005600a80498e1e1c5c5454015802200540438037951a00be3918a8e802b004402b800d1ea6004400a802794e61c8c53a401589e2005401387231519009e80a8427004e006600c872314f500662c686a900321c8c5238a510cc60a24113824714b20c2412a4019942e163450f8a15003200ba013c72302c100565458a2115062a3c5248a31003202ec1fe8f59014a109c2d386730d7640545298a7d082a0c3c25187ad0f66202c7e581fb08610046008805514d500460088027002a00460068f53009200dc41c900d002210a402c8731136e087c50f403780a600dc02580558e4629b2029c0370e62012a01bc1f900a600dc51740538e460152024c04900ba014c02d805d00be29044d7831b14ce135c32e866d00c2040c5254061859a0ccc76e405380920244029405f8e560172024c04900b61c8c024405b8e4e29aa025cfc5136d01267a9800d14da28c410a84f1144100de5358215143d009e38d8a8c802b1cc438b8a6e801b3d4c02f8027002a017c00680270e46011452386630a060ba450f81610b26078c3548a7a801b003401380158e4629ca006c027006e00342818044801b009c0308037136e16342028a1f02e602e43bf8809001a28bc0ee841b0b62023c0e681e101c610f421d83090096175402485d30a7e164c2a88a7b1502025435484e507e6402427e82ad002900360308037136e009c50f81730ef61f243d987870e9210043778045143e07544db8f59014a0c8c33986bb14a2105407580d304022a043688a61001a0f4402d8a3c80c3021c0138037008b1c3c54640378e46009e54580270e2e2a3a013ca8b14ea01844dc8503144202e401380dd0cda00646cb402794ea01844dc8503144202e4052841d080a03ec5298315006e28c404781cd01c6061421d8045073a1da451f8a630f661f24013403781d60c5405c8037008901862818a21010e2924036842714a5017e02e87270e4629aa02eca8b00ab1cc4536405380a629bc546872b151d014e02987110e3e29b2029ca6b0e2a2a2a028c77b10160152023c78b0f9a001a021c725156900fe213804c80733d241b940318652011a017c289061e091a016c41104ae0562006c00d05c9008602b800e803b1c943978b22803319743308a48801b0df41e9400b807603da002c0010009000e2c2807c800300a401d83230076000c01880c908e60284038855500a2002c248846100020022005c51700dd002639787190e4a2e1a001c0a108e600bc01d8009087e101421e841702d6106c1f080030a8e002c1df8077005a006401c80431ee1002601d80030b6600bc004806b08e6003403880ae801b00ec00184e300410026017803b0006138c184800b014201c40068009107a1554016801d0106074414281710101007601d8405014206e400184e300e200240178309010200662aa8071003200fc00e808b00f2029a01fc07303763ed40e94009805e00ec05080710032003400184e306121014005802d037215dc0a0819f00120aa41df843304a602042f581db045100be0a68003800600ec202802f00ba01c4006805300d63e347da803f00ca0f54129405d805e000c01d840500a601ac04f8faf001900fe1458fb5058100be00184c7007610140508071001a014c0358f8d016a3ed402e802f1ef2145c01f402f8aaa16cc24881c11f7e146423484e7022a00bc299405d877a0efc21981bf00bd014e00184c7014201462aa807a80471c945b84003804600ec00182b30255008e01d84050006014c079805100a6000c28c8f1700ba00ec21f847300450176001800b00ce00e404c4001883a0002029c02100a3000c159803a809b1c943978b368007000c01d80b10141000e01d80031f7e3de428c85b301421014005807f03e606e435880671e2e025c1298099028201a40e2805300a1000e01d80a100ba107436880c1080a076c03f8587009a000c02fc06100bd017601d830907c20a3c14682ab014201c402e868308f218fc040840500fe074c21d8003039214e202ec03b01420aac02e80c1807602c603883090103003c392872f156a2cdc0408b7081531c943978b7880bb0a3403f81d301e23cb400181c902d2159c02e40a18e5e1c9454540998e5e1c94585408b88ee18e429c407b892e124c30b8f788087010c1df802304a617ac78c407989d21b5203bc119001a0d22037c48d00d63ed40c640699c9a38d41378e4480cf20dc2bb83b104c616740b3405d827611ec02e4065858e187c16040618af20b141f9404d851a013202fc555014d009601287350e421cb45c3403b8e661cbc3928b5c803b14e402f80770076007202fc56700cd000e0d080028077031401d405b8766028a029c5671de9000e0cb80028017002c014c7250e5e283a005c00b0436003e392872f159d002e007807100b6))) (q (q (ReplayFast.packedGroup 4 0xd1c00a83c5000f00243688006802b00ec1de83ab068e002404c8045083a0cec00882b31e660074017823d000e01c40078217009202a42a78035204238ca003c725000d004619d803b001210741958329003a024402683f7001e075c00a80070a8e16d43398709005a1aec0084007807a0024213800701410056185804a800f1cbc004803b083a161c00387251685001e01d8031009a008402b800f082a006400e8099077a10742c3823d000e071c0564007803206e400e8007005e0f5c1de85a107460e8435d8185004a080c05487890efa010c0ab8014806300ec0108057009a10742c3801b15822ce457183b3031602fc362804680370264007801b0089008601d8031042e0082025c23d05121bbc208833b075a140437e82b08063001c017402580a2099200dc3ad082a006a003c0a10012009401d8407011206e402680910152011404c8007001d00962138031004901261fc814e8033101400c40458e5e02aa021c3fd0b0a079a020c0a10076161c20e800880730c347e540378e4a1cbc5a1402f8e5e010a008c0110f6d009e00f800a80370cec12b80bf0316091200cc32b01e5005604e855903a100463e680a2800f1b141d9818b02a21f44003400d801a3d4c00880150032006c02481cd006e029429785d48037006c029804a8037) (ReplayFast.packedGroup 3 0xa402780e10c7e19cc2de81dd083a1bdc0268005008a01d4007801d0002101408586d901421a7c7dc83f3056602640d980bd05520502007c41106760fe40ea8685016e0a24186877b0f0208ac3d987b10ac21bcc37a803905ba0a7c07180e701d208c412c802b002606140494005800604c405040038142001c014800f0436004400285a3084e013400b8003005e03c41de801a80071e243be8007005216141328003010a023405484d9016600cc01140038f0e207400380290a8a000a008c00f003a00fc0038029002e03ac20a878d0f7206c401c4007800e010401b4007802a02640038045075a00ec008843e802b)) (q (ReplayFast.packedGroup 2 0x340094015802a0026391870f00110036393801480030004006401580022e02009c00116ad00460008a84801f0004543400980022e0a003c0011709001600080268007007c000c03b0012107400085870141000601b80090b7e002c1a38003013600040038029044200ba000c427068e000c04d802f000e) (ReplayFast.packedGroup 1 0x1400185d50006156c000400582a6000e002800b00061c8c003841d0b0e003a003c0090e2e001a002c011001a00142e88014801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25857 : (runProg 6 (evenMask 217) (s25857,get4 s25857 0) p25857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h52 h60 h64 h80 h84 h100 h103 h104 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z745,Z4883,Z745,Z745⟩,⟨(R u29 Z1510 29),(R Z6138 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2519 113),(R Z7269 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z141,(R Z4062 u12 12),Z141,Z141⟩,⟨(R Z1013 u52 52),(R (R Z5043 u12 12) u120 120),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u100 Z1848 100),Z6382,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u103 Z2833 103),Z7512,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4280 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1195,(R (R Z5404 u84 84) u120 120),Z1195,Z1195⟩,⟨Z2177,(R Z6570 u104 104),Z2177,Z2177⟩,Z3211⟩,⟨⟨Z510,(R Z4686 u126 126),Z510,Z510⟩,⟨Z1381,(R (R Z5864 u120 120) u126 126),Z1381,Z1381⟩,⟨(R u109 Z2328 109),Z6826,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z792,(R (R Z4919 u12 12) u126 126),Z792,Z792⟩,⟨(R u93 Z1591 93),Z6206,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2556 113),Z7332,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,(R (R Z4114 u12 12) u126 126),Z194,Z194⟩,⟨Z1117,Z5110,Z1117,Z1117⟩,⟨Z1925,Z6434,Z1925,Z1925⟩,⟨(R u113 Z2939 113),Z7529,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z366,Z4334,Z366,Z366⟩,⟨Z1224,(R Z5501 u126 126),Z1224,Z1224⟩,⟨Z2209,(R Z6612 u104 104),Z2209,Z2209⟩,(R u64 Z3274 64)⟩,⟨⟨Z547,(R Z4732 u126 126),Z547,Z547⟩,⟨Z1407,Z5994,Z1407,Z1407⟩,⟨(R u45 Z2383 45),Z6950,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z901,(R Z4955 u12 12),Z901,Z901⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6262 u104 104),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2613 113),(R Z7412 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z273,Z4164,Z273,Z273⟩,⟨Z1142,(R Z5243 u120 120),Z1142,Z1142⟩,⟨Z1975,Z6474,Z1975,Z1975⟩,⟨(R u60 Z3006 60),(R Z7553 u52 52),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4418,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u93 Z1287 93),(R Z5645 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,(R Z6660 u52 52),Z2243,Z2243⟩,Z3325⟩,⟨⟨Z600,Z4753,Z600,Z600⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6042 u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2444,Z7054,Z2444,Z2444⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3994,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z962,(R (R Z4998 u12 12) u120 120),Z962,Z962⟩,⟨(R u100 Z1750 100),(R (R Z6326 u52 52) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2750,(R Z7493 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z299,Z4212,Z299,Z299⟩,⟨Z1172,(R Z5347 u84 84),Z1172,Z1172⟩,⟨(R (R Z2055 u36 36) u39 39),Z6520,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7680,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R Z480 u12 12),Z4534,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1337,Z5797,Z1337,Z1337⟩,⟨(R u45 Z2307 45),(R Z6716 u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3384⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4794 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R Z6080 u52 52),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),Z7091,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z771 u80 80),Z4893,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z6154,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),Z7308,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z4078 u12 12),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u29 Z1044 29),(R Z5050 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1858 100),Z6402,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2844,(R Z7516 u52 52),Z2844,Z2844⟩⟩,⟨⟨Z354,(R Z4292 u84 84),Z354,Z354⟩,⟨Z1201,(R (R Z5410 u84 84) u126 126),Z1201,Z1201⟩,⟨Z2183,(R Z6580 u52 52),Z2183,Z2183⟩,(R Z3260 u128 128)⟩,⟨⟨Z528,(R Z4696 u120 120),Z528,Z528⟩,⟨Z1385,Z5935,Z1385,Z1385⟩,⟨(R u45 Z2335 45),(R Z6909 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z799 u12 12),(R Z4926 u12 12),(R Z799 u12 12),(R Z799 u12 12)⟩,⟨(R u93 Z1595 93),Z6216,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2575,(R Z7399 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),(R Z4119 u12 12),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,Z5147,Z1122,Z1122⟩,⟨Z1937,Z6442,Z1937,Z1937⟩,⟨(R u60 Z2958 60),Z7537,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z370,(R Z4356 u120 120),Z370,Z370⟩,⟨Z1235,Z5537,Z1235,Z1235⟩,⟨Z2218,(R Z6622 u104 104),Z2218,Z2218⟩,(R u64 Z3278 64)⟩,⟨⟨Z556,(R Z4736 u12 12),Z556,Z556⟩,⟨Z1412,Z6002,Z1412,Z1412⟩,⟨(R u45 Z2398 45),Z6954,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R (R Z4964 u12 12) u126 126),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6278,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7428 u52 52) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z283,(R Z4174 u120 120),Z283,Z283⟩,⟨Z1146,(R Z5301 u126 126),Z1146,Z1146⟩,⟨(R (R u103 Z2024 103) u104 104),Z6482,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z3018,Z7564,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),Z4450,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1309,(R Z5696 u126 126),Z1309,Z1309⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6668 u52 52),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3337⟩,⟨⟨Z607,(R Z4768 u84 84),Z607,Z607⟩,⟨(R (R Z1465 u84 84) u124 124),Z6052,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u64 Z2455 64),(R Z7071 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),(R Z5007 u12 12),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1763,(R Z6336 u80 80),Z1763,Z1763⟩,⟨(R (R Z2782 u120 120) u126 126),Z7497,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z306,(R Z4240 u120 120),Z306,Z306⟩,⟨Z1177,(R Z5358 u84 84),Z1177,Z1177⟩,⟨(R u109 Z2121 109),(R Z6538 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7810 u104 104),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z486,(R Z4546 u126 126),Z486,Z486⟩,⟨Z1348,(R Z5805 u126 126),Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R Z6782 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3392⟩,⟨⟨Z695,Z4806,Z695,Z695⟩,⟨(R u93 Z1494 93),Z6088,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z7174,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,(R Z4904 u12 12),Z776,Z776⟩,⟨(R u29 Z1564 29),Z6178,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),(R Z7312 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),(R Z4094 u12 12),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1091,(R Z5057 u84 84),Z1091,Z1091⟩,⟨(R (R u100 Z1865 100) u104 104),Z6414,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u64 Z2854 64),Z7520,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z358,(R (R Z4306 u84 84) u126 126),Z358,Z358⟩,⟨Z1207,Z5438,Z1207,Z1207⟩,⟨Z2187,Z6588,Z2187,Z2187⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z536 u12 12),Z4706,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1390,Z5966,Z1390,Z1390⟩,⟨(R u45 Z2339 45),(R Z6935 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4935 u12 12) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1625 64),Z6226,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2589 49),(R (R Z7403 u80 80) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,(R Z4126 u84 84),Z244,Z244⟩,⟨Z1128,(R Z5183 u120 120),Z1128,Z1128⟩,⟨Z1957,Z6456,Z1957,Z1957⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7542 u104 104),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z377,Z4368,Z377,Z377⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5575 u126 126),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2235,Z6634,Z2235,Z2235⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z561,(R Z4744 u12 12),Z561,Z561⟩,⟨(R u60 Z1420 60),Z6012,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2412 109),(R Z6965 u52 52),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z932 u84 84),(R (R Z4975 u12 12) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6300 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2708 113),(R (R (R Z7462 u52 52) u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,(R Z4184 u126 126),Z290,Z290⟩,⟨Z1155,(R Z5313 u84 84),Z1155,Z1155⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6502 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z3044,Z7576,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z440 65),Z4490,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R (R Z5703 u120 120) u126 126),Z1322,Z1322⟩,⟨(R u100 Z2273 100),Z6680,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3355⟩,⟨⟨(R Z617 u80 80),Z4778,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),Z6062,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7083,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4042 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,(R Z5024 u12 12),Z992,Z992⟩,⟨(R Z1789 u36 36),Z6362,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7503,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4254 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1182,(R Z5383 u84 84),Z1182,Z1182⟩,⟨Z2138,(R Z6548 u52 52),Z2138,Z2138⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7844,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z497,Z4593,Z497,Z497⟩,⟨Z1356,(R (R Z5812 u120 120) u126 126),Z1356,Z1356⟩,⟨(R u109 Z2319 109),(R Z6798 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3405⟩,⟨⟨(R Z718 u80 80),Z4844,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1498 93),(R Z6110 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z7205,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z785,(R Z4909 u12 12),Z785,Z785⟩,⟨(R u93 Z1581 93),Z6194,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z7316,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4102 u12 12),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1108,(R Z5079 u84 84),Z1108,Z1108⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6426 u52 52),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u49 Z2895 49),(R Z7525 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z362,Z4314,Z362,Z362⟩,⟨Z1214,(R Z5477 u120 120),Z1214,Z1214⟩,⟨Z2194,(R Z6604 u104 104),Z2194,Z2194⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z543,(R Z4718 u120 120),Z543,Z543⟩,⟨Z1394,Z5982,Z1394,Z1394⟩,⟨(R u109 Z2360 109),(R Z6943 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4946 u12 12) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u128 128),Z6238,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2603 113),(R Z7407 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,Z4138,Z262,Z262⟩,⟨Z1135,(R Z5199 u84 84),Z1135,Z1135⟩,⟨(R Z1971 u104 104),(R Z6464 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7547,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z391,Z4398,Z391,Z391⟩,⟨Z1254,(R Z5594 u120 120),Z1254,Z1254⟩,⟨Z2239,Z6646,Z2239,Z2239⟩,Z3318⟩,⟨⟨Z593,(R (R Z4749 u12 12) u126 126),Z593,Z593⟩,⟨Z1440,Z6030,Z1440,Z1440⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7011 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3986 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z954,(R (R Z4987 u12 12) u120 120),Z954,Z954⟩,⟨(R Z1735 u36 36),(R Z6310 u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2734,Z7489,Z2734,Z2734⟩⟩,⟨⟨Z295,Z4198,Z295,Z295⟩,⟨Z1167,(R (R Z5323 u84 84) u120 120),Z1167,Z1167⟩,⟨Z2050,(R Z6512 u52 52),Z2050,Z2050⟩,⟨(R Z3049 u124 124),Z7625,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z465,(R Z4506 u126 126),Z465,Z465⟩,⟨Z1330,(R Z5745 u126 126),Z1330,Z1330⟩,⟨(R u100 Z2283 100),Z6684,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3373⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4786 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1486 93),(R Z6070 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R Z7087 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4055 u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1000,(R Z5037 u12 12),Z1000,Z1000⟩,⟨(R u103 Z1808 103),(R Z6372 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2810 u39 39),Z7507,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4266 u84 84),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1190,(R Z5389 u84 84),Z1190,Z1190⟩,⟨Z2152,Z6556,Z2152,Z2152⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z506,(R Z4616 u126 126),Z506,Z506⟩,⟨Z1369,(R (R Z5848 u120 120) u126 126),Z1369,Z1369⟩,⟨(R u109 Z2323 109),Z6811,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3427⟩,⟨⟨Z724,Z4869,Z724,Z724⟩,⟨(R u29 Z1506 29),Z6118,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),(R Z7209 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z747,Z4889,Z747,Z747⟩,⟨(R u93 Z1527 93),(R Z6146 u52 52),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),Z7285,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z147,(R Z4064 u12 12),Z147,Z147⟩,⟨(R Z1014 u52 52),(R (R Z5045 u12 12) u126 126),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u100 Z1852 100),Z6386,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2835 u120 120),Z7513,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4286 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1196,(R (R Z5406 u84 84) u126 126),Z1196,Z1196⟩,⟨Z2178,(R Z6572 u104 104),Z2178,Z2178⟩,(R u64 Z3216 64)⟩,⟨⟨Z511,(R Z4687 u126 126),Z511,Z511⟩,⟨Z1382,(R Z5865 u120 120),Z1382,Z1382⟩,⟨Z2329,Z6834,Z2329,Z2329⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z793,(R Z4920 u12 12),Z793,Z793⟩,⟨(R u93 Z1592 93),(R Z6210 u52 52),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z7341,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4115 u12 12) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1118,Z5122,Z1118,Z1118⟩,⟨Z1931,Z6436,Z1931,Z1931⟩,⟨Z2942,(R Z7531 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z367,Z4336,Z367,Z367⟩,⟨Z1226,(R (R Z5504 u120 120) u126 126),Z1226,Z1226⟩,⟨Z2212,(R Z6614 u104 104),Z2212,Z2212⟩,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z548,(R Z4733 u12 12),Z548,Z548⟩,⟨Z1408,Z5996,Z1408,Z1408⟩,⟨(R u45 Z2386 45),(R Z6951 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z904,(R Z4957 u12 12),Z904,Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6266,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7415 u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z275,Z4167,Z275,Z275⟩,⟨Z1143,Z5253,Z1143,Z1143⟩,⟨(R Z1976 u104 104),Z6476,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z3007 60),(R Z7554 u52 52),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4422,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u93 Z1292 93),(R (R Z5648 u120 120) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2245 60),(R Z6662 u52 52),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3327⟩,⟨⟨Z601,Z4757,Z601,Z601⟩,⟨(R Z1462 u124 124),(R Z6044 u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u64 Z2452 64),(R Z7068 u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3996,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u84 84),(R (R Z5000 u12 12) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1753 100),(R (R Z6328 u52 52) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2754,Z7494,Z2754,Z2754⟩⟩,⟨⟨Z300,Z4234,Z300,Z300⟩,⟨Z1173,(R (R Z5348 u84 84) u120 120),Z1173,Z1173⟩,⟨(R Z2056 u36 36),Z6524,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7725,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R Z481 u12 12),Z4536,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1344,(R Z5798 u120 120),Z1344,Z1344⟩,⟨(R u45 Z2312 45),(R Z6733 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3385⟩,⟨⟨Z671,(R (R Z4797 u84 84) u126 126),Z671,Z671⟩,⟨(R u93 Z1491 93),Z6082,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2498 49),Z7093,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),(R Z4894 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),Z6156,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),Z7309,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z164 u36 36),(R Z4079 u12 12),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u93 Z1070 93),(R (R (R Z5052 u12 12) u120 120) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1859 100),Z6406,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u64 Z2848 64),Z7517,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z355,(R Z4294 u84 84),Z355,Z355⟩,⟨Z1202,(R (R (R Z5413 u84 84) u120 120) u126 126),Z1202,Z1202⟩,⟨Z2184,Z6582,Z2184,Z2184⟩,(R Z3261 u128 128)⟩,⟨⟨Z531,(R Z4702 u126 126),Z531,Z531⟩,⟨Z1386,Z5954,Z1386,Z1386⟩,⟨(R u45 Z2336 45),(R Z6932 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R Z802 u12 12),(R Z4931 u12 12),(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1606,Z6218,Z1606,Z1606⟩,⟨(R u49 Z2586 49),(R Z7400 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,Z5172,Z1124,Z1124⟩,⟨Z1940,Z6444,Z1940,Z1940⟩,⟨(R u60 Z2959 60),(R Z7539 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z371,(R Z4362 u126 126),Z371,Z371⟩,⟨Z1241,Z5552,Z1241,Z1241⟩,⟨Z2221,(R Z6624 u104 104),Z2221,Z2221⟩,(R u64 Z3279 64)⟩,⟨⟨Z557,(R Z4737 u12 12),Z557,Z557⟩,⟨Z1413,(R Z6006 u52 52),Z1413,Z1413⟩,⟨(R u109 Z2409 109),Z6955,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R Z4968 u12 12),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6286,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2626,(R Z7429 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z287,(R Z4176 u120 120),Z287,Z287⟩,⟨Z1147,(R Z5303 u120 120),Z1147,Z1147⟩,⟨(R (R u103 Z2025 103) u104 104),Z6486,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z3025,Z7567,Z3025,Z3025⟩⟩,⟨⟨(R u1 Z420 1),(R Z4454 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1315,Z5697,Z1315,Z1315⟩,⟨Z2269,Z6674,Z2269,Z2269⟩,Z3351⟩,⟨⟨Z611,Z4772,Z611,Z611⟩,⟨(R u29 Z1470 29),Z6054,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2457,(R (R Z7074 u80 80) u104 104),Z2457,Z2457⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R (R Z5008 u12 12) u120 120),Z988,Z988⟩,⟨Z1765,Z6350,Z1765,Z1765⟩,⟨(R Z2783 u120 120),Z7498,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z308,(R Z4246 u126 126),Z308,Z308⟩,⟨Z1179,(R (R Z5359 u84 84) u120 120),Z1179,Z1179⟩,⟨(R u109 Z2122 109),(R Z6540 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3068 60),Z7825,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z489,(R Z4547 u126 126),Z489,Z489⟩,⟨Z1349,(R Z5807 u120 120),Z1349,Z1349⟩,⟨(R u109 Z2316 109),(R Z6783 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3393⟩,⟨⟨Z696,Z4807,Z696,Z696⟩,⟨(R u93 Z1495 93),Z6090,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z7188 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z779,(R (R Z4905 u12 12) u84 84),Z779,Z779⟩,⟨(R u29 Z1565 29),Z6182,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z7313,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4095 u12 12),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1095,Z5062,Z1095,Z1095⟩,⟨(R (R u100 Z1866 100) u104 104),Z6416,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u64 Z2855 64),Z7522,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z359,(R (R Z4308 u84 84) u126 126),Z359,Z359⟩,⟨Z1208,Z5474,Z1208,Z1208⟩,⟨Z2188,Z6592,Z2188,Z2188⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z537 u12 12),(R (R Z4714 u120 120) u126 126),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1391,(R Z5970 u80 80),Z1391,Z1391⟩,⟨(R u109 Z2356 109),(R (R Z6938 u80 80) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4937 u12 12) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1637,Z6228,Z1637,Z1637⟩,⟨(R u49 Z2590 49),(R Z7404 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,(R Z4128 u84 84),Z247,Z247⟩,⟨Z1132,(R Z5185 u126 126),Z1132,Z1132⟩,⟨Z1967,Z6458,Z1967,Z1967⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7543 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z380,Z4370,Z380,Z380⟩,⟨(R Z1251 u120 120),(R Z5577 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2236,Z6636,Z2236,Z2236⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z562,(R Z4745 u12 12),Z562,Z562⟩,⟨(R u60 Z1422 60),Z6014,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6977,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3536⟩⟩,⟨⟨⟨Z87,(R Z3976 u12 12),Z87,Z87⟩,⟨(R Z933 u84 84),(R (R Z4977 u12 12) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,(R Z6302 u80 80),Z1712,Z1712⟩,⟨(R u113 Z2714 113),(R (R Z7463 u80 80) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,(R Z4190 u84 84),Z292,Z292⟩,⟨Z1158,(R Z5316 u84 84),Z1158,Z1158⟩,⟨(R u103 Z2029 103),(R Z6504 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3046 u124 124),Z7583,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R Z5721 u120 120),Z1327,Z1327⟩,⟨Z2275,Z6681,Z2275,Z2275⟩,Z3357⟩,⟨⟨Z618,Z4779,Z618,Z618⟩,⟨(R u29 Z1483 29),Z6064,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z7084,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4044 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z994,(R (R Z5025 u12 12) u120 120),Z994,Z994⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6366,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2787,(R Z7504 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z324 u39 39),(R Z4256 u84 84),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1184,(R Z5384 u84 84),Z1184,Z1184⟩,⟨Z2145,Z6550,Z2145,Z2145⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7846,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z498,(R Z4606 u120 120),Z498,Z498⟩,⟨Z1358,(R Z5813 u120 120),Z1358,Z1358⟩,⟨(R u109 Z2320 109),Z6799,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3413⟩,⟨⟨(R Z720 u80 80),Z4854,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1499 93),(R Z6112 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z7206,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z786,(R Z4910 u12 12),Z786,Z786⟩,⟨(R u93 Z1582 93),Z6200,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z7317,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4104 u12 12),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1111,(R Z5083 u84 84),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6428 u52 52),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2921 113),Z7526,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z363,Z4316,Z363,Z363⟩,⟨Z1217,Z5488,Z1217,Z1217⟩,⟨Z2197,(R (R Z6606 u52 52) u104 104),Z2197,Z2197⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z544,(R Z4720 u120 120),Z544,Z544⟩,⟨Z1395,Z5986,Z1395,Z1395⟩,⟨(R u109 Z2362 109),Z6946,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,(R (R Z4947 u12 12) u84 84),Z883,Z883⟩,⟨(R (R Z1655 u80 80) u128 128),Z6239,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2604 113),(R Z7408 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z4147,Z267,Z267⟩,⟨Z1136,(R Z5203 u84 84),Z1136,Z1136⟩,⟨(R Z1972 u104 104),Z6466,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2999,Z7548,Z2999,Z2999⟩⟩,⟨⟨(R Z400 u80 80),Z4402,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1255 29),Z5633,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2240,(R Z6654 u52 52),Z2240,Z2240⟩,Z3319⟩,⟨⟨Z594,(R Z4750 u12 12),Z594,Z594⟩,⟨Z1442,Z6034,Z1442,Z1442⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7028,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3988 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z957,(R (R Z4989 u12 12) u126 126),Z957,Z957⟩,⟨(R Z1736 u36 36),(R Z6316 u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2736,Z7490,Z2736,Z2736⟩⟩,⟨⟨Z296,Z4202,Z296,Z296⟩,⟨Z1169,(R (R Z5325 u84 84) u126 126),Z1169,Z1169⟩,⟨(R (R Z2052 u36 36) u39 39),Z6514,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R Z3050 u124 124),Z7641,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z466,Z4510,Z466,Z466⟩,⟨Z1331,Z5746,Z1331,Z1331⟩,⟨(R u100 Z2286 100),Z6694,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3375⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4790 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R Z6072 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),Z7088,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4056 u12 12),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1001,(R (R Z5038 u12 12) u120 120),Z1001,Z1001⟩,⟨(R u103 Z1809 103),Z6374,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2827 103),Z7508,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4270 u84 84),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1191,(R (R Z5399 u84 84) u120 120),Z1191,Z1191⟩,⟨Z2156,Z6558,Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z507,Z4620,Z507,Z507⟩,⟨Z1370,(R Z5853 u120 120),Z1370,Z1370⟩,⟨(R u109 Z2324 109),Z6813,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3451⟩,⟨⟨Z729,Z4870,Z729,Z729⟩,⟨(R u29 Z1507 29),Z6122,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),Z7210,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z748,(R Z4890 u120 120),Z748,Z748⟩,⟨(R u93 Z1528 93),(R Z6148 u52 52),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,(R Z7293 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z153,(R Z4066 u12 12),Z153,Z153⟩,⟨(R Z1015 u52 52),(R (R Z5047 u12 12) u120 120),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u100 Z1853 100),Z6390,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u64 Z2842 64),(R Z7514 u104 104),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z347,(R Z4288 u84 84),Z347,Z347⟩,⟨Z1198,(R Z5407 u84 84),Z1198,Z1198⟩,⟨Z2181,Z6574,Z2181,Z2181⟩,Z3237⟩,⟨⟨Z512,(R Z4694 u120 120),Z512,Z512⟩,⟨Z1383,(R Z5868 u126 126),Z1383,Z1383⟩,⟨(R u45 Z2333 45),Z6876,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z797,(R (R Z4921 u12 12) u84 84),Z797,Z797⟩,⟨(R u93 Z1593 93),(R Z6212 u52 52),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),Z7390,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4116 u12 12) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1119,Z5133,Z1119,Z1119⟩,⟨Z1935,Z6438,Z1935,Z1935⟩,⟨Z2946,Z7532,Z2946,Z2946⟩⟩,⟨⟨Z368,Z4346,Z368,Z368⟩,⟨Z1227,Z5516,Z1227,Z1227⟩,⟨Z2213,(R Z6618 u104 104),Z2213,Z2213⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z551,(R Z4734 u12 12),Z551,Z551⟩,⟨Z1410,(R Z5998 u104 104),Z1410,Z1410⟩,⟨(R u45 Z2394 45),Z6952,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z906,(R Z4960 u12 12),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6270 u52 52),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z7417 u52 52) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z281,Z4170,Z281,Z281⟩,⟨Z1144,Z5263,Z1144,Z1144⟩,⟨(R u103 Z2019 103),Z6478,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z3009 60),(R Z7555 u52 52),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4442,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1304,Z5658,Z1304,Z1304⟩,⟨(R u60 Z2248 60),(R Z6664 u52 52),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3328⟩,⟨⟨Z605,Z4759,Z605,Z605⟩,⟨(R (R Z1463 u84 84) u124 124),Z6046,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2453,(R Z7069 u80 80),Z2453,Z2453⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),(R Z5001 u12 12),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1754 100),(R Z6330 u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2757,(R Z7495 u52 52),Z2757,Z2757⟩⟩,⟨⟨Z302,Z4236,Z302,Z302⟩,⟨Z1174,(R Z5354 u84 84),Z1174,Z1174⟩,⟨(R u45 Z2084 45),Z6534,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3062 60),Z7761,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4538 u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1345,(R Z5800 u126 126),Z1345,Z1345⟩,⟨(R u109 Z2313 109),(R Z6779 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3386⟩,⟨⟨Z682,(R Z4798 u84 84),Z682,Z682⟩,⟨(R u93 Z1492 93),Z6084,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z7107,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),(R Z4896 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1534 93),Z6170,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),Z7310,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R Z4080 u12 12),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u93 Z1076 93),(R (R Z5053 u12 12) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1860 100),Z6410,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u64 Z2849 64),Z7518,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z356,(R (R Z4298 u84 84) u120 120),Z356,Z356⟩,⟨Z1204,(R (R Z5414 u84 84) u120 120),Z1204,Z1204⟩,⟨Z2185,Z6584,Z2185,Z2185⟩,Z3263⟩,⟨⟨(R Z533 u12 12),(R Z4703 u126 126),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1388,Z5962,Z1388,Z1388⟩,⟨(R u45 Z2337 45),(R Z6933 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z803 u12 12),(R Z4932 u12 12),(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1623,Z6220,Z1623,Z1623⟩,⟨(R u49 Z2587 49),(R Z7401 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4123,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,Z5178,Z1125,Z1125⟩,⟨Z1943,Z6450,Z1943,Z1943⟩,⟨(R u60 Z2962 60),(R (R Z7540 u52 52) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z372,(R Z4364 u126 126),Z372,Z372⟩,⟨(R Z1248 u84 84),(R Z5555 u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2224,(R Z6630 u52 52),Z2224,Z2224⟩,(R u64 Z3280 64)⟩,⟨⟨Z559,(R Z4739 u12 12),Z559,Z559⟩,⟨Z1415,(R Z6008 u52 52),Z1415,Z1415⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6956,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z930 u84 84),(R Z4970 u12 12),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6294 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7438 u52 52) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z288,(R Z4182 u126 126),Z288,Z288⟩,⟨Z1148,(R Z5305 u126 126),Z1148,Z1148⟩,⟨(R (R u103 Z2026 103) u104 104),Z6494,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z3037,(R Z7572 u52 52),Z3037,Z3037⟩⟩,⟨⟨Z429,(R Z4462 u126 126),Z429,Z429⟩,⟨Z1318,(R Z5698 u120 120),Z1318,Z1318⟩,⟨(R u100 Z2270 100),Z6676,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3352⟩,⟨⟨(R Z613 u80 80),Z4773,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),Z6056,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z7076 u52 52) u80 80),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R (R Z5010 u12 12) u126 126),Z990,Z990⟩,⟨(R (R Z1787 u36 36) u39 39),Z6354,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7501,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z321,(R Z4247 u126 126),Z321,Z321⟩,⟨Z1180,(R Z5362 u84 84),Z1180,Z1180⟩,⟨Z2133,Z6542,Z2133,Z2133⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7834 u52 52),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z491,(R Z4548 u126 126),Z491,Z491⟩,⟨Z1353,(R Z5809 u126 126),Z1353,Z1353⟩,⟨(R u109 Z2317 109),(R (R Z6787 u52 52) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3395⟩,⟨⟨Z714,Z4817,Z714,Z714⟩,⟨(R u93 Z1496 93),Z6092,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z7202,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,(R Z4906 u12 12),Z780,Z780⟩,⟨(R u29 Z1567 29),Z6186,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),(R Z7314 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4096 u12 12),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1101,Z5068,Z1101,Z1101⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6418 u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2856,(R Z7523 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z360,(R Z4310 u84 84),Z360,Z360⟩,⟨Z1211,Z5475,Z1211,Z1211⟩,⟨Z2189,Z6596,Z2189,Z2189⟩,(R u64 Z3268 64)⟩,⟨⟨Z539,(R (R Z4715 u120 120) u126 126),Z539,Z539⟩,⟨Z1392,Z5974,Z1392,Z1392⟩,⟨(R u109 Z2357 109),(R (R Z6940 u52 52) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4938 u12 12) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1643,(R Z6234 u80 80),Z1643,Z1643⟩,⟨(R u49 Z2591 49),(R (R Z7405 u52 52) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z256,Z4130,Z256,Z256⟩,⟨Z1133,(R (R Z5188 u120 120) u126 126),Z1133,Z1133⟩,⟨Z1968,Z6460,Z1968,Z1968⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7544 u104 104),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z382,Z4374,Z382,Z382⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5579 u126 126),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2237,Z6638,Z2237,Z2237⟩,(R u64 Z3284 64)⟩,⟨⟨Z563,(R Z4746 u12 12),Z563,Z563⟩,⟨(R u60 Z1428 60),Z6018,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2420 109),Z6979,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3538⟩⟩,⟨⟨⟨Z88,Z3980,Z88,Z88⟩,⟨Z934,(R Z4978 u12 12),Z934,Z934⟩,⟨(R Z1733 u36 36),(R Z6304 u80 80),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2720 113),(R (R Z7474 u52 52) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,(R Z4192 u84 84),Z293,Z293⟩,⟨Z1160,(R Z5318 u84 84),Z1160,Z1160⟩,⟨Z2045,Z6506,Z2045,Z2045⟩,⟨(R Z3047 u124 124),(R Z7609 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z455,Z4494,Z455,Z455⟩,⟨Z1328,(R Z5741 u126 126),Z1328,Z1328⟩,⟨(R u100 Z2277 100),Z6682,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4784 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z6066,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z7085,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4052 u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R (R Z5027 u12 12) u126 126),Z995,Z995⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6368,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨Z2796,Z7505,Z2796,Z2796⟩⟩,⟨⟨(R Z325 u39 39),(R Z4258 u84 84),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1186,(R (R Z5386 u84 84) u120 120),Z1186,Z1186⟩,⟨Z2150,Z6552,Z2150,Z2150⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z500,(R Z4608 u120 120),Z500,Z500⟩,⟨Z1360,Z5842,Z1360,Z1360⟩,⟨(R u109 Z2321 109),Z6801,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3417⟩,⟨⟨(R Z721 u80 80),(R Z4857 u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,Z6114,Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R Z7207 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z787,(R Z4916 u12 12),Z787,Z787⟩,⟨(R u93 Z1583 93),(R Z6202 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2554 113),Z7318,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4106 u12 12) u120 120),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1114,Z5093,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6430,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2933 113),Z7527,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z364,Z4318,Z364,Z364⟩,⟨Z1219,(R Z5497 u126 126),Z1219,Z1219⟩,⟨Z2198,(R (R Z6608 u52 52) u104 104),Z2198,Z2198⟩,(R u64 Z3272 64)⟩,⟨⟨Z545,(R Z4730 u126 126),Z545,Z545⟩,⟨Z1396,Z5990,Z1396,Z1396⟩,⟨(R u109 Z2364 109),Z6948,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3856,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z894,(R (R (R Z4948 u12 12) u84 84) u120 120),Z894,Z894⟩,⟨(R (R Z1656 u80 80) u128 128),Z6246,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2605 113),(R Z7409 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z269,Z4148,Z269,Z269⟩,⟨Z1137,Z5230,Z1137,Z1137⟩,⟨(R Z1973 u104 104),(R Z6470 u52 52),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z3000 60),Z7550,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4406 u120 120),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1281 93),(R Z5641 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2241,(R Z6656 u52 52),Z2241,Z2241⟩,Z3320⟩,⟨⟨Z595,Z4751,Z595,Z595⟩,⟨Z1445,Z6036,Z1445,Z1445⟩,⟨(R u109 Z2424 109),Z7029,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3990,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z959,(R Z4996 u12 12),Z959,Z959⟩,⟨Z1737,(R (R Z6318 u80 80) u104 104),Z1737,Z1737⟩,⟨Z2748,Z7491,Z2748,Z2748⟩⟩,⟨⟨Z297,Z4206,Z297,Z297⟩,⟨Z1170,(R Z5335 u84 84),Z1170,Z1170⟩,⟨(R (R Z2053 u36 36) u39 39),Z6516,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7662 u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z469,Z4527,Z469,Z469⟩,⟨Z1335,(R (R Z5748 u120 120) u126 126),Z1335,Z1335⟩,⟨(R Z2291 u124 124),Z6696,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3380⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4792 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z6074,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),(R Z7089 u52 52),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4058 u12 12) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,(R (R Z5040 u12 12) u126 126),Z1003,Z1003⟩,⟨(R u100 Z1846 100),(R Z6378 u52 52),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u103 Z2830 103),Z7509,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4272 u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1192,(R (R Z5401 u84 84) u126 126),Z1192,Z1192⟩,⟨Z2157,Z6562,Z2157,Z2157⟩,(R u64 Z3169 64)⟩,⟨⟨Z508,(R Z4666 u126 126),Z508,Z508⟩,⟨Z1374,(R (R Z5858 u120 120) u126 126),Z1374,Z1374⟩,⟨(R u109 Z2325 109),Z6815,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩,⟨⟨Z732,Z4871,Z732,Z732⟩,⟨(R u29 Z1508 29),Z6126,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),(R Z7242 u52 52),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z767,(R Z4892 u126 126),Z767,Z767⟩,⟨(R u93 Z1529 93),Z6150,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2527 49),Z7307,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z162 u12 12),(R Z4070 u12 12),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1042,(R (R Z5049 u12 12) u126 126),Z1042,Z1042⟩,⟨(R u100 Z1854 100),Z6394,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2843,Z7515,Z2843,Z2843⟩⟩,⟨⟨Z353,(R Z4290 u84 84),Z353,Z353⟩,⟨Z1200,(R (R Z5408 u84 84) u120 120),Z1200,Z1200⟩,⟨Z2182,(R Z6578 u52 52),Z2182,Z2182⟩,(R Z3259 u128 128)⟩,⟨⟨Z524,(R Z4695 u120 120),Z524,Z524⟩,⟨Z1384,(R (R Z5871 u120 120) u126 126),Z1384,Z1384⟩,⟨(R u45 Z2334 45),Z6887,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z798 u12 12),(R Z4925 u12 12),(R Z798 u12 12),(R Z798 u12 12)⟩,⟨(R u93 Z1594 93),Z6214,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2574,(R Z7398 u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z207 1),(R Z4118 u12 12),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1121,(R Z5144 u120 120),Z1121,Z1121⟩,⟨Z1936,Z6440,Z1936,Z1936⟩,⟨(R u60 Z2947 60),(R Z7533 u52 52),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z369,(R Z4354 u120 120),Z369,Z369⟩,⟨Z1229,Z5526,Z1229,Z1229⟩,⟨Z2214,(R Z6620 u104 104),Z2214,Z2214⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z554,(R (R Z4735 u12 12) u84 84),Z554,Z554⟩,⟨Z1411,(R Z6000 u104 104),Z1411,Z1411⟩,⟨(R u45 Z2395 45),(R Z6953 u52 52),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R (R Z4962 u12 12) u120 120),Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6274,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7426 u80 80) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z282,Z4172,Z282,Z282⟩,⟨Z1145,Z5298,Z1145,Z1145⟩,⟨(R u103 Z2022 103),Z6480,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3012,Z7559,Z3012,Z3012⟩⟩,⟨⟨Z406,Z4446,Z406,Z406⟩,⟨Z1307,(R Z5694 u120 120),Z1307,Z1307⟩,⟨(R u60 Z2254 60),(R Z6666 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3335⟩,⟨⟨Z606,Z4763,Z606,Z606⟩,⟨(R (R Z1464 u84 84) u124 124),Z6050,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u64 Z2454 64),(R Z7070 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4008,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z985 u84 84),(R Z5003 u12 12),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1756,(R Z6334 u80 80),Z1756,Z1756⟩,⟨(R (R Z2781 u120 120) u126 126),Z7496,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z303,(R Z4238 u120 120),Z303,Z303⟩,⟨Z1175,(R Z5357 u84 84),Z1175,Z1175⟩,⟨(R u109 Z2110 109),Z6536,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7789,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4540 u120 120),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1347,Z5802,Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R Z6780 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3390⟩,⟨⟨Z694,Z4804,Z694,Z694⟩,⟨(R u93 Z1493 93),Z6086,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z7165,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),(R (R Z4899 u120 120) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R Z6174 u80 80),Z1553,Z1553⟩,⟨(R u49 Z2531 49),Z7311,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R Z4088 u12 12),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u93 Z1077 93),(R (R Z5056 u12 12) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1864 100),Z6412,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2850,Z7519,Z2850,Z2850⟩⟩,⟨⟨Z357,(R (R Z4300 u84 84) u120 120),Z357,Z357⟩,⟨Z1205,Z5437,Z1205,Z1205⟩,⟨Z2186,Z6586,Z2186,Z2186⟩,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R Z534 u12 12),(R Z4704 u126 126),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1389,Z5964,Z1389,Z1389⟩,⟨(R u45 Z2338 45),(R Z6934 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4933 u12 12) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),Z6224,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2588 49),(R Z7402 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4124,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,(R Z5181 u126 126),Z1127,Z1127⟩,⟨Z1956,Z6454,Z1956,Z1956⟩,⟨Z2965,(R Z7541 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z373,Z4366,Z373,Z373⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5568 u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2225,(R Z6632 u52 52),Z2225,Z2225⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z560,(R Z4740 u12 12),Z560,Z560⟩,⟨(R u60 Z1417 60),Z6010,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2411 109),Z6957,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z931 u84 84),(R Z4974 u12 12),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6298 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z7445 u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,(R Z4183 u126 126),Z289,Z289⟩,⟨Z1154,(R (R Z5308 u120 120) u126 126),Z1154,Z1154⟩,⟨(R (R u103 Z2027 103) u104 104),Z6500,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z3042,Z7575,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z434 65),Z4466,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R Z5700 u126 126),Z1321,Z1321⟩,⟨Z2272,Z6678,Z2272,Z2272⟩,Z3353⟩,⟨⟨(R Z616 u80 80),Z4777,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1474 29),Z6058,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7082,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4034 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,(R Z5011 u12 12),Z991,Z991⟩,⟨(R (R Z1788 u36 36) u39 39),Z6358,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R Z2785 u126 126),Z7502,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4248 u126 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1181,(R Z5368 u84 84),Z1181,Z1181⟩,⟨Z2136,(R Z6546 u52 52),Z2136,Z2136⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7835 u52 52),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z496,Z4551,Z496,Z496⟩,⟨Z1354,Z5810,Z1354,Z1354⟩,⟨(R u109 Z2318 109),(R Z6788 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3401⟩,⟨⟨Z715,Z4833,Z715,Z715⟩,⟨(R u93 Z1497 93),Z6094,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z7204,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z781,(R Z4907 u12 12),Z781,Z781⟩,⟨(R u93 Z1580 93),Z6190,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z7315,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z178,(R Z4099 u12 12),Z178,Z178⟩,⟨Z1107,(R Z5073 u84 84),Z1107,Z1107⟩,⟨(R (R u100 Z1869 100) u104 104),Z6422,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u64 Z2860 64),Z7524,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z361,(R Z4312 u84 84),Z361,Z361⟩,⟨Z1213,Z5476,Z1213,Z1213⟩,⟨Z2191,(R Z6602 u104 104),Z2191,Z2191⟩,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z542,(R (R Z4716 u120 120) u126 126),Z542,Z542⟩,⟨Z1393,Z5978,Z1393,Z1393⟩,⟨(R u109 Z2359 109),(R Z6941 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4943 u12 12) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1653 u80 80),Z6237,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2602 113),(R Z7406 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,Z4134,Z261,Z261⟩,⟨Z1134,(R Z5196 u84 84),Z1134,Z1134⟩,⟨Z1969,(R Z6462 u104 104),Z1969,Z1969⟩,⟨(R Z2996 u124 124),(R Z7546 u52 52),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z385,Z4386,Z385,Z385⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5582 u120 120) u126 126),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2238,Z6640,Z2238,Z2238⟩,Z3317⟩,⟨⟨Z564,(R (R Z4747 u12 12) u120 120),Z564,Z564⟩,⟨(R Z1434 u12 12),Z6022,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2421 109),(R Z6986 u52 52),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3984,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,(R Z4985 u12 12),Z941,Z941⟩,⟨(R Z1734 u36 36),(R Z6306 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2731,(R Z7481 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z294,Z4194,Z294,Z294⟩,⟨Z1165,(R Z5322 u84 84),Z1165,Z1165⟩,⟨Z2046,(R Z6510 u52 52),Z2046,Z2046⟩,⟨(R Z3048 u124 124),Z7624,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z459,(R Z4498 u120 120),Z459,Z459⟩,⟨Z1329,(R Z5743 u120 120),Z1329,Z1329⟩,⟨(R u100 Z2279 100),Z6683,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3372⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4785 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z6068,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z7086,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4054 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,(R Z5036 u12 12),Z997,Z997⟩,⟨(R u100 Z1799 100),(R Z6370 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2809,(R Z7506 u52 52),Z2809,Z2809⟩⟩,⟨⟨Z334,(R Z4262 u84 84),Z334,Z334⟩,⟨Z1187,(R (R Z5388 u84 84) u126 126),Z1187,Z1187⟩,⟨Z2151,Z6554,Z2151,Z2151⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z502,(R Z4614 u126 126),Z502,Z502⟩,⟨Z1368,(R Z5845 u126 126),Z1368,Z1368⟩,⟨(R u109 Z2322 109),Z6803,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3422⟩,⟨⟨Z722,Z4858,Z722,Z722⟩,⟨(R u29 Z1505 29),Z6116,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),Z7208,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z791,(R (R Z4917 u12 12) u120 120),Z791,Z791⟩,⟨(R u93 Z1590 93),(R Z6204 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),Z7320,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4108 u12 12) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1116,Z5096,Z1116,Z1116⟩,⟨Z1924,Z6432,Z1924,Z1924⟩,⟨(R u113 Z2934 113),Z7528,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z365,Z4322,Z365,Z365⟩,⟨Z1220,(R Z5499 u120 120),Z1220,Z1220⟩,⟨Z2199,(R Z6610 u104 104),Z2199,Z2199⟩,(R u64 Z3273 64)⟩,⟨⟨Z546,(R Z4731 u126 126),Z546,Z546⟩,⟨Z1406,Z5992,Z1406,Z1406⟩,⟨Z2382,Z6949,Z2382,Z2382⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z900,(R (R (R Z4950 u12 12) u84 84) u126 126),Z900,Z900⟩,⟨(R (R Z1657 u80 80) u128 128),Z6254,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2612 113),(R Z7411 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z270,Z4163,Z270,Z270⟩,⟨Z1140,Z5242,Z1140,Z1140⟩,⟨(R Z1974 u104 104),(R Z6472 u52 52),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z3005 60),(R Z7552 u52 52),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4414 u126 126),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1286 93),(R Z5643 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,(R Z6658 u52 52),Z2242,Z2242⟩,Z3321⟩,⟨⟨Z599,(R Z4752 u84 84),Z599,Z599⟩,⟨Z1451,Z6038,Z1451,Z1451⟩,⟨Z2435,Z7039,Z2435,Z2435⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3991,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z960,(R Z4997 u12 12),Z960,Z960⟩,⟨(R u100 Z1749 100),(R Z6322 u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2749,Z7492,Z2749,Z2749⟩⟩,⟨⟨Z298,Z4211,Z298,Z298⟩,⟨Z1171,(R Z5343 u84 84),Z1171,Z1171⟩,⟨(R Z2054 u39 39),Z6518,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u60 Z3055 60),Z7679,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z478,Z4531,Z478,Z478⟩,⟨Z1336,(R Z5752 u126 126),Z1336,Z1336⟩,⟨(R u45 Z2300 45),Z6704,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3382⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4793 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R Z6078 u52 52),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),Z7090,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3594⟩⟩,⟨⟨⟨Z139,(R (R Z4060 u12 12) u84 84),Z139,Z139⟩,⟨Z1006,(R Z5042 u12 12),Z1006,Z1006⟩,⟨(R u100 Z1847 100),(R Z6380 u52 52),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u103 Z2832 103),Z7510,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4277 u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1193,(R Z5402 u84 84),Z1193,Z1193⟩,⟨Z2176,Z6564,Z2176,Z2176⟩,Z3183⟩,⟨⟨Z509,(R Z4667 u126 126),Z509,Z509⟩,⟨Z1380,(R Z5862 u126 126),Z1380,Z1380⟩,⟨(R u109 Z2326 109),(R Z6823 u52 52),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩,⟨⟨Z741,Z4875,Z741,Z741⟩,⟨(R u29 Z1509 29),Z6130,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),(R Z7267 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25857 ok25857)
