import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s31269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 57349) (lf 57349)) (node (lf 53328528793629) (lf 774704908015599644) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 1130538755527983112) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 1107967979624333334) (lf 1827031) (lf 1827031))) (node (node (lf 145140366778374) (lf 3178833) (lf 145140366778374) (lf 145140366778374)) (node (lf 11611234443) (lf 1135030261601239136) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 891797948437413910) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 9002983982254581809200) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222791) (lf 123156242301024) (lf 11745222791) (lf 11745222791)) (node (lf 106114751783057) (lf 7896026214343152943150) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 1044931880975925296) (lf 5839167571) (lf 5839167571)) (lf 7584161873)) (node (node (lf 87421443301511) (lf 1134993977180651550) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543157) (lf 9298122889031309770816) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 1130538762238869612) (lf 123709622509781) (lf 123709622509781)) (lf 1040507))) (node (node (node (lf 1204363) (lf 3162407) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 864785696656195628) (lf 12148121765) (lf 12148121765)) (node (lf 14295834757) (lf 1062934733606715404) (lf 14295834757) (lf 14295834757)) (node (lf 123709958095064) (lf 1107982273275625504) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 8265042150715703230492) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 138003205521440) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 8781713137456840015942) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256140) (lf 810742495423397932) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64325255864357) (lf 9298023803242437673012) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416787) (lf 1130534360702631992) (lf 16443416787) (lf 16443416787)) (lf 139104664576213)) (node (node (lf 101715094462613) (lf 95667176210478) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 1135017065582559304) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 8707610875103090622472) (lf 761931) (lf 761931)) (lf 1148555360443547838))) (node (node (node (lf 11074117765) (lf 3244337) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 900818891721736244) (lf 15503646887) (lf 15503646887)) (node (lf 15503909063) (lf 1130512367651176462) (lf 15503909063) (lf 15503909063)) (node (lf 1990891) (lf 1108015258624950304) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 3449251) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 8265042151815214858270) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027382927) (lf 972867689868099620) (lf 14027382927) (lf 14027382927)) (node (lf 139104127590605) (lf 9076897081329353392216) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182981046450943836164) (lf 85772108693532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424645268) (lf 8265006136212335362102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 1130538759688732742) (lf 65426780905495) (lf 65426780905495)) (lf 140204310421719)) (node (node (lf 237595) (lf 918839886764146752) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 9372081019704308629600) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 792710503452639244) (lf 1728667) (lf 1728667)) (lf 8389533793))) (node (node (node (lf 9597689991) (lf 3473723) (lf 9597689991) (lf 9597689991)) (node (lf 15637815461) (lf 1008916277895102536) (lf 15637815461) (lf 15637815461)) (node (lf 14564270279) (lf 1130500273425743892) (lf 14564270279) (lf 14564270279)) (node (lf 15906676901) (lf 8707836070477622345764) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582794) (lf 109962102702152) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715651726) (lf 7084369473998944649260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418185) (lf 1130531060959739942) (lf 62127843418185) (lf 62127843418185)) (lf 17114718439)) (node (node (lf 7822230220957885309074) (lf 774704907478728732) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 7822320312737077985344) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1130537661385048152) (lf 135804116066455) (lf 135804116066455)) (lf 974937)) (node (node (lf 990895282651873428) (lf 1135019265948090444) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 1130500272620437512) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1107963581577822222) (lf 14832804045) (lf 14832804045)) (lf 3211529)))) (node (node (node (node (lf 548869) (lf 3473693) (lf 548869) (lf 548869)) (node (lf 1297089473536073758) (lf 900805697582202908) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 4362477601) (lf 698140415009931276) (lf 4362477601) (lf 4362477601)) (node (lf 1826975) (lf 8707800033984021921814) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499207) (lf 3391829) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 1144052854018785404) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 1044920335768289302) (lf 1679563) (lf 1679563)) (node (lf 16040911047) (lf 7674737348549831868472) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015053) (lf 783715955829489692) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460881) (lf 8265006131814288850990) (lf 12953460881) (lf 12953460881)) (node (lf 16309215443) (lf 1130534360165761072) (lf 16309215443) (lf 16309215443)) (lf 1990771)) (node (node (lf 118207768879239) (lf 819749699845537836) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 1135012667536048192) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441666201) (lf 1130538762775740532) (lf 119311441666201) (lf 119311441666201)) (lf 2056427))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 1008900884732313644) (lf 15369412773) (lf 15369412773)) (node (lf 116561924391044) (lf 1098963530625744908) (lf 116561924391044) (lf 116561924391044)) (node (lf 843877) (lf 1107986671322202144) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 918820093407363100) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513101) (lf 130852286480416) (lf 15906513101) (lf 15906513101)) (node (lf 16040943819) (lf 9002983999846767853648) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 1135001675037114412) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 900818889037381684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449557) (lf 1130517868967493702) (lf 16443449557) (lf 16443449557)) (lf 139104664330421)) (node (node (lf 119309428007063) (lf 954862086713409588) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 1008918474234003532) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 8560117987306438590472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523849841))) (node (node (node (lf 1351813) (lf 3506485) (lf 1351813) (lf 1351813)) (node (lf 11879637157) (lf 864791194214334518) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 1044920335231418382) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 7305703376888051138596) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (node (lf 91276186993368266130636814) (lf 918821192918990878) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13624729743) (lf 1098968479434702884) (lf 13624729743) (lf 13624729743)) (node (lf 1135037413930598572) (lf 9076897090125446414440) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235091) (lf 98966248226868) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 7896107283534492270646) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1130531063778312272) (lf 119311441748167) (lf 119311441748167)) (lf 140204310192311)) (node (node (lf 1302683) (lf 105562780860480) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 130852286586990) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 7674584201973245181964) (lf 1810525) (lf 1810525)) (lf 925761))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 12416589961) (lf 1008918476918358092) (lf 12416589961) (lf 12416589961)) (node (lf 128107132035271) (lf 1044920335634071572) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 7969822193439333613606) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750411) (lf 138549405024380) (lf 25840603750411) (lf 25840603750411)) (node (lf 62125695688749) (lf 864785693971841068) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078755400) (lf 1098969578946330662) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 62129856946225)) (node (node (lf 1237015) (lf 954848892573876252) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 9298059838636526469184) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 1071984265065775208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986683961)) (node (node (lf 18144022421519) (lf 1135023663994601556) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 1130512367248523272) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 9076861011850404134926) (lf 14832738461) (lf 14832738461)) (lf 3326217)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1134992878205894684) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 828747552983023628) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332287299617) (lf 936838887815544864) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 84122371432581) (lf 3359063) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 774704905331245084) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 1130537656955863062) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 9003074058645175894072) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559503) (lf 1134996726765027356) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148170899) (lf 1144009971320356910) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262711230546) (lf 1130538758212337712) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 16577880275)) (node (node (lf 100615985488007) (lf 954857688666898476) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 954873079682203720) (lf 12953526453) (lf 12953526453)) (node (lf 123709622395033) (lf 6124994647185017716744) (lf 123709622395033) (lf 123709622395033)) (lf 1139548161054703836))) (node (node (node (lf 1409392645) (lf 3440941) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 819750799894036526) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 698140415144149006) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1107999865461932064) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 783713204097630238) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832738445) (lf 138005219033120) (lf 14832738445) (lf 14832738445)) (node (lf 68727060930637) (lf 9003074071839315427408) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 900825489529700416) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 954862084565925940) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832803989) (lf 1130531063107223622) (lf 14832803989) (lf 14832803989)) (lf 1103514964915290292)) (node (node (lf 119309428007049) (lf 1144013271063314484) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056371) (lf 1008922872280514644) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 8707800026287440527368) (lf 2056413) (lf 2056413)) (lf 1040481))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 12416589991) (lf 100065759592502) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 1130534357884059662) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 7674737337554715590692) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524477583) (lf 1144001175227334686) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 1130504672680280102) (lf 16040648847) (lf 16040648847)) (lf 1135037413527748780)) (node (node (lf 117108525703317) (lf 112160387760204) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258023) (lf 9371846809433940754486) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653084887) (lf 1130537660848177232) (lf 135804653084887) (lf 135804653084887)) (lf 1112522164304265398)) (node (node (lf 18143888187405) (lf 954873081829687368) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 1130484879457419272) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 8707691942095406694412) (lf 6241820701) (lf 6241820701)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 828759099600830600) (lf 963886878691082324) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595147913) (lf 1130534358286712852) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 9076770953051996094502) (lf 7047274535) (lf 7047274535))) (node (node (lf 1215997190170861574) (lf 94568939978796) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11216124835161333678124) (lf 900814490990870572) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101206729) (lf 828759098861748272) (lf 15101206729) (lf 15101206729)) (lf 7584210993)) (node (node (lf 47832447049751) (lf 1144000076923781148) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 9298077853035035983936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 1130538761970434152) (lf 48934106603593) (lf 48934106603593)) (lf 7852597337)) (node (node (lf 86441664369572064459407374) (lf 1144031962760986710) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 1130531058946473992) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 9002758786880050085908) (lf 6510338079) (lf 6510338079)) (lf 3293453)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 900806797093830686) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 972862741059141644) (lf 581699) (lf 581699)) (node (lf 123710025179345) (lf 1098969576328445984) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10268844169) (lf 3490135) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238059478307651620) (lf 7379562406379015110684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 137999849668640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161865) (lf 8707800060372300988486) (lf 7584161865) (lf 7584161865))) (node (node (lf 114910844559497) (lf 783720896249823267) (lf 114910844559497) (lf 114910844559497)) (node (lf 8929043885775664726162) (lf 7379562419573154644020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879316) (lf 1044936279022436408) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389566549)) (node (node (lf 7896026202252887867526) (lf 1144008873016803372) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 9371909869724328706120) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 977398781112287384) (lf 1107960283042938888) (lf 977398781112287384) (lf 977398781112287384)) (lf 9335178535360133824700))) (node (node (node (lf 10000343173) (lf 3457327) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 95667713081390) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 747682759824424974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1062977062656868384) (lf 1876131) (lf 1876131))) (node (node (lf 9887797112474035109892) (lf 3244399) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 26941189316623) (lf 8265006123018195828766) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730827) (lf 891802896575283236) (lf 16040730827) (lf 16040730827)) (node (lf 110016824881924623630630956) (lf 9076843038133824847960) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220629) (lf 123156241973344) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1135006070466281524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 1130534361642156102) (lf 48934106587207) (lf 48934106587207)) (lf 8523800663)) (node (node (lf 7969822186296669536392) (lf 100065222721590) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227824150015983770) (lf 1144031961552912470) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 8781713103371979554824) (lf 2056415) (lf 2056415)) (lf 8523620417))) (node (node (node (lf 4764852231) (lf 3309881) (lf 4764852231) (lf 4764852231)) (node (lf 15637880999) (lf 1008911879848591424) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874249) (lf 1130538755930636302) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908965) (lf 8707800041680603316260) (lf 1908965) (lf 1908965))) (node (node (lf 112711552966797) (lf 94568939913260) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971407) (lf 8264952087519248678956) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978771065159822) (lf 1130517866820010022) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 13503521126143666995246)) (node (node (lf 99516339626117) (lf 10201727088) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 1008906379606097974) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 1062968269717995608) (lf 135804250415255) (lf 135804250415255)) (lf 7986913385)) (node (node (lf 85837127663780156267462668) (lf 1135017066924834888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091061) (lf 738675560167014408) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 8707908114877520871436) (lf 15101305045) (lf 15101305045)) (lf 3449251))) (node (node (node (lf 145136138895364) (lf 3391821) (lf 145136138895364) (lf 145136138895364)) (node (lf 1044936280432230536) (lf 117657945636950) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15638143177) (lf 1130494776001740822) (lf 15638143177) (lf 15638143177)) (node (lf 7986798663) (lf 8707755012281399296048) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745239183) (lf 109961363914787) (lf 11745239183) (lf 11745239183)) (node (lf 11879702701) (lf 7527082325669036064814) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 936845489918836784) (lf 123709085556881) (lf 123709085556881)) (lf 62129722695729)) (node (node (lf 10256777044239291965446) (lf 954849992085504030) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515577) (lf 9298113881832055013440) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 1130537662727225452) (lf 5973401673) (lf 5973401673)) (lf 860217)) (node (node (lf 999886538786652302) (lf 138548129792112) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 1130534357481406472) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 8707908119275567382548) (lf 15101321431) (lf 15101321431)) (lf 3490067))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 90117) (lf 90117)) (node (lf 53330676293663) (lf 783712107270357020) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953509409) (lf 698136016963354636) (lf 35737953509409) (lf 35737953509409)) (node (lf 17114587351) (lf 7674584207470803320854) (lf 17114587351) (lf 17114587351))) (node (node (lf 145140366778372) (lf 3244369) (lf 145140366778372) (lf 145140366778372)) (node (lf 15772000427) (lf 1144037460855996512) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 1130512368188047382) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 9003074054247129382960) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745353871) (lf 10939990128) (lf 11745353871) (lf 11745353871)) (node (lf 12953460909) (lf 9297978763947629002798) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 1130531061630828592) (lf 14430150867) (lf 14430150867)) (lf 7584161841)) (node (node (lf 100615985504407) (lf 1144001176435408926) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405158271937331252) (lf 1008911877164236864) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441764505) (lf 1130537662861443182) (lf 119311441764505) (lf 119311441764505)) (lf 2072827))) (node (node (node (lf 1335435) (lf 3211559) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 900814493675225132) (lf 11611185285) (lf 11611185285)) (node (lf 15369576581) (lf 1062926486128656396) (lf 15369576581) (lf 15369576581)) (node (lf 123709958095056) (lf 972878680487821344) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1006739467) (lf 3408225) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 900805694897848348) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480331) (lf 127553751547936) (lf 15906480331) (lf 15906480331)) (node (lf 16040960235) (lf 9003074066341757288518) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489248256136) (lf 900814494413422636) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325255864341) (lf 9371810779537410097204) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916693) (lf 1130537659237564472) (lf 14295916693) (lf 14295916693)) (lf 139104664576181)) (node (node (lf 119307280507029) (lf 1135002773273673774) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056381) (lf 1144024264971518024) (lf 2056381) (lf 2056381)) (node (lf 1007711) (lf 8707655911099364409352) (lf 1007711) (lf 1007711)) (lf 1148555359906676926))) (node (node (node (lf 1155205) (lf 3309873) (lf 1155205) (lf 1155205)) (node (lf 15503515783) (lf 98966247964724) (lf 15503515783) (lf 15503515783)) (node (lf 14430036103) (lf 936833944174329870) (lf 14430036103) (lf 14430036103)) (node (lf 1925283) (lf 1108016358136594464) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3187075) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637770711055) (lf 900806794409476126) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966988943) (lf 1044925283906158628) (lf 14966988943) (lf 14966988943)) (node (lf 139104127590573) (lf 8781713156148537688168) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645083369476) (lf 86871620321310) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 864791191529979958) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 972891879123910736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310421687)) (node (node (lf 253979) (lf 954868683783176256) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 1144052852273938544) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 1062926485121400844) (lf 2056395) (lf 2056395)) (lf 8389533761))) (node (node (node (lf 10134560903) (lf 3506491) (lf 10134560903) (lf 10134560903)) (node (lf 12416491657) (lf 109961364242504) (lf 12416491657) (lf 12416491657)) (node (lf 15638012103) (lf 1130504671472320532) (lf 15638012103) (lf 15638012103)) (node (lf 2007269) (lf 8707908128071660404772) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980775231620) (lf 109960827043907) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 7379562415175108132908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513262256791060552) (lf 1062940781927301158) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 17114718383)) (node (node (lf 7822230218758660702340) (lf 810733704497758236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 7896107289032050409536) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 1130538760896692312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 974905)) (node (node (lf 990895282651873420) (lf 1144026465202847820) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 828747552714588168) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 7674584203072756809742) (lf 16980353237) (lf 16980353237)) (lf 3227913)))) (node (node (node (node (lf 90119) (lf 3490077) (lf 90119) (lf 90119)) (node (lf 303139) (lf 963856092365504540) (lf 303139) (lf 303139)) (node (lf 96716463925156082222497824) (lf 738675560435449868) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 17114587295) (lf 9076861016248450646038) (lf 17114587295) (lf 17114587295))) (node (node (lf 10268778631) (lf 3424597) (lf 10268778631) (lf 10268778631)) (node (lf 26941055131685) (lf 711654510547943452) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 1130531059885998102) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 8560181064089500958776) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 810737553593761820) (lf 114908697059469) (lf 114908697059469)) (node (lf 864788446912544912) (lf 864786793483468846) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 1098975076504469552) (lf 14430134419) (lf 14430134419)) (lf 16577896691)) (node (node (lf 118209782161559) (lf 864785696119324716) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 1144019866925006912) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493385) (lf 8707493781512778776584) (lf 123709622493385) (lf 123709622493385)) (lf 2072701))) (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 94568201453612) (lf 15369281669) (lf 15369281669)) (node (lf 125358017413252) (lf 1130537656284774412) (lf 125358017413252) (lf 125358017413252)) (node (lf 876645) (lf 1062958370958917664) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 1008892085954936860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432077) (lf 135247849324571) (lf 14027432077) (lf 14027432077)) (node (lf 16040943787) (lf 8707908152260916215888) (lf 16040943787) (lf 16040943787))) (node (node (lf 82814444134824463330082835) (lf 900815593925050414) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 9298059832039456702516) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368533) (lf 972886381565771846) (lf 14564368533) (lf 14564368533)) (lf 1135041812513980628)) (node (node (lf 101715094446217) (lf 1008905282241953844) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056383) (lf 1135019264605814860) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 8707691939896383438856) (lf 1827037) (lf 1827037)) (lf 8523849825))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 900819991233364022) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 1130531059349127182) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 7674638258362913259556) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169894) (lf 963857189192777758) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040681615) (lf 1107975678689460260) (lf 16040681615) (lf 16040681615)) (node (lf 1067481769849749676) (lf 9076870070726705397868) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626131) (lf 100065759854646) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 8265042165009354391606) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 1062963871671484496) (lf 135804250415315) (lf 135804250415315)) (lf 1144050111280365782)) (node (node (lf 1269907) (lf 1135012668878323776) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 698134917183275016) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 7969732107153134878732) (lf 6510321749) (lf 6510321749)) (lf 794689))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 15637881009) (lf 112160387498060) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614601) (lf 1130531059751780372) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 9076626837863919976486) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879698046982) (lf 139648916652158) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62126769446959) (lf 9298023798844391161900) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432137) (lf 1130537658029604902) (lf 14027432137) (lf 14027432137)) (lf 7584211049)) (node (node (lf 30238650327059) (lf 1008892088102420508) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 9371846814931498893376) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1130534363923857512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 958569)) (node (node (lf 86440483642843358226989070) (lf 1008923973939626070) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953575607) (lf 936833943771676680) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 1044916484389994516) (lf 16980353181) (lf 16980353181)) (lf 3178765)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 1144000077460652060) (lf 1400995) (lf 1400995)) (node (lf 106115624304816) (lf 891797947766325260) (lf 106115624304816) (lf 106115624304816)) (node (lf 6510288929) (lf 1044925280483049504) (lf 6510288929) (lf 6510288929))) (node (node (lf 9731907717) (lf 3408215) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416781) (lf 783712104586002460) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710733) (lf 1130538756467507222) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266164902) (lf 9076861034940148318264) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316510998665) (lf 783715955963707422) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308936883) (lf 7379517383576880857140) (lf 16308936883) (lf 16308936883)) (node (lf 12544200349672429731860) (lf 1130512370469748792) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16577880243)) (node (node (lf 6715326495144419672198) (lf 1008900884195442732) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 9298113886230101524552) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627905638600) (lf 7305586267904576503816) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 1139548161054703804))) (node (node (node (lf 2483134469) (lf 3457325) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199943) (lf 864786796167823406) (lf 30239724199943) (lf 30239724199943)) (node (lf 56630687899719) (lf 1130485979371716622) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 1044953867785797664) (lf 1892581) (lf 1892581))) (node (node (lf 24740957888523) (lf 3195245) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 7379508364282998194206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480269) (lf 747687708499165220) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930605) (lf 9076861048134287851600) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 8265105214304626065460) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 1062958374113345606) (lf 16443416725) (lf 16443416725)) (lf 9298262528114529304756)) (node (node (lf 828746454143238280) (lf 864791193677463606) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 1135023662652325972) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 8707836055084459556872) (lf 1810587) (lf 1810587)) (lf 1040449))) (node (node (node (lf 4764803079) (lf 3506487) (lf 4764803079) (lf 4764803079)) (node (lf 11879637129) (lf 900825488791502912) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 1098963530759962638) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 8707755005684329529380) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 6641611587432091074604) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845455) (lf 891803996086911014) (lf 16040845455) (lf 16040845455)) (lf 1957999)) (node (node (lf 99516071190661) (lf 116558434271316) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 918834387058524214) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 1130538760359821392) (lf 122610110881943) (lf 122610110881943)) (lf 1144050110474928310)) (node (node (lf 51129505521685) (lf 963880281084444744) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980123837) (lf 698140414741495816) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 8707754992490189996044) (lf 8389369933) (lf 8389369933)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432230564) (lf 116558434009172) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14564335817) (lf 1130537656821645332) (lf 14564335817) (lf 14564335817)) (node (lf 7986864231) (lf 8707908129171172032550) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956875) (lf 95668451606574) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862660497452) (lf 7822338316140471222316) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14027399313) (lf 1130504673351368752) (lf 14027399313) (lf 14027399313)) (lf 62129856716849)) (node (node (lf 10256632915856606773254) (lf 783713206245113886) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 9371864829330008408128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 1071986464089030764) (lf 5973401685) (lf 5973401685)) (lf 7852597305)) (node (node (lf 105014031999119) (lf 123154966904928) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 1062934733338279944) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 8707754996888236507156) (lf 8523604055) (lf 8523604055)) (lf 3162383)))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1138823) (lf 1138823)) (node (lf 10773348927599370608674) (lf 1008893188150919198) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14295867593) (lf 1130522263121756172) (lf 14295867593) (lf 14295867593)) (node (lf 123709890961617) (lf 1107976775717404704) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13490069641) (lf 3178841) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307651596) (lf 8265006121918684200988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153036) (lf 96767425511456) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13282160193960349040712) (lf 8707836089169320017990) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 792713258540826760) (lf 783720904101576748) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230484) (lf 1130531062167699512) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 8389566517)) (node (node (lf 7896026205551489900678) (lf 864786795630952494) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 1008916275210747976) (lf 1564861) (lf 1564861)) (node (lf 1008925627905540248) (lf 7674584199774221926408) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2089087))) (node (node (node (lf 11074084997) (lf 3506479) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 1135002773810544686) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736550504384708614) (lf 792718756098211854) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 1099005860212703264) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 864777997390446622) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415695) (lf 1130512369127571492) (lf 14027415695) (lf 14027415695)) (node (lf 110016382146554406048989228) (lf 8781713147352444665944) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29139004465171) (lf 1144037461594194016) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 1144013269855240244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1098987171132375110) (lf 65426915254343) (lf 65426915254343)) (lf 8523800631)) (node (node (lf 972878684850667656) (lf 1135007171320184886) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548349) (lf 9372081014206750490710) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 9003074032256896827400) (lf 1826971) (lf 1826971)) (lf 1024113))) (node (node (node (lf 2617434119) (lf 3359035) (lf 2617434119) (lf 2617434119)) (node (lf 15637733513) (lf 105563317731392) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745161) (lf 738675560972320788) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 8781587017975575740452) (lf 15638241445) (lf 15638241445))) (node (node (lf 6346382602072256233604) (lf 94567664214060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 810742498443296812) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 972868789379727398) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 13503584177088541573166)) (node (node (lf 117110136348821) (lf 138548666826876) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 1135007169977909302) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1130533263338471512) (lf 118211661586583) (lf 118211661586583)) (lf 7986913369)) (node (node (lf 103914386137229) (lf 1144024266179592264) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 747682759421771784) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 9003074034455920082956) (lf 15101305037) (lf 15101305037)) (lf 3514795))) (node (node (node (lf 1188989884648439812) (lf 3440973) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1044936280432214152) (lf 1135024764043100246) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14564270217) (lf 792718756635082774) (lf 14564270217) (lf 14564270217)) (node (lf 7986798631) (lf 8560226095687728234544) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480971) (lf 109962102767688) (lf 10671480971) (lf 10671480971)) (node (lf 106114751783085) (lf 810743597954924590) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 1130517867491098672) (lf 123709085524113) (lf 123709085524113)) (lf 7584194641)) (node (node (lf 87421443301523) (lf 963857191340261406) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 9371900858127027437632) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288981) (lf 1108015258624950299) (lf 6510288981) (lf 6510288981)) (lf 729145)) (node (node (lf 999903581552459926) (lf 139647641436272) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 1098963530357309448) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 9003056024455457079316) (lf 1843423) (lf 1843423)) (lf 3195157))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 810733705034629148) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362543153) (lf 698139315498287116) (lf 4362543153) (lf 4362543153)) (node (lf 14967038111) (lf 7305658333195195957270) (lf 14967038111) (lf 14967038111))) (node (node (lf 84122371432583) (lf 3293521) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452171) (lf 138548666663024) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 936833944711200790) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 9076861030542101807152) (lf 15638257831) (lf 15638257831))) (node (node (lf 6420178585566483398790) (lf 138549405089916) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686289) (lf 9371765740242601426990) (lf 11879686289) (lf 11879686289)) (node (lf 16309199059) (lf 1062946279485440048) (lf 16309199059) (lf 16309199059)) (lf 62129454063665)) (node (node (lf 118208171548823) (lf 783720902826508332) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 9298167925027583557696) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 1108016360619688046) (lf 123709622509769) (lf 123709622509769)) (lf 2089211))) (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 918828892184739884) (lf 15369347237) (lf 15369347237)) (node (lf 14295867525) (lf 1071941932861472780) (lf 14295867525) (lf 14295867525)) (node (lf 123709958062288) (lf 1044936275599491104) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 9298059818845317169180) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980237) (lf 138004279394336) (lf 13758980237) (lf 13758980237)) (node (lf 15906726091) (lf 9076861042636729712710) (lf 15906726091) (lf 15906726091))) (node (node (lf 936845489248239752) (lf 918828892922937388) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987297813) (lf 7822320306140008218676) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832836821) (lf 1130538758749208632) (lf 14832836821) (lf 14832836821)) (lf 139104664461525)) (node (node (lf 101715094462601) (lf 864790094165835828) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 9372081006510169096264) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 7305739390291907379208) (lf 680011) (lf 680011)) (lf 9408965512754617893054))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 1135006072345428020) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789254) (lf 1130517865209397262) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1990819) (lf 1108019656671526944) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3219847) (lf 95118293049483) (lf 95118293049483)) (node (lf 61027123585063) (lf 9298059819944828796958) (lf 61027123585063) (lf 61027123585063)) (node (lf 16040730767) (lf 1062939682415673380) (lf 16040730767) (lf 16040730767)) (node (lf 139104127393965) (lf 9003074085033454960744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86321931657363) (lf 94568201715756) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 9298023804341949300790) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 1130522267685158992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140204310323415)) (node (node (lf 221203) (lf 963875883037933632) (lf 221203) (lf 221203)) (node (lf 8389107765) (lf 96767426125872) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 1107962482066194444) (lf 1663131) (lf 1663131)) (lf 8389402689))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 15637880997) (lf 1135017067461705800) (lf 15637880997) (lf 15637880997)) (node (lf 13490512009) (lf 891797948303196180) (lf 13490512009) (lf 13490512009)) (node (lf 16443547813) (lf 9003074047650059616292) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980976582788) (lf 123156242235488) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1450033) (lf 7527136367765052981292) (lf 1450033) (lf 1450033)) (node (lf 1513271052884082760) (lf 1071947981182058534) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 1144045712696983726)) (node (node (lf 7822230220957683957892) (lf 864776900026302492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 8265042170506912530496) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 1062977065811017832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986815065)) (node (node (lf 8117414155484147122316) (lf 1008922874427998292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 1130504670667014152) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 8707836058382994440206) (lf 14832803997) (lf 14832803997)) (lf 3260681)))) (node (node (node (node (lf 155655) (lf 3522845) (lf 155655) (lf 155655)) (node (lf 319523) (lf 1008892088639291420) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 747682759690207244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 9076897045045469675542) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370119) (lf 3490133) (lf 110511187370119) (lf 110511187370119)) (node (lf 24741897609229) (lf 7379472334386467536924) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925323) (lf 1062934734277804054) (lf 1925323) (lf 1925323)) (node (lf 16577781959) (lf 8560226100085774745656) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316511015049) (lf 1008895937198424092) (lf 97316511015049) (lf 97316511015049)) (node (lf 3691421747) (lf 8265096203806836424750) (lf 3691421747) (lf 3691421747)) (node (lf 1089988771796639890) (lf 1130537658700693552) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16443662547)) (node (node (lf 100615985488019) (lf 900814493138354220) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 9372081002112122585152) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622493337) (lf 8707502788712033533960) (lf 123709622493337) (lf 123709622493337)) (lf 8389566573))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1135001674298916908) (lf 125905692565637) (lf 125905692565637)) (node (lf 125358554284164) (lf 1107970729880502284) (lf 125358554284164) (lf 125358554284164)) (node (lf 876647) (lf 1098987168514752544) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 1134992876326748188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 135250333057056) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 9003056057440805912656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 918829986595848227) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 918833287546896436) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 1130522267014070342) (lf 134704738771093) (lf 134704738771093)) (lf 1135041812513980596)) (node (node (lf 119307280490633) (lf 98965711093812) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 1144026463994773580) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 8707754990291166740488) (lf 1810643) (lf 1810643)) (lf 8523849793))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 11208532105) (lf 963870386016665654) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 1062934733740933134) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 7969786163542802956324) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169870) (lf 1008893185466564638) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845511) (lf 792724804284579878) (lf 16040845511) (lf 16040845511)) (node (lf 1135037413930401964) (lf 9076897092324469669996) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 86321931657349) (lf 105563317993536) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 900819988549009462) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 1071971070926241872) (lf 119311441748119) (lf 119311441748119)) (lf 1144050111280365750)) (node (node (lf 1269899) (lf 1144019868133081152) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 698136016694919176) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 7305703363693911605260) (lf 6241820749) (lf 6241820749)) (lf 7584096321))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 15637815433) (lf 1135019266484961356) (lf 15637815433) (lf 15637815433)) (node (lf 128107668906183) (lf 1062934734143586324) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 8560226090190170095654) (lf 7986815079) (lf 7986815079))) (node (node (lf 1215988393071165446) (lf 89620667891740) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 62126769446957) (lf 7527172396562072010796) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206733) (lf 1107976778201088038) (lf 15101206733) (lf 15101206733)) (lf 62129856913489)) (node (node (lf 47830836371475) (lf 85771571560476) (lf 47830836371475) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 8265060184905422045248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1099005862830047336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 958553)) (node (node (lf 86441664369572614550798358) (lf 117657408766038) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575599) (lf 972862740790706184) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 1107966880112705556) (lf 1826911) (lf 1826911)) (lf 3195149)))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 774706007527227422) (lf 1466531) (lf 1466531)) (node (lf 106115624272048) (lf 1130512367516958732) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510223393) (lf 1098968476816801824) (lf 6510223393) (lf 6510223393))) (node (node (lf 10268778629) (lf 3424599) (lf 10268778629) (lf 10268778629)) (node (lf 33538124849165) (lf 810733702350274588) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 90170355646496) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 9076897063737167347768) (lf 1908841) (lf 1908841))) (node (node (lf 114908697043081) (lf 900809546275553310) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282388627) (lf 8264961099116549947444) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1130517868027969592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9224480056519836713138)) (node (node (lf 7895918115861830975622) (lf 94567664582700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 963880278936961096) (lf 12416622745) (lf 12416622745)) (node (lf 8265118743802991411352) (lf 1044909887320227848) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 1139548161054572732))) (node (node (node (lf 2483200005) (lf 3506477) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 900815593186852910) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664485213765386246) (lf 85221680873486) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925349) (lf 1098997064119549984) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 810734801861902366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 792723704772952100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 8707908156658962727000) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 105564055928896) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 963869283820683316) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 1130533262130511942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1135041811574325428)) (node (node (lf 972861642219094152) (lf 900819990696493110) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056363) (lf 1008923971792142422) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 8707908112678497615880) (lf 1827027) (lf 1827027)) (lf 8523751521))) (node (node (node (lf 1543626759) (lf 3178809) (lf 1543626759) (lf 1543626759)) (node (lf 15637815463) (lf 918839887301017664) (lf 15637815463) (lf 15637815463)) (node (lf 57730333810761) (lf 1130537656418992142) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 7969930278730879074340) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221903) (lf 7084333445201925619756) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159878) (lf 1130512369261789222) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 69826572574767)) (node (node (lf 117108257235077) (lf 117657945899094) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 963870383332311094) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1044953871208480856) (lf 135804250415303) (lf 135804250415303)) (lf 9372058511608756486326)) (node (node (lf 85837127663781805736280084) (lf 1008916277358231624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 1130485978969063432) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 8560226075896518934540) (lf 6241755165) (lf 6241755165)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044931881714614408) (lf 1135023664531472468) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638077641) (lf 738675561106538518) (lf 15638077641) (lf 15638077641)) (node (lf 7449927751) (lf 9003074048749571244070) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956871) (lf 98966986489908) (lf 9731956871) (lf 9731956871)) (node (lf 1369155863667154990) (lf 918828889500385324) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 15101206673) (lf 891809493645049904) (lf 15101206673) (lf 15101206673)) (lf 7584194665)) (node (node (lf 10256777031044682629126) (lf 864777999537930270) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 8265096213702441074752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1130534364192292972) (lf 53332287348809) (lf 53332287348809)) (lf 7852466233)) (node (node (lf 122606218043535) (lf 1135030261064368224) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 1130533257969762312) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 8707800032884510294036) (lf 6376054815) (lf 6376054815)) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 86871620059166) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369609417) (lf 1044920335097200652) (lf 15369609417) (lf 15369609417)) (node (lf 1013431976714764496) (lf 972874282441244704) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13490135177) (lf 3277145) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577771) (lf 864776897878818844) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285802504204) (lf 108862053597216) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 15638257865) (lf 8707908146763358076998) (lf 15638257865) (lf 15638257865))) (node (node (lf 936828446616682632) (lf 783720897659125804) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 29140480991253) (lf 8265006135112823734324) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368595) (lf 1062950677531951160) (lf 14564368595) (lf 14564368595)) (lf 7852433461)) (node (node (lf 7896026205551422750854) (lf 900815592649981998) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 9298167929425630068808) (lf 1548467) (lf 1548467)) (node (lf 1008925627771322520) (lf 8707601867903835865096) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 115457101795695841518534718))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 11745419399) (lf 1144009973065302062) (lf 11745419399) (lf 11745419399)) (node (lf 14430052551) (lf 1130504671069667342) (lf 14430052551) (lf 14430052551)) (node (lf 1990887) (lf 1108013059601661984) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121271134789636) (lf 3482023) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 61026184060943) (lf 9298023791147809767454) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966988999) (lf 936838892849070116) (lf 14966988999) (lf 14966988999)) (node (lf 139104127639757) (lf 9003074076237361938520) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509587) (lf 138549404860528) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 9372080995515052818484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1130537660177088582) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 972878684850651272) (lf 1144014370574942262) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575925) (lf 1135030259722092640) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 9076861008551869251592) (lf 1728715) (lf 1728715)) (lf 1024097))) (node (node (node (lf 4764917767) (lf 3391803) (lf 4764917767) (lf 4764917767)) (node (lf 12416589989) (lf 1135012669415194688) (lf 12416589989) (lf 12416589989)) (node (lf 12101532535098593321030) (lf 747682760227078164) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16443613413) (lf 9002947946860493013028) (lf 16443613413) (lf 16443613413))) (node (node (lf 7526974222789667537028) (lf 95668451541038) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010555477762724118670) (lf 9297969755648862617644) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1130522264866586662) (lf 1712209) (lf 1712209)) (lf 13503584177088541540398)) (node (node (lf 6641530511650192507012) (lf 139648178454654) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 1144014369366868022) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1071975468972752984) (lf 135804116164759) (lf 135804116164759)) (lf 7986913337)) (node (node (lf 846763051944411276) (lf 1008918476381487180) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 1130494775062216712) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 9076861010750892507148) (lf 16980386013) (lf 16980386013)) (lf 3547567))) (node (node (node (lf 1188989884648439812) (lf 3457357) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154485291) (lf 1144031963297857622) (lf 3154485291) (lf 3154485291)) (node (lf 15638012041) (lf 1130500273559961622) (lf 15638012041) (lf 15638012041)) (node (lf 6912794663) (lf 8560262124484747264048) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 116559172534356) (lf 11745222795) (lf 11745222795)) (node (lf 97318524526737) (lf 7084369475098456277038) (lf 97318524526737) (lf 97318524526737)) (node (lf 1008921229187940496) (lf 972874286937866288) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7584194609)) (node (node (lf 100615582834835) (lf 1008893187614048286) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 8265105220901695832128) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 1108015261108060268) (lf 5973385289) (lf 5973385289)) (lf 7047159865)) (node (node (lf 999903581552459918) (lf 1144052853481914492) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 1130537656016338952) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 9076861015148939018260) (lf 17114603743) (lf 17114603743)) (lf 3277077))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 286725) (lf 286725)) (node (lf 1297071879269629980) (lf 864776900563173404) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4362543137) (lf 1130484879725854732) (lf 4362543137) (lf 4362543137)) (node (lf 2089183) (lf 8560226081394077073430) (lf 2089183) (lf 2089183))) (node (node (lf 9731907719) (lf 3375445) (lf 9731907719) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 139648178307184) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769480) (lf 1130522263792844822) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 9076897059339120836656) (lf 16577847527) (lf 16577847527))) (node (node (lf 79724190736521) (lf 139648916717694) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 7379562416274619760686) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1071953478740197424) (lf 14295916691) (lf 14295916691)) (lf 7583965233)) (node (node (lf 100615582834823) (lf 810742500590780460) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 9371954901322555981888) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509721) (lf 1130538762373087342) (lf 123709622509721) (lf 123709622509721)) (lf 2056435))) (node (node (node (lf 729663413244969092) (lf 3260711) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 12148056197) (lf 963864888458526764) (lf 12148056197) (lf 12148056197)) (node (lf 125358554317000) (lf 1130534357749841932) (lf 125358554317000) (lf 125358554317000)) (node (lf 123709823844560) (lf 1098979471933243424) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 11476770955) (lf 3162467) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 9371846795140289593372) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832771277) (lf 129752774836256) (lf 14832771277) (lf 14832771277)) (node (lf 15906726059) (lf 8707836094666878156880) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 94568939651116) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 7896107282434980642868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237781) (lf 936857584546742342) (lf 121510599237781) (lf 121510599237781)) (lf 139104664461493)) (node (node (lf 119307280507017) (lf 918833289694380084) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 963882477960216652) (lf 1564843) (lf 1564843)) (node (lf 1007699) (lf 7674674271766769500168) (lf 1007699) (lf 1007699)) (lf 1040509))) (node (node (node (lf 1220741) (lf 3424565) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 1144013271600185396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 972862741193359374) (lf 1646665) (lf 1646665)) (node (lf 1089999768121016482) (lf 7674593222366639472676) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 112710479093899) (lf 3375485) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049777679) (lf 9371846796239801221150) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 1071946881670430756) (lf 16040681671) (lf 16040681671)) (node (lf 1135037413930598604) (lf 9076861061328427384936) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190675) (lf 95667713343534) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 9371810780636921724982) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038389123694614) (lf 1044949473161969744) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140204310323383)) (node (node (lf 1286299) (lf 1008911879311720512) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 129752774959212) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 7305649320498383061004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 925793))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 15637717129) (lf 1144024266716463176) (lf 15637717129) (lf 15637717129)) (node (lf 119311039013063) (lf 1130512368053829652) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876133) (lf 9076861023945032040484) (lf 1876133) (lf 1876133))) (node (node (lf 1171471) (lf 10939924592) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271053890756680) (lf 1130534359494672422) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 62129856946281)) (node (node (lf 7822230220957885309060) (lf 900805697045331996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 900825486107148352) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1130533264412213352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986815033)) (node (node (lf 1302559) (lf 116557897138260) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 891797947497889800) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 8707908115977032499214) (lf 16980353229) (lf 16980353229)) (lf 3293449)))) (node (node (node (node (lf 155659) (lf 3359007) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 85772108431388) (lf 1351843) (lf 1351843)) (node (lf 869299194305118384) (lf 792718755963994124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510288977) (lf 792723697592205344) (lf 6510288977) (lf 6510288977))) (node (node (lf 13490004103) (lf 3539285) (lf 13490004103) (lf 13490004103)) (node (lf 26941055082509) (lf 7527046286976412385308) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 1130534358420930582) (lf 1663115) (lf 1663115)) (node (lf 16577781927) (lf 9076770962947600744504) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 89620667564060) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282405043) (lf 1008901981559586862) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1107982275759226928) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 118208171532435) (lf 918828891647868972) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 918844282663174216) (lf 12416639129) (lf 12416639129)) (node (lf 119311307448473) (lf 8707529810309797806088) (lf 119311307448473) (lf 119311307448473)) (lf 114852565098911132447113276))) (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1144008873553674284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125358554316932) (lf 698139315632504846) (lf 125358554316932) (lf 125358554316932)) (node (lf 843843) (lf 1107994367903711264) (lf 843843) (lf 843843))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 1144000075715706908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906611405) (lf 135248185573408) (lf 15906611405) (lf 15906611405)) (node (lf 1941613) (lf 9076843033735778336848) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 918829986596020270) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 9298077846437966217268) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482325) (lf 1044943975603830854) (lf 16443482325) (lf 16443482325)) (lf 1135041812513849524)) (node (node (lf 119309428007061) (lf 1135006071808557108) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466523) (lf 8265105231896812109908) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 8560226073697495678984) (lf 1810635) (lf 1810635)) (lf 1040497))) (node (node (node (lf 1543577607) (lf 3408183) (lf 1543577607) (lf 1543577607)) (node (lf 15637733541) (lf 1008906382290452534) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 1071941932995690510) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 7674674287159932289060) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524510351) (lf 1134993975838375966) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966907023) (lf 1130500274633703462) (lf 14966907023) (lf 14966907023)) (lf 9298226494919463764140)) (node (node (lf 99516339658901) (lf 109961364504648) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 9298059833138968330294) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 1130534362313244752) (lf 122610110881991) (lf 122610110881991)) (lf 1144050111280234678)) (node (node (lf 1286173) (lf 918844284810657864) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 698139315229851656) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 7969786150348663422988) (lf 8389369941) (lf 8389369941)) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 15637880969) (lf 1144026465739718732) (lf 15637880969) (lf 15637880969)) (node (lf 119310502125705) (lf 1071941933398343700) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 8707836071577133973542) (lf 7047274567) (lf 7047274567))) (node (node (lf 1215997189164187654) (lf 89620802109470) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1369129474381430828) (lf 7822320301741961707564) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14027432081) (lf 1130538757541249062) (lf 14027432081) (lf 14027432081)) (lf 62129856913457)) (node (node (lf 47832446984211) (lf 1134992877669023772) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 918839884616663104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1108013062084804712) (lf 1777753) (lf 1777753)) (lf 958521)) (node (node (lf 86441664369572614550798350) (lf 1135024763506229334) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575583) (lf 1044920334828765192) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 7674584206371291693076) (lf 6510338135) (lf 6510338135)) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 864778000074801182) (lf 1351717) (lf 1351717)) (node (lf 106115490054320) (lf 936833944040112140) (lf 106115490054320) (lf 106115490054320)) (node (lf 106389051217826615441096736) (lf 1107975676205760544) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 110511187370117) (lf 3473751) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403915789) (lf 819740901605031964) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124497688531386380) (lf 91269867290656) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7047274569) (lf 8560226107782356140102) (lf 7047274569) (lf 7047274569))) (node (node (lf 114910844559501) (lf 1008895937332641822) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308953267) (lf 819754095744565300) (lf 16308953267) (lf 16308953267)) (node (lf 12544308436063486623764) (lf 1130522266074546232) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2007157)) (node (node (lf 7896026205551489900690) (lf 1135001673762045996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526425) (lf 9298122893429356281928) (lf 12953526425) (lf 12953526425)) (node (lf 1008925627905638552) (lf 1098953083653980168) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 1139548160517701820))) (node (node (node (lf 9463472261) (lf 3359023) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109418018) (lf 1008901984243941422) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736542807803314182) (lf 738675560569667598) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990885) (lf 1108004263508508704) (lf 1990885) (lf 1990885))) (node (node (lf 9887652997285959254020) (lf 3162479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 7379562407478526738462) (lf 1433647) (lf 1433647)) (node (lf 14027415751) (lf 828752501791981604) (lf 14027415751) (lf 14027415751)) (node (lf 68726792233005) (lf 9003056061838852423768) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 1135012670153392192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1008905280094470196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1071965573368102982) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 972878684850667668) (lf 1008906381753581622) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056347) (lf 1135024762163953750) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 9003056017858387312648) (lf 1827019) (lf 1827019)) (lf 8523751489))) (node (node (node (lf 2617368583) (lf 3277113) (lf 2617368583) (lf 2617368583)) (node (lf 12416508041) (lf 954868684320047168) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852041) (lf 1107970730014720014) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580645) (lf 8560226089090658467876) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 10939990160) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971431) (lf 7527082324569524437036) (lf 131403384971431) (lf 131403384971431)) (node (lf 999913480043151502) (lf 936839992360697894) (lf 999913480043151502) (lf 999913480043151502)) (lf 69826438291503)) (node (node (lf 117110136316053) (lf 123155504037984) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 9371909859828724056118) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1130531064315183192) (lf 119311441649815) (lf 119311441649815)) (lf 974965)) (node (node (lf 85837127663781805736280076) (lf 109960827371592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 85221278220296) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 8707836057283482812428) (lf 8389369885) (lf 8389369885)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 1044936279761125512) (lf 1144030863786229844) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027399305) (lf 747682760361295894) (lf 14027399305) (lf 14027399305)) (node (lf 7449927719) (lf 9076861025044543668262) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671497359) (lf 100066498117686) (lf 10671497359) (lf 10671497359)) (node (lf 1369155863667154988) (lf 1008900882047959084) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709085556937) (lf 1130512369932877872) (lf 123709085556937) (lf 123709085556937)) (lf 62129722695761)) (node (node (lf 10256777044238822162438) (lf 900806796556959774) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 954868681635692608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 1099008061853302892) (lf 6510288983) (lf 6510288983)) (lf 860249)) (node (node (lf 855771350710796430) (lf 1144037460319125600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325175) (lf 1071941932593037320) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 8707836061681529323540) (lf 8523603999) (lf 8523603999)) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 1134993977717522462) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758963845) (lf 1130531059214909452) (lf 13758963845) (lf 13758963845)) (node (lf 1013431976714764496) (lf 1098975073886666784) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7379382255801213173892) (lf 3440987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 9298023790048298139676) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432139) (lf 138001997414432) (lf 14027432139) (lf 14027432139)) (node (lf 128108541542600) (lf 9003056051943247773766) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7674638247921714299016) (lf 810742501865848876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339638464533) (lf 864790092018352180) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 1130533261190987832) (lf 119311307530389) (lf 119311307530389)) (lf 68727329169461)) (node (node (lf 84122774184073) (lf 1008901983707070510) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 9371954905720602493000) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 7305658325498614562824) (lf 761939) (lf 761939)) (lf 1148555360443678942))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 12282290311) (lf 819754098428919860) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 891797947900542990) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 1099008059235991584) (lf 1892515) (lf 1892515))) (node (node (lf 86321394720907) (lf 3252619) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 9371810767442782191646) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 1130517866685792292) (lf 16040730823) (lf 16040730823)) (node (lf 139104127639725) (lf 9076861052532334362712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 139648916504688) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 7379562420672666271798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1107994370387132486) (lf 65426915254295) (lf 65426915254295)) (lf 69826975031351)) (node (node (lf 1269787) (lf 900825488254632000) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 1144037459111051360) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 738667307118886924) (lf 2056403) (lf 2056403)) (lf 1024065))) (node (node (node (lf 4765048839) (lf 3440955) (lf 4765048839) (lf 4765048839)) (node (lf 11879620745) (lf 1144019868669952064) (lf 11879620745) (lf 11879620745)) (node (lf 14027399367) (lf 792718756500865044) (lf 14027399367) (lf 14027399367)) (node (lf 1941733) (lf 9076734923155465437220) (lf 1941733) (lf 1941733))) (node (node (lf 7527046280383705464964) (lf 105564056191040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 9371756731943835041836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 1044926383417786406) (lf 53331750395977) (lf 53331750395977)) (lf 17114718443)) (node (node (lf 7822122132367603810436) (lf 711654512695427100) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 7527172407557188288576) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1130534362850115672) (lf 122609976533143) (lf 122609976533143)) (lf 974953)) (node (node (lf 990878240020267148) (lf 112159850627148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 792718755695558664) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 9002677718788222386190) (lf 15101304989) (lf 15101304989)) (lf 3178761))) (node (node (node (lf 1188989884648439812) (lf 3490125) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11745468587) (lf 123155503775840) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 1130504671606538262) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 8707836077074692112432) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 117658684162134) (lf 10671480967) (lf 10671480967)) (node (lf 12953460911) (lf 7379517380278345973806) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 1130522265537675312) (lf 1728595) (lf 1728595)) (lf 62129722499121)) (node (node (lf 118207768879251) (lf 86871083188254) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543159) (lf 963875880890449984) (lf 4362543159) (lf 4362543159)) (node (lf 12691792317210438565960) (lf 1108015258960576620) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1024123)) (node (node (lf 35736342749213) (lf 711654513232298012) (lf 35736342749213) (lf 35736342749213)) (node (lf 9371810785588483047582) (lf 1107970729612066824) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321375) (lf 891795194289324054) (lf 15101321375) (lf 15101321375)) (lf 3162391))))))
set_option maxRecDepth 524288 in
private def p31269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106433c853b087140b61fe860b03f540ae00986630a5210b2814c7df00fd409e295815ea04b1dac72e4f719ee220aa811c013003a4086296833302c5407e3af8e5ea03b1d3c3a886870939406e4508828a03319043724553854e12cc06f454d8aa615342e340099ece22a2003c06f1c8e01c4728867d00d2378c0018001000e002415c8fff0472079c415886710ea10e429b853b032e0d7c72f5017857608e280ac6f105e93dc643388751d2915ae2328f708ad315a42da856aa027160c2818566a0231c2c3318646a01f198c2948f72800b013c0bb800500fd40361a98ff2a01700bc0158dc8a01319e42a08438a00f22843f343758d1a019c222437386e60e941ba5005806e041c7da500380aa07a40ba4f5184163d427f9c20d1fe540060cc8197002e03dc04f4fff841a0ae411c80eb1ffb20947fdc8bf0fe93fe62ab84448327005c00981929fef083411c8ff59f1e01fa7f9c67100b608ea7f8c20d02520d2411d8fef82ee209c7f6c8bb10010d0627a8f54867b0d041ce833c9fd7180421e85629fd317647f3c5f90c3d3f960a885e50a693f8e2fd86229e1f0fec7874fe188ea066e32c869e832f066c00e81969fbf122426b4fdd825a057239ac5d90b16187a397c7350c6e1cba368c021018e3b82366c6d10c6a1b327edc8cd106722f44194fd98e361c745bc4fd784fa0b327eac667045d3f4e1b5835f04e53f4629185c69f9f029406d4fcd8e161cb27e5c0fb004d3f2636984d49f8f199c117814b02b6009c063842e9f8b0fcc1b64fc38c8a009a7e0c12d03293efe31986350dc922c643388b09f7b0fbc2084fbb8fa222a210ec20b00660a5c10e4fb9814a04127dbc6010b8d3ed605280de8ea71c2c398474f8e9e18f43a94fb387de104a776c1c91dda171a7d8c2111f5f1a3c1234fad8b5616bc26a46278606104a312c6270b56189246ac8d510cb0e64436886490a32304428410387f2040a0f1c1c703c53eae0e681c701b93ea628287149f4f132c2e3428184260a040134fa580a63e027d1ced5072e05727d0c34b04753e7e029802f1f013e763ef87d18fa221bc74a4f9b8cfa3a5620c84369d1f3a543b987711d1d3a5674a877d1d813e662dd84d69f2f106402f84389f2b0e841d982aa9f27084434586469f2308ec7c7c8a70fbd3e3609a854d0a193e2e23e869e93533e2c4d7871913513e2e38d871d13d13e2603e8819903223143f04841917e21027c3c69b0472229c4544885914222127c2c8c310793e0e7b388809f03106421b8f7f80fa3df643788c30fbd3dee3ac8d109ef31d646a94f7784fe0b727bac8cb111723044454f7388f63dc601e842c9edf27244b681ff12fd3db632387870e22171a7b5c4790d3d3da640b8f67918621ba7b2c00b01753d8e105821c9ec3018c04f4f5f928607fc4a64f5d80d63d627adc67f0d3d3d6603984d69ea71e1c7a94f578fde206a7aac5fb0c3d3d4e38685c69ea30c7c3278035043d215641088c310a93d3e39487949e9b04b40af40e58c160ff43d140e181c20054072418387ea060a7a5c7850c061d243d04f498e4a1c8432341fb839207ea3cbc78507e217f43d0868707a617743cb85a18d46059a24ec5fd1e8d125e24b85a109393d1e3c283f10f453d162a18f438fb220427a0ca7f0f762a0279fcf3f170e2e0c3d48b849e7f3cfc5df87ad17793cfe3db87c317813cf62f38796882f12343c486070dbe1e8c1d386ac82cf1e0c3ca87970e161974323416182c2005c0b34415882e0e6c20a4f3b808e10a279cc7e10fab00443ea87d2894302a425080de9df30bec77c4f3787f61e9279ac659084d3cce327821c9e6315542224f2f8a4214bc2e34f2d862e0ee2735c683088939a673487651cd539c63be87671ce13cae187836e9e53011c0b14f2785120c2a3d2c7850f49215e45d88569e4b129c2e34f23841e01240134f218a06171a78fc5e10b8d3c7646287fa916f230c45b4c5198a2313c2e34f1b8cce01242154f19918a206278bc70b0ea13c562ab8467088902be0e680ae913b22ec44e42238446009a789c211048d3c460968192901713dc30f41fd8bbe202a0aac3db03c105260a48155004d07862f281e0820718240e4810303f93c260e38f089e1f1e1430386e30f453c361088691048d1fbe45f87ee9e170f4c2094f07838e3c1a3fec8bb0ff922d645f88b490971c2c39547dd8fba212a44cc7830f2d22464698890905f23244174895914a22623ecc7d911293c0e0e38f029e1317a4783c3d103c503662f480d89e0b211c46088069e0717ac1ef81e29e031a8c3644eff85fe3bda719c6810d3d3896319874c9c4738943b887731c45389671287751c653bf67138e350efa38ea77dc6870e993be61e7840c9def0e5c2064ef5875a0b8a779c0d703c53bc6109821507713bbe435880591922012776c13503f5238647080269dd715cc28085149dd314042a14ee78382175c0ea44ff89fe171a772c50d0b8d3b8e1eb814f1da53b860f181df07ae058a76fc30d06ad060e0e4818303f53b76331842c9db7205c453c8c3104118c63e888a70c6120e645e8838906f234c41b4ed9825a009a76bc1c903f9203e469880e9027229440948d191a6234276ac391079a103206cc1c701b2202e1ed81e28fb71f6c40541e1838e05440f04ed3838e0782768c09d03793b3e35683b30b8d) (ReplayFast.packedGroup 6 0x403c7b9809f1cba0cf429281070646077c7088dc903a2281244dce570cb21544723805f1c9e380c81a882b10ce21d433e8419113628d672f85410875226e00384471c66395a37ec07704e1154637e85511ca91bf60038e5708a21bf2437c52b2085216e469885b07311bf612d8d9a8c27200445d87e48aa3395c34281758cb23daa003ce5720a6001a093c6570df9001e0938e5702ea09bc003420787e2104a003ce57024e05d46cd85511c8e394433e82070c2641040348de3009619e441088c30fbe01f482280071ca919e6106903e8c2715447018e511c8e19f46cd804b0c26395429e841920ca10e2309cd9b208a012c03f87e910ce21d40258e510aa2412a103ce510aa2391c33e8d9b02ea106402582070352061c0d08e551bde00b403d87e910ce21d421c9085209d081e72885511c8e19f46cd81750832012c70182071caa14f421c886f1186226c70881b51cb23954309857f0eda143c72e865706661d4a2a8c25902eb05d47278679011601940308063090a391c7278e030692378c525826d1c960ae48478a34880f14f479841759ca2366c2a8905d009605d40378e47040f411481b4175a08a393c0258e031ffe391c7278e03208a012c009801d00d6378c70881e900f61f8c0ba88bf102a14ac0af81cf080e081a3e9c655010505d620c804b0fc21fa43ef88c510ce230c3e988750ffe402472f847902e923e63f4886710ea10d620c843482eb37bc094806b1bc61a1402588f914820044385823f047a1d4451a853701d205d22a8ce51009615440378e472072366a798c4191e61154672885511c06366c20c804b01021fa4433887508f240c472a45518aa239427ffc07f1f1e40d22a8c55103753cc633e8fff206915460258e4f1c06366c822807f0fce228441490351c8e01ac6f1825508321fa443388752012397c65e8e111e62048c2a881e903f225da81ac34920993cc67088e03197a01ac12a823f1bc6048c3a781e912ee182c0fc4039835a00e404f424780be40d48264127848e366c72b8f31024d41ae7fe80ee9e633cc41378e4e9e631a0c23884451e62158472f846d210d3cc61378e4f0cf241ac2388f311c06393c72f834d04b60dcc525506b9c9e380c238825b1c8e0d2404c89b520d60dca83ec05f20f940d681a882aa1130f3c1554a419bde393c72e833d06462902093c2471b36395c1378126a10b14dc29d8e5f20d31a0478b4fffa03610e27eed04d1f420d0c8348e5e9f8303bc7fd8870824f39448459089024e380a0f9c5e503bd049e727825b04da391c8428e4b1b92393c65e8127129e067c6f78e1103a2100c4b389bf07a20772093ce4b1c9e024c04c81271bc638442018a531f820e941cd81f307d6292c788837d066e29027e0ce4f1c9638442018a53081a3b541e88a091fba07446f741278cfa017c10684190572028c11c8fff104620ac0f388c510ce1f4c43a84390a6e3f040ca8def024e00c4008508f9f8a0fcc1d682dca113394402e81691c9e106412d826d1c8e392c106867d069208ec415886710ea10e429e8e55090a423c4da8e112112100c4df508f9c96393c04c8a4b1c2242242018a52a117096c845508d84720bd47c2cf851041422e727908504da392c7278e110806422c04c8415137d422e7278e4b1c22100c723894f14a6041c6f182b9146a0fb4206839f05b942261f5836d073a1032843c7691ca942162428678a107230c3ff5081869208ea836c04320d941fe2ac835f032d41f6817901b1f4140de81b807ea0f7122426c4fa1841a3e8283cc713077141de29b874ea0eb04a40bb446d8d0611b47fc50738c7e009a838c41906a64024826901ba03621ca837c6550086118c836c4b3085541ae7988678a0d315640cc4f318d0211b479842cf8cea3a5214ec2cf053a02ac14350678bba0d02832cf7d0101418e0298e94a0c3014c81743698e1e0ee21b1c36306d20ee282fc6291f4916de2db8622a0bb19e472750558a660ccc39842479cae091c82e90549f4319ec7d040838d461b2a040c0810002020a82ec68320b71954231869ea0b3195434f50559cae091c728865520aa393c12c8e4720ae00a4016900b208a37bc72a84b3085e14cc82750578cfa3e9282ac0530ef63954822807d0fd2219c43a904b0ef6395432a86851ed5091e72b824720a7118c828c6830335413e3b68e5ca08309ac7254e598ec2397a42cc0f90245076e0ed81648cf31dec72a42479cb2395c728841900a64104822807d0fd21f9c43388a110ea20a41238343209a391c33c8e4f06ba0d6c72f90091c0519e672b8053208a01f43f388a11052091c1a1904d1c8e21643f4886710ea106433c8e032012397c12a904f1c95410e0239042a09f1dbc2028e5d0706195c385831b209314a4398467980a6411403e87e7114220a41238343209a391c42190491cbe19e47d2504d841a19f411d424780a6411403e87e71142210c3f4886710ea091c825cf9b1c8d1bf63b78e5c848f1a14108824704aa096415b8e4b0dfa393a824c685042209641b58e4f048e095415b8e4b0dfb1bf4823c40505e94116014802d1bde14ac32c904388f210b27c8c20d06923e4404050419caa1dec727904104b2391a820d03d1ca140fe15c8238a07b014c81c503b90e6406c11c5039810240de3f4903590ce21d47cd5033883240c629e8434a05f)) (q (ReplayFast.packedGroup 6 0x7ca167c059059d3eee0d790229f5316047f44f9b80be41327c3c45120c13dc61078fd49e971e1c7d4421d8ca2087279ec05f1f353cde3c18f3c9df30fb477c4f1580e23c520fec1c703f904de0e581368e2b1e1c38a428784260a1a3cfc7850f3d1e863c287a08f471e143d141dd838e07720efc1c703bd07960e381e4845f083c11746ad8f121ab23cac7830f291e4e3c187928f231e0c3c84319842a0c620fcc1c903f107de0e481f68f331e0c3cc4f0d8c0e3cda51ac68d14690a76109829c9cbf0fdc7a540e58f0a039272ec0731e19396e255842a9caf0eb41d3836e9cab140c2b14e5182f6009a15ac48f0b8d0abe157839f0569393e2d784d89c9700f4331856b085614bc2908f6a836f04e40db4e47821a0412701c0a301dd0dd6237855506e937be35186c69bc716ac6cdc5af09ad32fe32f906c9057219c415423b814603b2003c0070eee08ea65ec489096908ee72a8007204a403c11d4b13841a0aec3778f8694671c0c34d48bb8cde3dc2400c66f1f751fee004869a8da318042b346978912135221bc5e90da108ee6cd80070fce111c229845b1ca2395411d804b00a2013c7238e030d223fe211dcd9b000e1f9c22d8e5508a639442238cbf197a393c11d81af0a56011c79d842d0c6e18cc3318e5d086e155480a4437a06a165211dce4f1b36001c3f3845b1caa114c7288447047606a42ab8071088a1a3472f8a331ffd08ee6cd8def005a393c00387e708b639542298e51086e392c7018129047614dc2aa8e5f0ff605dc40088bb104e3fcc832423b9b361f9c00384531ca2111c34b8e570d1a111403680731bc6391c410820d047608e41a182c71626396a727c7e7088e366c00384531ca2116c72a90411c9d22264648888a083001c3b987671cba397c81585550d1a1112777ceef08151f9e3f390411ca940e620c9038a09f1a3c1ae8f16a03f3d4c2e38135826a14327e8c5311fa11fee1a990648fcf001c3f3901f209d1f9e21b8e4b1b361fec3f3805120cb09447234a4b841a0b1c11c47e7a09e1f9c7018e570d1a118451a47e7a10a413c00387e7114220a48328e47041a19c480682391fe6397c1a1868d1626396c1638de300da292a832d0650ff5421e375869aa10b02046cd5081841a08ea83fc20d0ce2420214ec6a70539419621b82511c95413e8278e56a0bb0b4c7d7503b841a0b3c163903aa09f394482787fb1b36014c003807f005a37bc7ee90249627001c3438b12a0ab19bc7ce4faf80de08441b58fae8ff71fec727504f9b36014c3f4886710ea001c825c66f1d294116001807c886f410421b5043808e009a820c777000d184e027903f0c2641d281fc02d00fd03f607e8026a07314f421c5017841a405a81ac5db088a007424485fb1dc9407e2aa901ea06319c433c4437886e395280ac7591cbd3f76385866320a91fee3bc8006886f0b94003869504ea1fec701806f086e384634885571497118422244379b363944029800708a619bc20c8a4b086d1fee3fd84610ff6111c6cd804f05ca001c34a827b04ea394420c866f1496402421c8e5f0a6e1a3c1ae8b1291631fa4458869a8ff7366c17280070d2a09ec13a87fb068638447ee4fff8eb239727f8c8b10fd13cde3718f369c23013c00384190cde114c52590090872397c29b868f16273c5c8124a4b800e114c83247ff8df21a6a3fdc04f1fe237bc01681290ff639440398691088a14dc0bb880111761f9403c47fb9fe237bc094802d009e001c20c866f08a6292c03f8395072e0e3c3f087e90fbe384459f8b13118a219c46187fb10ea1ffc804843902e6397c29b81ff0d1e3c5c0a0871d1cb93fc60d78a4b1fbb39440398691088a155472bce5f0ebe001a525c04f000e10642298a4b06ba397c8329008800f395c32c800688db01c4236451f8a3e171a798c4cf0b8d28d6038856108891fd602d8ff0824f011c216842b0a623daa003c1271cae1a0c3fa8006907b195c34f41279cae20f46cd826f024d15460f480f0824f39442a8883d1b360194723867d00c6380c02584191cae393c81a882b10ce21d409386811469049e7278e57024e001c223869f1cad20f62a8804b1ca2001c2238e5708a23954822902b1cba20f433486850cfe1a047238e5b1cbe08343ae8e4f1fba3cc472548b3918a22ca7b5c4890b8d154672880071cae15447b58e5508a209bc6cd4f6b9cae09ac7b54fef81de1fce46187f29fbb09ac72b48b9917e22e27b5ce5704de392c72b8d9b00a6411441e86690d0a19fc7238e5b041a3cc615d8821047128160298129140939667c282f29b9306a483f4a0586a615047f7904c8aa3154482e46fd841a42322a8ce511cae1bf42a8826d1b35154672885511c8e017c7278007088e395c8228659140a1a7a519c5290b3121be32c886e940b1a0472f8fa110432084461889b8fbe01e241ece57000e19643fac4470d3d1bf672b86590aa21bf46cd889b034e391c7278e4b0cfa017c1068419000e111c72b883d1bc60ae411c882b104a219c45f88750fea1a7c340843b01e214dc0f38197032a04cc1b78e1107d60fcc2018a32907b154437e8d9b1136069c7238e4f1c96001c2238e57140a04b470884031b922084461883d0d3e19fc72d82bb2029372602f8fdc940b154437e8d9b1136069c0038447140929062fe8622940b37bc7278cbd007a) (ReplayFast.packedGroup 6 0x96c3418e6b04ce39dc2ad855f1cce015c15c831f006a05e433c86290cee087c76588171036131c3f988410b8e03bc52680a31bb92936177828901de028485785e901b505e64118f19043e192434f4141a1de3a147058a4d1bd201547a78ea500ce0504763847104b639ac73b853704de0ae47498349046a209c7f690f102f1050675f81410ce206ae8688e7682833d3c7528e0b149a37a402a8141035643dc73b41ab8a6e019c6f48ebf21de3a1415c8465047240d44128ecb11721bbc36c862b0af223120a0cf4f1d4a019c7058a4d1bd201540a08ddd006e43bc74290f71cee0ae411c88271fda119404f900303563b7474750f7a1a23afa856c4ab1d653d3e7058a4d1bd205046ee8ebf215a439429e8055006e43bc74282b90cfa43dc7638f4f21f5400e72090031bf943ee4aa90f99d66196472d50f78cfa113c7998438a15b382c29e8de900aa43bc7428447215a3b1c337843910ea20ac87b86791ced43de8568ec721a3095c86750ad9c1637a42418eb3215a3902526ce0b1d7e434452690e59cee095c12d90e4949b02742238a4d08ca3a92526c05b0462207473390ef1d0a19f452690a104de22a4763864f118a1a6c765870121eb131475950d19d7e382c40e8e6721de3a143bd8e9304ae09bc73b8ec700b6193c8688ea50ad2113c879c53d13a5434687988c521a143ce22a84c11d65255629e84490871252e15d90d11d4906de12d8e768283382c75f81b71bd2252c0a0881d84c6099c872414180c202c48778e851cce0abc019828f131a00f404f89551d2609bc0d58ec71c8237f443f81d10afa04a440e87fd0281255601e89551dba1dd4766495586f2399c6fe8129063e261c10c833d103a198c3fe842d0a1e050a4a5c09d088e382c8778e8512aa39dc4a58e9304c609bc7338ec700660a3c327867110fe205c78c90a111563a9434d846b0e0a3aca4a5c37906920dcc4a54955816243bc742824d21e506de0db809d036e382c75f84651d4a15a485c41b7a1de3a140588ebf036e25542b48067013e00ec879ce67055e0a3c4a24955929e15e44aa41b7a1de3a140738e0b1d7e06dc6fe81ab1c823a4c20181e921e610544ba50f383ee07e483283ef0c0a26fc4e38575138906de8778e850146382c02a80b1025200c40db8e4103a2098c73382af04160a3c46d80b700231fbc00850f183d23902877c2691d2609b4876c7791d8d43ae25f8ecaa1d33c641be821ea1cf09547634a4d8ade05a421885690a7a39dc749837306922932872d0cf1d8d42b630884dd03d205a42b784312159438e30481faa1c31fd470550df8ffa207286ec77d1d8d436e0d290cea1b314b40b150d78ef23a4a86ac14f07ae17a476950d389823a92868c4d11d95433e3be8e92a19b1dc476650cb888e11647358ec6a1931f843ef8f19114e087c7b1823921020f0418e827d07ca1f5c863c84f06ad4316028903ea18719f402f82bb2041430616d868b1e25149e013818d0209147e293851e82e704a40b9503980ba40e285fc3b9217b0a8435380a6a17712443634fc180b20b3c15e8fc0a17314f44aa50b7861e0cda85ac3171e9542ce2dd85c509ad1b6615e86d8a16314cc21750af85de03bc14480a101bd029e05382868aa301542a850038252400a856d0411b3625f230ac61509cd42ae258842ea15317743c8435986b2066283fc05b20fd05b60b687d4a14f3a5437687faa14b0d3429f8a4ca14722a4850cf671e79427e35190109ce32314412862b1ce14276295842ca137410450c5099807a425e32c842aa12b0ae47ea509387a23b4a848c3ef03ed423e4da817113a542361888136a11726e40b889eca10b084401350718fe603b2836c1e90c222b02832c5ff03f1418632f8cbc9dbb14cc76e504d80ce39aa245c48b015d32ee65c8cbb0b8d410630481f8a063015c818503b8ce208e281ac68908893e0e33787051d2a3e0c27340f180ae0ae411c8ffd01e1409680d8f9aa04701647e350219e663cf280ac65f08553b3e0968ecea01316d42de84d6a00302fc0134fff8bfe3b5a7fcc5df03bd3fa605182c71fab03bc7fe82389f8f3cf433e8f4f85723cce43a882b04713bf62fd8fde9de718241fe8ed69dc3283c1028a5a9d9f06540cc83f50c123b5a738c8b90db139a6348844481d303a43ea4d9b9eaa17ec6cd4e4b88ca392a711c06920012c4e0288ff691a7083c7e348c9838e3b82462c67116251ffe32587fe918719d481d440780be101a460ce711cd122fe3c48ece917b388c77e48a5835e4082450c04d2061227e0288678911b017c83848838832402243fc20b1e6521f63c18f4e8f2f1e5c24e41d5838207520f5c1c303d507be0e181ee90db17a4779478f8efe1e3a10dc20b043508661058218843f082c10f41d78382075a0ecc1c103b107c60e181f083db070c0f64235841a08d221cc419087108e61068238846f083411b479d8f021e7221dc41908752036436880c825722940954879914a2232433c8a510fd1fa643387e890e7228443947f791421fda3f8c8a10fe121de45e887c90c722f443b48479182211a3ebc8c90fad21864648878909b234c426485f917e220a40ac8bf10291fb646287ec8f9f230c3e745a9913e16a21ccc8630731217642f83988ff321841cc47d790ba0e62095c7f9025500463eb80108f9f1f3c00841f3838e))) (q (q (ReplayFast.packedGroup 6 0x118c21541418cea03c6029802b1f0100e60068dbd088e113487c400d801a03c40a08ea500ce00dc01c8e93036211bc04f826f1d8e43bc74282571cee19c436881071bd240c48078ecd104a3fec4118f1900ae0ae41318e671c8242542a880031c16087c2ab83251d9e37f20a0c0391d2612043378140890300e4749814101e200dc00680391d2643bc74286d1090a006c03280611cee37a48188823114e3c6445483831d66120408a82631cce12ac21480df0a560a246fe803510fd21564548a32890b03c401b800d00723a4c0d890ef1d0a121404f8257022a041c73b8eb31bd2112c811448588f60032078c0391d26095c73b90ef1d0a03c4705805b04de3b1c33882631cce3774019828f10fe205c45386791bd208e415d8ecb1e3222ac36884d11d4a43d41c1c70508961a6a078cddd00723a4c8778e8504c609bc12b8e671d8e39dc327828f0ce2400c40b881b1e32229c42088ab206237a40788eb30e0a1a6c179844b129503c60068481021e28548694039801a43b424280f10072382c01e81b6807305a48778e850072377407890ed06f2099c12d8e67055e39dc1b9828f0692262201cc0f100720034876848506f200dc12d8e7704ce06dc70583730692403c32c886f1ee63b346fe833d0b1a0c8c51f41b7834e3d82078d0ed21de3a14133825b0132399c73b80f11bd2041c6ee82af051e43b4006865910de41b47b940f190ae3acc0db90ef1d0a015c15c8e4108063edc37e4039801a43b424281b721de3a1401c8de90706096c04c8e770b36015c33c80f10a6e20a4439843b1d4a390423681e91c150e0e876800d090a00e46f490ef1d0a06dc12d8e7700ae0ae433c9095104a20a40518ffb10e6377484d80370b36027c29b806708763a9201cc00d21da12140db90ef1d0a01848578037020e096c04f80391c82099c73b81a71bfa100c7338e0b063e0d244408855070542be030800d21da12141bc90ef1d0a377485780391bfa099c73382af051e0c7c4c3900f067942be6ee800d21da12148778e8504ce026473382af0b3a0a3c437906d9c8237746fe81f320cb07445004857a1de3a148368e77036e215c03180611c1637a444082b9104a3fec8324857801a43b4242885709da426242bd0ef1d0a41b473b800d21da12140db8d811afa215c6f48057057219e441288291ff621cc84d859b0b3a14dc300843b1d4a11b425b8e0b0a3e1fd46fe509b801a069c72085511c15215e8778e8520da39dc00690ed090a06dc08784c1098a00e47528ecb1bfa017c15d8239104e20a442b8873087614dc2cd81a71c82382c201834907060c7c1338e66a0db096c87647fb8ff63a520dbd0ed001a43bc74281b704b639dc33e86771d4a3b2c23684d11c1637a402d8349057208d20dbc8251ff606dc00690ef1d0a19f433b8ea51d9611b42688e0b1bd20ae4832c5511c81400e019828f1ec53ede87787071d093e0e18f821e942b017c031800d034e43bc742809f005200ec01b8e671bba0a3c7b18817114e3d9c7cd83431c46221629b843a9103016c1a490808da30034326900f1d9916a628a888b0b5106ae2d5856682f305fc09b400d801a05e47334055a19a3afa006c00d1d7e43bc742821700aa043c0838eb31bba0abc019828f03563a9422486d108fa3b1c327870510fe19bc3f5cf1911561a6a368cebf001a0154087810721de085c1578e851bba0a3c04c8a14835700f4877846509a206ac32c9099110a10b20d5ce851d663b2c3798ec708aa2bc202ac00d21de3a146f480551d6604546ee8e4100660a3c0d58ea50da23b1c526887f102e206c453884120620bdc73b84031f6d1b4623b84ef213106ae6f4800d00aa3acc08a8ddd014643bc742828f0066085c15784771d7e01640d58ec72132124405d87eb0fe2229c40f8f630c5219e40db41ab889e0264511405580aa382c6f48ebf0356184472041ab9d7e06ac02b90e483573e0c03181ab0da23b1a0d5cebf21de3a1422a870509ce2204453903103553ede12b8e928da300f475f90ef1d0a36046be8659213210b42f084890aea39ac7528449204606da2bac5031f6d01566f4803d001a3afc0b480550aea3acc72086111f06400c7638659213210b42f0906508923a9482685030da141960b49041068241b2801c00d1bd201542ba8eb31d7e39043088f8303d205a422a809921353e0e8778e85088e119423e8ea51f063b1a50aceb3144611542248ec71d4a196484c856b110b178465e457582d237a410b800d1d7e43bc742811508ee37741578e41051e07a404c8a15144607e48328605145215d4513414184de3b1a006c03d1d7e05040068ea502f222147639003034a1dec749500380c611f404f4f4fa142205a442ce67007a433c0d2864f089e19bc03190ef1d0a027c12b8e7708ee3acc40ec70521461a6a0bcc81d1d7d003601e81411d7e05e46f484651e9e39dc03190ef1d0a027c0cf81a51bfa3a4c720840320063b1c13384c11cce3acc268831f006a184476582bb0cee1bcc17a86fd107e210c0068f1d110a050c2be84e6a007018c86d809e9e9f43bc7428f4f0982096c7598ec70e0a11544eb4f4f84ae3a4c23890dc82f3050475f846500c6027c0d28e9302f24372747c057057219c437e4a4d8e0a1bbc8758eb282f343bc7428063013e06947498e410806067c6fe8d811afa) (ReplayFast.packedGroup 6 0x35f43338f1b0092127c253842d0a3a12f42e346d98002377401c8ec7001a36f422c8eb308a63a9422d8ebf1d963c5434884c11cee37a402882c7014641ac264454f800237740068dbd0056013c03c800d1b7a00e4763845b1d7e114c75284591d66111c0008ddd005636046be87e10fbe3c64453821f0a9e1b643fe88b7896e133a3fec4a70a4a109c79d86631bfa0c94766454f80723b1c765807300da153a36cc00d1b7a00e476384531d4a116475984471d9639a4260854f9cee13246f444cf8a9e15242e3400180723b1c0068dbd0002111c22c845308b63acc7528ebf008612ac51f8f1b0852192431986631cce143c2958f151d9a00bc6fe8e0b064a04a402ac7fd043d000676580391d8e19ac0068dbd099e399c327800100a239dc02a82511d0a1bbc315c69b0c2b22bc293d007010101560068039099e09ec0068dbd000201346f480a500a239dc108804f1c16012c02a8ea502120b4472e80430a4d000601c8ec7099e399c32780011d9619ac0068dbd00fe401c4579086899f00040068dbd0c2a37a4026807d0c2a37a476580391d8e19ac3ef9007099e22dc4578e850dde1a6c31586d88c2b185402a8ea51d9600e476384c11d661bb40068dbd13ae10f44f68f2708c23afa793c6ed01021f8c42f857709cd18560858eb31d9600e476386ed001a36f472080810fc6217c30a4ecf84963a4a267c00d1b7a013401c8ec71d961f7c45382491cee1326163903a8003015475280391d8e3b2c0068dbd1b0235f40008029000600bc0168e671bfa13246f484cf049239dc16380ef1ffa40ea267cecb001a36f474282bd01de3fec3f180808993199c052806d1e4604c426484cf0abe3f448554a3f88be14ba02ac0431d9600346de805300723b1c33580551d2928ce2958f3a80ab28cc759800d1b7a014c43a87e900fe00e4763800d1b7a00bc0168e671bfa199c255852f085e11cc2998054946700346de80531d9600e4763866b0dda0b145198e950c92193401688711d9a37f442f853309ca12442174a33801a36f476580391d8e28563358fa49297149428e84bb0986171a162c66b214d049e32c84750a5d00e60938e851d9600346de82c51d4a014c4a5803908a2377475f802b10de37f450a87e10fbe3c6445385511cee093c733828f04320c7c40a4a15801a36f46ee8989805601e24a5cecb058a3a940938e851296430c73b494b9d960b147528675001a36f41278f9f1ccd18b60238edc8a5f010c72d42c5858a049c7428ecb001a36f42608eb30de618b40278e0b08da3afc22b852f010118b60938e851d960b142608eb30de601b4341800d1b7a36046be862d1bfa00b403c87df0fc6229c84188410aa239dc4a584472196115c29b8ebf08da152432c8e0b0abe04a40bb8525068610b4789804300920adc6ee8e67051e0bca4a5cecb024e3a140068dbd0c5a37f40168079058a130475986f30a5d226e1278e66902b0964749452f8fc6217c3f08f1909823acc0368d811afa19642318e6b099213942488f351e3612042ba8e67008614bc6ee8ecd0dbb194c801462d858a1304759806d001a36f46c08d7d0db618b4014802f0056399c6ee865b08c610b478d8e6b0a6212942ba46db801a36f422b886f1d7d18b60938e851d960b142608eb30de600346de807d0fc6217c02384e50922172632c84808abf132479845518cee405a162c1271d0a3b2c0068dbd1bd20b147498551114e157c12c8e768aa30b147498551001a36f4026889a8b270a3c05d4551801a36f401782651ccd0b160068dbd024e3a1476582c51bba15440148003005e00b47338dfd0cb621bc75f85930fbe020422384571cb63aca2c9c00d1b7a0af40268fee8abf19dc44f455b864226222a8c1271d0a3b2c15e800d1b7a013410487e310821bc482344858db618b436e42c5801a36f40938e851d960af4026802b01461214104c00d00f236f2093cecb102a08246ee826104d609547338e931cee19dc09382c51fd237a2162c447001a36f41628ea500da39ac26085371d66115c75f886f08da43846fe42c5888e00346de802b102a36046be844d08a23acc75f886f1bfa0c7c03c87e10fbe3c64453821f1102194c7058ecd0a523cd4253849f0a9a164c2fd901e858319dc0158550824f3b2c12a8e770cee09ac74982611cce00346de82091bba00ac40a8d7b1b0235f46bf894b0da203c403e8f911bd23a943f087df1c1601b478c88a708da39ac11c90810abe156c26482c1058a0d142e386590b92049c6fe831f0432087c14a865310ca3b34467852f0f1e3cd42f381bd14c92626329821e9297111c0068dbd04123774765846302823a9240ac00d1b7a014412a8e768ffb437c0a142099d96095473b8677001a36f402882611cce00bc10487fd04720b1c6f484c11d4a00e481b47fd801a36f401788208073010c01c42099d9600346de8eb304c209ac12a8e671d2639dc01786770412111c22684571d4a3afc021865910de10b42368dfd0a1e382c094831f1102050c3fe882684133b2c12a8e770cee00346de805104c2399c017826b1d263acc3688de9021202944a5807f0fc21f7c3f18f19114e205484088811c1601a485081051d4a079c2368e411d7e1844104840106f63c9c10c494b801a36f415b8b1290af177444c46d18cee01442a8c2c71fed12167f787de8903)) (q (ReplayFast.packedGroup 6 0xbc0168e671bfa196c7e8842c86c33774000817309a23a940068dbd098a3acc226836100f9377600081731c161344752800d1b7a1314759844d06c23b1c3f087df1e323d9c79e8e951cee18a412a824f04b23a147338e93200600bc2ad821f1bba3b3418f8dfd007e3b72705c3611d8e05cc0068dbd088e118c23c8ea51d7e3e043f087df1e323d9c79e8e95086a39dc314853d042201ac12a824f04b2382c7428e671d26400c017821f1bba0c7c05280431db237f27c0c4471f013fbe034812d1e453fa633e82389f6f3e248014361800205cc00683611b793b1e0b98001001a36f4763836180a60d82763c17300020d84763866f001a36f42298e95001a36f4763845310ea1fa47c04f9f850e0ee2798c06b218137a6327802f0fc21f7c78c88a710fe087c81d83c104fa20e26bfc66f1f3d35ee0178f89206d20e633880512076420418683e50ff30b3441c87f88db719c432787050d3512c633e8f9e894b17f43d0436189a23a92161c66708e614ba0edc6410e6105ce0b981db1cee00346de8de9009a35ec6bf83611bba129475f886f0a563b1c2588e67005e0afc03e844708b242b479d42bf8c9e00bc338804d0fc21f7c78c88a710fe087c450903b21020c341e082bf0586133642d882d053512c60ed8e7702e6011c2528ebf0a5600346de866720da10b47528447207912961b08ddd02e612c476381271d661b6c25244b1801a36f422d84a59f023cc43ef8f6706c237740b9804703b639dc0008d811afa19640938eb30db63cf47528463090210b425284cd1fa10d860b9804709623b1c1b08edd1d9a3edc3b88ebe9f6f12c47638173008e0d8476e8ecd0c9a00346de8de9014600ac02680010a5610b421486670922399c7db87e11fde01f27dbc00d1b7a00ac3f68f190172156c10f81cf1d260c6c0d7816086c3076c73b800d1b7a37a42238f610fbe3d9c7db8ebf08c20d827dbc4b11e631ddc76344b1801a36f4015817303b639dc4378ebf09623a94526c67d113711447d244b18cb205cc0238481091205cc32c804708c610b42988481000202c416bc4bf096905ce0ed8e7702e619f43388ea520a63b1a0b9cdfd001a36f40168de9009a01e40b98ec70cb2000433f87df1ece0b5a0b9c4b121ad03a63ef9083114e1f841068881069204a4317823501d205ca40ac31f043112c66fe84b11d8e205474281db1cee19c40068dbd005a37a40268a4d00fa401c45790471d4a226c7598f270c9e09747334f278e021a6a720c6671e61226e25f8000902b076c73b800d1b7a00b46f486ab809a208481844e9a00e01e2258c00d1b7a00b46f4804d00f2076c73b800d1b7a37a402687df114e09ac74286790cfa414c75243678c1e13a21b0cf3d1d49076e2588ec703b62052177c653064a01e4104c819043d076e2588ec71bd2000434586ab1cce076c1778e0a83b701bc2588ec7001a36f47db8e850d56399c0178de9009a08243f08f190ab63b3432b81db00021a2c108836106360c7c6fe812d0d3e0d9c6ee82af051e251423a811e8e1f181476b46ab8962093c76341db89623b1c6f480010d16076c70582591d26226c177c00d1b7a1964026802f06c20c7c10483211bfa1f7c766886f0a66011c7b38ebf085a111c23190331d49076e2588ec7001a36f46f48fb71d0a00043458211009a01bc12c8e9303b63c4c12782b71cce00bc03c87e10fc63c64420855b1d9a195c1b0831b063e37f40968e4108060bbc14783671bb9122e387831886cf00fc2998027085e031c0b24361801a36f4017804d00f21f8478c855b1d9a195c3ef8f67043e18a416bc69f001a36f402682d683b712c47638de900021a2c0ed889b001a36f4026802f00f21f843ef8f191ece087c31486490d3e0b5e23184471e4d076e1b08367001a36f47db8e8509623b1c12c8e931bd20004345804d1b0235f40ed83b905ae093c733802f064201e476687e10fbe20f478c8f67088e122c3148e9508c63a92245c00d1b7a00bc00086ab1ec6400c14480a71bb9076e0be839f063612c476382591d2601bc1088659049e399c190831f1d9a37f4023853303b6009c245842e83b700fc0ed4a4d801a36f42298fe91d4912c6000906b1d4a01cc7f4800d1f6e3a146c08d7d149a1ddc75f84611cd2275c25f84c7099e047c2588525210f010c214506d88c24272835c00d1b7a114c3378de9009a3e747c05047805a3e927f4c001001a3fa46de50378c9e400a80fc667009210ba80bc66f08a600bc7fec64f0a9d0a1e35582869f6f3edc8734ff78c0e18527f7c45908a63acc25f8ea49fd3116425f8eb29f6f094486b461587ee1e8225ec6410c6a1cc2000c001097a003430a8dbc9d97401c3fe40398c9e19ac37787eb2005000676584bd00723b1c0008e670c9e19ac8434f6180563b3e026807c82c704b4197816280033b2c01c8ec70dd63b3c75f8fb7200e22bc25e80011bba3b2c01c8ec70cd600346de869b0c9219340248ecd01e214a4752846108593b3e7db87df114e3b2c01c8ec7001a36f47678e7700a215447b04ecf80723b1c3be8ece9f6f12f47c0c00d010236f27b0ce850efa09747494f31809210b2793ce951d491ff6015807e8db300ac33586ed0a9f22c403e44bd80723b1c36c8e0b097a399c327854e897b00346de844700723b1c22c8eb308a63a9422d8ebf1b02) (ReplayFast.packedGroup 6 0x3642891c4ed0c3d44861e98898a23f399c41d511d879a0e4c208511b85d209f435a80b5053544660c583709cef163473b511787e21042878c7bb0f8e2e72532c3c71d261c7c40688cf21e1298e3ca889903b719740ed86ca907720ec0678a6514c5406631e9018a22b177c1a04f1182621c442864ba58f762e92702c5df1c0a2902532ca650f8e29825cbc35b00de3c42532c3d1038e177c6cf8ed3007e1eec53287830f2a226432e8b97095a1b2c47d86a30d4a41ac7da85fb0a5a136c26785989077298c3d7883a91f71774865483b922a20ec47d8a62a2230f3420848fb91f6299c3cb87bb14c937f642d882d05312b0e2ef90ca9413181c7a3483b941208045304813902620ea48ac91515852b162ec8dfc922b24543dd8ac49f8b0f442084ac781a23c22560c2ff082524567e2911115822adc48a8797158d444e3579108a2231f1c561510d8862136a884c27d05d20a6a878c6b70ba61e3a86dc3df11313b362508ecca1a30f7c0f050af8652211c41850a78a0215cc2a14b978c4618942fc852d0b31033e5cb80cf1f8b1f245614edd891e4342122c2451f892e5e0678ac7019e2adc1f883cf12ee2cfe1838412958f2b1c3d78ac292630c0c20a488f87261052443c415079e436a067cb97019e223c529888716ca429c88448879dba05545b080d907b624c42ef90df1da604e40a78b19110e2da459f8b630b0e062404581ba967f2d7c280871f078a17342b985151116232c3c786b116cd221e85783db16ce177c769813901b22d7c0aa8b610b9a15bc2c38b3f16c6221c280910d0a293b7676e8ee9937e43c45b485dd1dd217f427a86229dd3443c5b34b3f926222447748b3f2216443e3d78b6aa21717741ee85fd07ee22643d087a30d7e43b2881c4f90bb6187a87dc0cb21f50bf613f82fd01f21b8c1fd82e0a1fb1a1434f50fb8182009a868c0f3015d223e0ff888f21dd276632f842c911f276487591008fbb1f7444749d9840607fc86840cf972e033c0ff820321f62e5c4ec8a1921d6253a4ecc0cf03fe43f406781ff12ce0f6c2ef8ed3035e440c85789d8a207259c2ef87ad0c4217f44ed50338bbe41aa067cb9714a640cc88591031dba429c0678155208e2da2885c3d507ba2c6438d8b68a2072e5c8198a532206442c4df510d82aa3b4c5b0814f0e3a2c62881d1030e2e16345b087190f2a2da2885cb9720660d04881c5d90bba2d8438c8b68a0672e5c5299033072a2c62067c3d51dba053c06750df8bbe440a774c56f0b0e16345b18b610bea05c439e8ee8a13717f43105033a1362e5c529903316c2055476e85d90b1a0d044df5033972e24c452990f116d20f7485385dd2066440c2e88a98a14f0f7476e85eb1bba26fa819cb9714a640cc18690f116d20f7486f893106f217748818a99078626fc1948099060a21243ed81d90162429a881c1fd1da600fc0628145004d437e09c813f15320f6c067c1dd019e26fa84dcb9714a6440c86f909b16ca26fc6ee85eb22131ef45b4509b972e294c86f91032135441e1f385f502e21cf40f88357220b2144408510387b6437e76e808b137e0c1407a84f5024539de2fe8e76a137177c84d8ed2a0672e5c86f903314a5437e86f91018f92275a87fc7bf13b143f687790eb87b643aa87dd0d11db943b63438166a1bf2e5c86f83dd21da43e65b490f18f762d9a876c3db07ba07fc87650df972e437c8758a1921e240ca87bc5fd0c3d43d6406888ea1e307fc87590ef8f922a8a876c7bf154943ae2ef8ddca1bf437c529820314c13b7676e8a9904062a8286fd0df071e2d2a868d0d11e061efc5ce50df840640ce1c78b3e972f2e5c8198307219b0e5c20a4b97972e40cc1e790df219a17743ca8d91215e161c4ed90e5893a0fc42fe87a10d0e3c5a866c3cf21ca081c86690e78f762762872cb9721c32e943dd8ba2a1bf43744ed83f121be0f3c20990e117361eec5ce50e1a19a1f044ec50df87e20f3c86d8412a1bb27541008966a1b73c0c2f582a7113143661108338972f1ebc5cb4ebf879e0bec75f50d78a0615925cbcb970f622e6a869c0cf1e05434655080cf13a92e5e81987af172d433618389d6972f43345cb87a713b12e5e1e78d91060e10541c98b97219f13d43124b978f36161c2c681a90e9e1cbc3d38b969c1b1cec5a44b97969e2cac5cb8b930e7605c438e8e0ca19b17744eb90cb89ea3f8a857c5dd20d542b62fc90ab8b0e1882853c4f50249055e0ab833aa13b17642c68340a13706bc835c5fb0c4141363d38ba0a08f1c6438d8b24a06740cc183894ea0670f3c53182070f5e299a7c0c3eb08253df63d789da9433282452981ff14313c1e2ff81829dbb08040ff8b6491ab1e0439f830d11a93b661e98ec69d9b3d4c398415b82b63b4a46ac8d50f393b1e1808ebf87da104a759c5df21253a96186885a9bfb17e46fe4e938782173405a8e85827e076273bc5d90c41399e1cb8e0b86121052702c3f10bbe0f440f18117082537f62c086209bbb033c0f14dbd808e40526cfc5df1e0d364e2ef81e29b230fac1c684109b0336046c9805f00ba36426c9cd811b3e016c6c94d81809e01440298e0489a70144228867d00fe3df421c44cb88e241321b0c04d00f1068e40c808082e704b40d1803f21b100360348ed88003382c7638173000200346de8d811afa134c26583610052)))) (q (q (q (ReplayFast.packedGroup 6 0x22d601e8bca90873c6441f47d18dd20a4c179883f1e320874024803d17b11b5e01e8bf68d770ecc1d4867305be0b8415b82d70052457c8a786bb0ca23d8c40d884105e61be437486ff1ad230946a68685098234dc0298fb708a205d46ae46bb805217142dd85b30b82453c6058cc70dd20bcc41f88430fda401c03c800b00a602ec65d84950982001a339c2d707420ecc158915f229e31bc37490850dae2f6433987d1196519ce8af90850dae19cc5ec83a107660ac416b8c6f0dd2453c01488b51e261aec12c8cb7117e1f8c42082f70806325245fc081229e00a42e285bb0b661704223836100f230dc029804f197631d42608e69031612d4003849514491aee0148bd904f6330c1ad8c75009e01e4335864b0dd21a842e285bb0b6617043f087e3200e22cc42088af0d763e1434d8495186e114c00384c1197522d633486910d0a32e466180530c96114c2a747c59fe201f236bc673210a0e841d982b105ae457c63786e9229e071c3e28047179e1b5c5eb47c58ce60e841d982b105ae457c63786a1229e1ba4328821d103622d435d849510821ae440f82f305ee0aec45f914f05ae00a41d083b3056217142dd87c509aa3974548844708c600e46a34a91a00e39a4515818b124301e40278c848f8b0e841d982b1132a13d43e28af6917f071c0238c5d192e1b5e0e88a908ce742141d083b305620b5c8af8c6f229e16cc2dd85c50b8222fc0148c0b179619447b18817114e19cc60680510aa119ce35086e9181619440148f631e3222ac40b908320ea307434282591e263044605820b00320e841d780470cb2301419b8647063e1c244908ad30c6219cc36b8c2d0e862b7a83ac66b0d36111c229845b182630640238e111cd239746028c090a6e0d0c0279074a2a307340e49156a10b00f416b4f85857a0bca637d14f198e309401485c50b66087440f9007007a011c5fb8c6f18a212d46a684951f0931462e285bb0b6617041b0807918a2014c2608d369f0b071c54781d119511f4615d867700a20bcc7c2823885af072c0e68f2305ae0e841d982b103960ea40e687d122aa454484282dea2a3453c0e581cd22a245748b18d73057642146715163a2a224940e581cd092a45948b18d4d0576421466b516583960734842915aa2c7072c0e681c9020a13cc01391618c7210aa8aed1510396073461282bb210a30328a7d15d229e30828aac7d105ae0e841d982b10b8a072c1d485b3039a12d4013821105be45548ad915122ba4584610515d851e0a4c662515ba2b60af415c8ce4a2b717142dd85b30b8230e415d8c50a2ab07340e491548fa30b5c1d083b3056217140e583a90b6607340e48d05181e341c65a87d1052e12d4013821105be33348a882c718764556277810485af0e841d982b10b8a072c2d981cd05ae3414607915f196a0a5c3e884b522b6009a3e8ccb5052e072c0e68925092a33e401382110c7210ac23b847504e90b5e0e581cd1e460ea41d083b3056245543e882dd22ba072c0e6916105ae009a8b0cc0d1806302c15c829122a10b5e1d083b30562457414982d722b60a4c31c88d909e610aa16bc7d122aa18e42e285bb05ae135a3e8d15d07420ecc15891550b8a16cc26284b509a213140e581cd22c20a4c49284951e46335c6938027000e19f402f8639043a10ac40b84470fa1458626281cb039a305c37f915f18160a444938026a2bf072c0e68f22924b072c0e68925004d45761d083b3056245540e581cd19c6009c107863905ae34cc33e8c21041e331414780330c724574215844711b23e9404d8bf2a2bb30841078cc5051e17142d984b522b713bc46c42d78b8a16cc8ac82d708554566232846304e9455e0878104a2ab072c0e69084a2a719bc7d251518396073448d8026a29f0a44605487d8bc60f6443e514d816a075a8a5c7890d531aa42e351498426084416e51479e0600fc8975145840a25028a1c33522752e6e39187270c8d298631e86330e6107e6302818503f12866302818503f5245606b81e4907725941008974819f033c48a894f107628645cd8ac314c1152e2a585c69737080c52940cf907624540678ee904062e6a897c5eb225d2e6e3e48b9aa283181c3d04ecd877e0b9c766513f8bd60f7c3ca50db8bd6436a89dc665045d053e2f5814ea26f0e3c11f8270a1ff180422184da9dd32d943e38b6683e705440f940cf9076245406781ff1dd13b3613e829a819f20ec067913b21fe2b0c76643418b0e0d02766cecd16d644dc2ef8fe30bbe44fc30c906aa27f3c0c2ef912f029a12843c185df038e171c897814507be078431087950b0e3d4c2864ecda26a177c0e385fd21f20f7c781912f2262078444c8795029a197476651018bbe188a87fc7b3220244fc4ed913121fd44fe41d8ac3227544663a49118a20313d4880513d8cb608ba89dcaa30f922a6289cc739214d44de3d38b68a26b177c771414f829e44ba899c0d11e0544c62ee8a40a25f0f7c769512b87be44ac781512d8f5e2d9a895c4ad1e6d2e863df8ba0a1cb03440ef4f7d8e361c745c9483b90763df4872512987e24472893c30d220d447e4268844a1cf1c7c19450e59cce275a86ec50b026d3df641d8915223e3df486e89d507a20e5c88b87b513b53bfe1f68efe9efb447c41d8f7d21ce0f4c2ee8795213644942c390e49efb447c7be512587a6) (ReplayFast.packedGroup 6 0xe841d483af05c226748ad86911e2639a478a855506e2092c1c582ab137e0b9c4c6515d8b8a16ec26a515980be23128abc4f3019d45560518fc09f872f2c0ca800b0766072c1d081cd1e460aac5ec828f00722fdc351865f0396073436584a917d61c145788927083e009a7b9c4a9010536166168ccb1af600e4029804d1b0a34fc2688c5699db3dcc345868719d93dce6c2868f19c933c6029843898df0cd40b24c5f8d463e4a5e2c43d019d20e667c828d8cbe0a520cac28d032a1ddc680428d832a34041468cf1107200a467e800b07660e842d98bc5088e00f45ef845908a633e467a804909520aac65a84270a52455410f881f200e31bc31d87950d9d2f16146803d032a34041468cf1107200a467e8bdf178a317c03e4cf18c9e012465a4c5f8fc23c643af8d0f19e200a40248047196a317c10f831b064a1d4c6854cf19e3200a40248cb522aa087a5e2c1cb0392014c028804f19ea333463d8557033a0dac1ad8d0f0ece33c241cc65f00150a3667e800b05ae0a32339c1cb039a3f0a16bc65f08e60a56254842a851b06546808bc5181e002c0e581bf039a33e4013820f042218e465a8ccd0066193c33882d70ce61a6c45588a9115e3c6445390071ec6087c14a828d22aa27647b9846117be33d40a08f6110714556295852918be0c9468546738c72111c22c844b085a2f7c67a852906ea342c3ac8d0e85af065468081cd0396009c34c820f042209d40e4847b05ad06560e581cd032a19cc013490b80a601fa339d15519fa06540058655181e083c65a83a1038e0ebc437847918be10b42948d0b067e0c94339890aa2ab303c1078cb5006608440ca907300164164223915908fa33d45ef805320520844666805f0cfa072c0e488a71ece40e421c8c7b0a6e067483ac3431f3541ce0e581cd20e541a62e285bb0cfe1a0c26a4af38c761b3a23fc65508fe1a7a0cac00b0caa303c1d983a1009200f402382ab15e611e434f8c5f17be072433486850d061a046668cf51a1e01445028c7b032a14dc13881a903260d0c7cd882910e610ea0cac1cb07520ebc0e48195033a06a41b74af3807a2f7c0148cfd20d22bcc34286830d02333467a8d0f0a76134a834c03d17be1954223841f08c633d40a080831a0d2bce01e8bdf1fc233f467c84570847072416bc0cf1935002e16b84231a0a303c5798049196a0a5c01e8bdf0052087440d881f0fde401c8348d0120ea33e424a84590176002c03e50759a0232d410e881f200e2f7c83a8c6f19ea014c229807c98df3c5463750759a022f7c83a845319ea1a4413a5075996a2b7c5ef5069809232d46828c0f043a207c8038817114e011c62f803d17be00a40e4907520d23f8467a86850d02014c6668d0f1f3628147d0834318f633c40d48192a0eb11e46078d05196a0a5c62f83a107660ac42e285b3075e12d467c8f35092a14a4685833f064a2b5a834c46d18df2a4463d4af3807a2f7c0248cb5005233f4579845108ae33d467c84c11876013483a4af3807a2f7c0248cb515bf068c10e467383a2326a211c2d707420ecc158867308452a3e0e48a25819e329a211cc210052012401e8047229e33145f98c6d084628945478d591522323456f8d65010201e422980511a6638446714adf80522a44646846d15be34ca548c04f00f12a3e040836108a2115c6268d330982352a512cc210fc21f7c78c88a71ece3d8c10c9037102a18a432486530636359468e8d77151e35645128d3304b2338c02886790aa231342688d72951f0e8429484271e6e1cba512c05308a23e1c21c8a231afa0e3c29b9068884700f45f98049198a00a42118421117e1f843ef8f191ece3d8c10c90370ca60c6c6b28d7708c611e46998d591f0e1cc43858d7c917f111c04048b58742071c1d78a8f15e604fc5128ad7072a0cda36bc0a3017519ce1d083b305620b5c36b88b5052617142d9803d0ce612d45f588b1892a2a42339c3a107660ac416b86730dae00f445a8293038e011c5e78bd703a22584262811a8daf072c0e68f230dae22fc609867305ae00a460586511162207c80384d106c2300a45fc6d70ce60b5c01488bf1806421460e867f18de11440ba8c1898df00a48428c1d00a601f43f087df1e32229c637824f181a19f433c4c6f9816194445848bf8052421460e84c5182e1134029807d1f4a1f84314867d1e32303412788b1a29e3d8c60546d78ce60b5c01486d7117e31bc4589085098a3122842c0530df2192c229866f0a9d22c60298029116201246619075843a13a6274881e91631be432584530cde22c47b04c6f805212fc63787e1098a0d8461f4c6f8b8a072c2dd85b30b82073478c821d1e4632ea45fc6d70ce60b5c01488bf18de12546a38d270092001c801d037103e401c2688361188531be2e285b3096a0a4c03b83a107660ac45484c5d88b2134469748bf8b8a16cc25a86d7052601dc16b83a107660ac445f8a91824a263a45fc053092a351c02486f9202e001a36bc67305ae00a436b86512006207c8038a91117e2b7e0298078917f1944801881f200e206c3f78293005201e4005804d0176125445f4a918fa219ca45fcc4309a2349a36bc67303960734791829307420ecc15885c50b661b5c3e884b5000e1bfc57a47d18cfe3f8236bc67f092a3f8400346bb83a2328a339c673056e0b5c35d86d70fa2)) (q (ReplayFast.packedGroup 6 0x72c0e6842111b63c8c5ec48db8842004405b85c50b7613541d083b3042e0aac5e58195051e002c01c80b700220b8432a81cb039a19fc3e9869f083e009c45ac707124d184e32a8f5a8843002c0ca8039016e004417086550842111c22686131eb634da309c5c50b763f22210c195016e00e400882e10842304c0e581cd0c263c8c605461380a6002c32a819507660e8410b802f055601f43ef87e31ece217c35d8c250fa6236c79e8c0c8843184c0ca892107420ecc10b82ab002224bc4928aed008e108445a892d18c924be1d083b3042e0aac05b81cb039a24bc013812511b124be1d083b3042e0aac0ca802b0022071c023841f084a2a34577892d18ca04fc0408819043124b60158053017924860ca80b700720044170800b0b8a0ecc1d085bb0b6617048af82ab1976014c0158655028201f466387df0fa63d9c49046bb8de61392309c6130fbe3d9c0ca828f051202dc005803900220b8432a86bb0282457c66387d31243236c79e8cb291b719fc0e581cd0422009c20f869e91371f4c26a46bb851e072c0e68f231971184e0ca828f016e00e400882e10ffa014c0288cd3049e32e2170cc1d17de351c6978053089a00ac0e581cd1e46330c05ed05f1f6d004605b8039032a002c1d981cb074207341708211004e00a48298c1d17de351c0088d690de6197c79180470556330c634828f017a124435d889b1aaa02043f087e31e32210440a82f31a320adc72e834306b60d746448d6f0a7e184a44dc4611cd2109c2c18a228d7712440e681cb0422009c0238c691e46330c1d083af088e115c26f8e69084e355429485811ada0cfc1928ad8817b30740e681cb1e46330c1478211004e011c6348d4700521aec22b8d551c22322405e8a908d7730740e681cb1e46330c1478211004e011c6348029010202f63f087ed0d7602f2008c00b0d4600e48298c1d039a072c1708211004e1a4405b819507660e842d9865f1e463e4c1558cc304160a3c00886cf02ce0ebc2e08d6f0e2a3d2421384610ec23552008c04718d22fbc60e8029038e124421284d1023e31244c8896111b6013405186d7027a004241fc07d1f1e1542410c05110421542170c9210d06416c00540b7913600e441f8195183a02dc6b483b303960e841d481cd09820b8462482bd1e460aac661828f0236261244dc039107e226c697415d8396071c022832f035e057244dc039107e2fbc05b8d69125a084433a8c1d0056002c0e581cd0cbe3c8c2548027008e24bc4cd889b1aa9266e2398d84925f31a4661805300560bbc6b6492d907e24860e581cd1e4609d248ecc0d19ca334c8aa8c38907f07340e583a1076620fc79182aa85db0bb448e898b05d2272248ec2e705d62652176c98513420bb44cd483f907e002a48cc6751f4920fe32a84a90d9618ec7f0466d9eae02ea111c02f0056302a05bc00b016e119a0d1c045228504ee0298f7f1f0d02de1d083b3055607340e5820f044500e600583b303960e840e680b700723c8c15584668073002c05b86a30072111c0ca83b303960e841d785c1039a197c79182ab02762f2c5ec8beb051e00cc81b844b08aa206c5f38bed0fde1a242689035179a047c2aa86d711b2124432384270d9e1c8438a413b839a072c01c8f23016e065422c8453182e402c00390031a4d02de0e581cd1e4602dc01c8195039a072409d8bcb17ee2f64377828f206e206c4208f8505e62f3415b8125020904ee22d845908a6350c60b900b1a9a001c69386ef051e40dc40d881f1082401c17982bb19ae384449040b78072111c0ca800b07660e848af82ab0cda116c22980b71832302c609802f0cbe12a46de8427098230142948c031852013417740b780561fec05b8cc7206e207c8038c50816f130437780b7198204ec62340b78dde13041d083af0cbe0b5c2548047084e14a419f80b718b630bc09dc28f206e210c7c240b78dde0ecc1d484c105c200ac0e380b7051e30dc051804d057a2a4c05a8af9034602d409d892d125e1f5205bc6ef005620fc3f68f19206e30dc051804d057a02dc48c891d15a604ec3ea483f80561f8441f8a911f0a0bcc6188e1122b51fee01585c50b7616cc2e08cbb1a6e34ac14790370cbe12a421386ef1036207c2948841200e34ec1798a910eb20adc15d8c811a7e3ebc669466da2be00e4223819500162f2c5fb8bd90dde0a3c81b881b10823e145e684c117ce113c5f6865f0952109c294876b17f5068e3f080788073457c33681951f8600e437781a31816309401784bf22a6304a233c65f1ee500e633681951f861ddc00587fb0056430401c84671aba3302233c3a107660aac0e384bf08ce26745518af1016a13bc5c750c18cde014c78a807d1982401c457869b0c921934664901788e612a46c2c529084d1fee605864f1b0a304c33780530ff5361625f8c250cd618aa336c1951f861ddc8608c19182e1c1480b915f1816193c0409007115e1a6c335866d184a36142aa8461206943060e681cb1e46068e0ca8fc3034606547e1916300721ddc660846122cd00e634a85c50b7616cc2e08cbb1af600e4028804d009e34dc6698c3f190243048b4c35b04f535766bd8039009a35742688c46a2cf07240678c94a2cb190436741a3834640da80bc1cb039a3c8c80b51638056454a80bcc0b18263c560299016933b130423381950766) (ReplayFast.packedGroup 6 0x17142d980b1096a16ec03088db00160b5405e84d48c5f18bc5f980e709ba17142d980b1096a16ec26b80bd80ce00f405e846522c118be07384dd0b8a02c42dd862f12463d64008492392463474317802b0396071c3e7824904aa3d846628d650fc2193c78c821f0ab63d4418d8d7718da011c299816492470944317c7cf1ec23e3c31747cf889a1164699867ba0a63592317c0a3009a338c33d8c8d041a00ac7b087e10fbe3d9c0758f3d057234cc68287cf21023fcc3178d650faa04a463684dd0b8a16cc05884b50cb2011c24047cf80560d2468e826b1aca09746628701124519ee671804d124a3d843ef8f671e7a34cc33d88a721020d0c3e7467b8ce219ec6b28d7d08c628d2492c44d08b2115c6998d6508da35623e7c7df1ece072c0e48f3d1a6601c40ce8bc5194d05ae16386771fa903ae10687f3114e08e411a80eb0c5e05ac3e7492388b219c47fe48db839a07240308e47001523662268c5c9087192c34d42e1838e072442181c703920b8245acd0108a633d2458c4590c9e1b62421c84312be080c4b54843840a07fc4be47ff8396071c81347f7a06e1fae42182f28dff3fc43ff46e999c632346998d1d1a9619f42268f9082eb00445ef87eb179a01ac1d083b302ea0ac40258bf317960a4c37484c517962fcc14985c50b662fac25a86ff092a2bd2374cbdb17be2fdc202c6e9103905d63fb80110fd62f340368be700d62f6c33e806917a62f7c02583b3075219540ba840517ee0b7c15d86f3116a2fac340869f08fe111c5f68551203640e2202c6a30fee19fc32a80110fd62f340348bd300d62f6c0368be7003e0ecc1d085b3080a099415586c90d3e111c446816717fd10160348bd300d62f6c0368be717c60d2446d824682eb1fdc00887eb179a01b45f3806b17b619f40348bd317962f7c02585bb07520ebc2e088b1051e2f641328be306da0d24202817517da159429e8b54880b2f6c5ef8bf70576101437e48b180221fac5e6806917a601ac5ed806d17ce2f7c02585bb0b8220745fb817517da159429e80f513d905d63fb8613088e05d240ec2bb1cb215420bac7f700221fac5e6806917a601ac5ed806d17ce22345ff868102e91fde00887eb179a01b45f3806b17b619f40348bd317962f7c00f8bef0fee0aec5fb88d917d6112c4468bff0d0e22c4351901117f6193440e48b191b22fac5ef8bcb0b8a0ecc1d085b305622fcc25a82931161236600887eb179a01ac5ed8bdf17961fdc15d84c517ed1fde5e6806b17be2fbc13c80f50fed22d65e98bdb17ce16ec1d483af0b822ffc1bb856d0a820d4c58047f7979a01ac5ed804b00da2f9c33e8239104a21043fb8bf310463c6481b8bd90cc2004c0e388b5051208bc1ca832f179e2f5c0e88940916b2f340358bdb009601b45f3867d04722094420870305e51fae00887eb17ce01c45e98bdf00e62f6c15c83a901ce0ecc16e88b48fef0a4c37c82f28fd71fac3fb8bed08322f2c05188d90496093c5f1877917dd2366008806f17a62f2c5ef804b00262f6446c8bcf124621bc13d49238396071c0d7902691b300cc147820b02521f3c40b9037102a2fbc12c8be2916b039c0e4811b17ae07a44b947f781ce004408d8bd70fee01bc3f5c7eb17b51fde2b784310b7617040e48bd30aca07a429e897a8fd700445ef867d1796028c0259094880f114420340b38a7a134a008c00b0022065405942f7881a0bb2170c83b138d0a5602b9094832b197c01e8477052902ce00880b3042202f2090d0370c9e1faa059c01107660ea40e681c901660bdc09082df020a072c0e68093004e0264479412181660654170892511b2258409044098b8a16ec2d985c118260a3c65d42f7816623641d083b3124a0aac1708011032a25840e481cd056e0414090840905ee32cc15d8cc685ef0a3c17b4409981a0aec61242f7817a026447841218b8a16ec2d985c109a2304c65d8d2f193a0a3c81b87051036210420482f681670e841d9892505560b840088195024202cc3fb828f116a02f248dcc490572337a3fbccb3057230da059c19502420ea41d982dd11b20e8449282ab038e248c48d8909051e02cc65c8cb3186e015c07787f71052414c65990311985248e00880bd8396073405e41218022072c0e680bd07520ecc16e8195181a300c15c812111b923661d083b3124a0aac1708011032a002c497896111b1247e4e78967016a263246cc1cb039a00f4013891f12462644147809b11b1264666187050136239a491c1c9019e248c1478c94923f0e841d78447089611244ec8cc31aaa14a4295828f1ada31a419f8325123d258600580110caa41a47c5492f886217142dd8c0d181624bc60e847d0c261352497c44b0db7428c36d492d8b8a10c47cc4925802207340e5820f0076009a490c3b3075207340e481050843134416f42e185c2072c0e68f23182e00440ca83b303960e840e682ab000e0a3c049809911e2009a170c1cb039a3c8c60b8011032a0ecc0e583a1039a0aac003828f11b202f601e8026816f10c48ae403989d22052008c0b708422fac0088d2700a6226c0ca8c1700720b842e285bb09aa248482b8cd7049e02f40034921816e00440ca803905c2002c46dc4470c25226e0e581cd1e46088a210c4210922065401c80b700220b8400585c50766072c1d085bb039a3c8c155889a8843))) (q (q (ReplayFast.packedGroup 6 0x2f46a585bb0b8205ac610808b006231b43ff8d590aca42e211dc00b009602f46a5823b02d630840518ca703d20b8c0458bf305a241c43ef42e38392250a168c00b009601e211dc2350016004c05e8d4b010e08ec0938e5b022e199c13a423b8016012c0438bf3194e01e43ef87f303d208ec6104235951e002c02580bd1a9601cc0328d3317e6114c2288d651ab2049c437902b184231b46bb802b049e0bbc662413d80563d84051811981d61f7a089c2b906920d847c78234801704640898d65017a352c0e581cd027a009c168800b1ab20b8c25f8d33089e2382171cc4d0422338c1d983a905c5002e36c8bf30cf6002c1348d1d0226359480787731aed0b4636c8bf30cf6002c08c813d04d234740898d65039a072c7918cc5004e08446718671184200cc05e8d4b0982454469982b700be0b4411c844f1046356478c900f0ab635da36cc1131aca07340e5813d004e08446718671023219ec00580bd1a96014436c8c4d098234cc22982d08db307340e5813d004e084467181190226359405e8d4b07660ea407388e108a634cc25f82e39ae60b8c16388dc827b19ec61081cd03963c8c6628033017a352c01e804717e631b436c8491084a04f469984c1189a028c0268ca703a201e405c87ef0fc51f5640c8f50827b044c6b2867b184200cc10581190016071c20c866f08a6014c1688c4d01463d844b389d10fc204f43ea42d1839a072408282b705a23a547998ce28db3011c636803d17e60ecc33d83a1039a072c79182b3198a046461081131aca071c1d7891f08b6356436c86631aee0cfc1928963130e02d44d346d9839a072c7918cc5008e31b433d8c21023202f46a583a1038e0ebc4cd8d77067e0c9465381d112c5046633d800b1842044c6b280bd1a96072c0e681c9023204445f98ca7189a226c06780a3009a116c6ac8f23198a193c36c804718da074403c87e10fda3c6405c821f09220c946bb87cf8cc6266a36cc1cb039a009c31c84ef085519ee05e8d4b0766072c1d081c7039a19ec08b8f23008612ac450467b817a05ac6a5462f9db63d8a0b5c04309563eaa089c0bd1a96049c05e8d4b1842002c3178d33098212fc6268d730146044c5f9804d04aa05ac671462f83922894005825519c6017c33d8bf3113611446ac886f04d61964317467b817a044c6a5462f839a072c791815d998a0e841d78d1d066e01e43f087df1e32229c2ad8fa11aee35f4385904882270ecc1d081c7039a099c1368011055a045401b80da817b17142dd84dd0c5e135c33d80bd1842010c3178c4d02ba13741d981cb0742071c1d481cd0392248c033846519c6009c83984450c7210b408982ad1a0a0b7436c82b91212244c6538fa90132080451b41138f9e02f461080430cf611940e681cb00ce009c31c842d20e61114089826d013e35942c184551ab11f3e33d8465151d19ee05e8c21008618bc626815d198a2f1c0df8bf3005e013446d892319c61f3c03e82bf0cf5236e31788da9247072c0e6821100e6009a46dc5bb0b8a137426b48a1855a038a374cf891ec518be37480bd184218bc682810909ba22840358ce31a6613743178d05017a308408488a100c22fcc226815d09623312450c5c50b7607340e4810505aa1352374c0bd184218bc68281090db207340e4806d05f20412317c15d198a02f461083b303960e840e682e5055a1b640838bf3005e18bc03686e9004e084467184d1104235ca374c0bd00863082317c0bd1842072c0e68d330c5e338c108806b0086009a317c0bd18420ecc0ae83a105ca0ab431786d9838e073402180da8c5f057466280bd1842041c5f9858f805e05be226905682bb072c0e68f2302de0574671858f1a6618bc6468063207a2fca317c58f09ba17142dd84d7017a308402081c7039a18bc68281090546036a317c06117e60574671858f1a6605bc0e4888d1afa0204512815d19c6163c699816f218635cc343867d00961f7c80388a71ece22bc840843911b60d0c29b8d651e2e1c1434d864d1aed163e038806d00ce2fcc0258c4d191a05bc0ae8ce3017a3084020858f1aca19c47c88d1d04ba341415c88a10e0a20944148841200e0bcc03e8289005a3dc41978c6c8b1f32346268ce307660ea41d7846304c2099468282dd1a3a0db415c834915fd05be0ae8ce322be012c0b78bf3089a116422b89251a6635946ac8c8d00da21bc6268c6d005a099454880e91a3905be8af80671a66112c1338d6482bb13742e285bb1eba02f46108041041e050e0e581cd004d02f6058862f189a1b6449780bd19c601ac124800a817b1b6405e8bf30c5e313426e80b1028635940ae826100150576028823100da01a413286e8828702f45f9802b00a201f43ef8f67114e1f8478e82310db218bc62684dd0b8a16cc05884b503960e840e681c90d2a19c48408f231e36407c03680690a1e34cc2438c8d0dd210e40ae85290b1e05c40b78c6d1aee1e6450f871b02851b6605e8bf3005618bc5e381bf198a248c6b284590c9e258467180510db201f46bd8de892c3331405e8bf31246359422c862f189a02c40e581cd042201ac00582511a3a02043f08f191ea2410c63649238c5e3134058892319c6095403580109247248c497c0bd0f9f1f3c5f94923817a2fcc028802b039201f43ef8f67144a236e2318f3d1a6502f63178c4d09ba) (ReplayFast.packedGroup 6 0x1ac01348a18b8a071c2dd85b30b82073441f8cba8fff071c0e688a08813071c0e6883f186d0afe075800b038e07343ff81bf80521022076c0eb0016071c0e680ed0ce206fc67a82bf1f4a1026017883f196906fe076867101d6102469b81bf057f00a47d241bf88122f2402880b1001606fc0e381cd11b212b415980e302160aa46278cc7005e0afc03e48d9881234dc00581c7039a35343828f151143331c41fc2a90ff712cc07144098ce2014415d86ef1ce21542076c0eb00ee002c0e381cd199a334c67280530dde3c5465986610552010413c822f01c60cc42568ce919ae193416240eb8016004407580ed00d610243fd883f181a334c0a08ce4907f0044076806b0812002c07587fb107e01a40258671114200ac0168c0f1826302446d8c25180a45647c8864d18223f7461448a18ce20044025807d0fbe229c81d88a105763e9467a48a18ce23e9469b483f8022012c6808c1d19be35a4015883e8ff7004400987fb11b2228469748d988a62422204c0ed098a0044076806b01d623642048d2f183a337c0159056881303ac07688d90812149e2938828881303ac07688d900161a8c008806900d6012c00f83a10b6610243378fa51d2a00ac438865f181e305c46d885f0e0a1a1c0b390bb09c9102607580ed11b2002c351801100d201ac025801f0b8a16ec2d985c119ea304c6698c811af6403465d8d3f0cc21a1c204864691b323646a384531a4d236e60e8c09181a30b4229888c881334bc6098cd31902349c015845900fa1f7c453900d1a7e1dac3858d3a81db03ac008804b0016102433088db1a5e33d461f8c13014624247b087df114e1fcc8188cd300de320407680ef056e0af469b86a30d163e4c11f86a3009617142dd85c12032135c48f88dd0d8e15b427784eb211d247e351801f123b0e842d98167122716ec1d487a09213116469384470db1236e008804b11b619bc2298f9d0101236e008804b0026002c6808c1d189200ac450807d0fbe229c46d8c8900de337c470c67d113d236e0058d01189230740088013114245546b486a3009600ac03e87df0fe63d9c05184090cc203ac00f8077074216cc0b4888300ea35bc3458f9311b60adc0b388dd8d4617142dd86e50d8e135c27587430e8213bc84780ec91b7002c00988a1009600ac03e87df0fe6380a204c0eb0022012c00582230ff601f43f08f1911b634bc67a840910fe32e246dc223001603ac3fd9153002201dc13a824300de012c111800b01d61fec03e87df1ece007c6808cc3183a31246448fb722aa220c3298d691ade22d684f8d6c8ff73e540088013116a1fec22988a1914211346a347fb888e34bc609845908b6349c23387fa9143114c22882d71aa9226e61b82cf198d1ffe45a8cf51a02285468340eb802201dc03980eb04e91b4622f828c85c319dc2a88239058e30ea075c00b01d604f622f86d881d701dc008807304f201b4038804b023e1b4409e80eb1892116462140eb85c211646428c1719ae00ac05182b901d50b8660e8c8919be246c01580a301d703ac3ef8a90827b01b4038807300960b8460e8c891892337c48d813c85c3012c039807100da04642e285bb05c2136208ccc43190a305c66b80810056028c15c811885c3007c00586a30cc21a24323806d00e201cc025870505c230e46188c030ce200ac03e87df200e229c457900d0d36315c326870b18a50b8603880730b7616cc0e480810fbe229c8188c77192e033c0f484611286187c1cb82e08da30044036807300e2007c0058ccd187634046078c7b19f219c401584590da23d8468387df200e1a8c34488a7115e403468790111a16193479346d989523c6a33dccd70572310a19fc4eb09ad0b8e48e8ccc85a31dc466442b3895a3eaa086c107021a004211dcf5f128105761d085b30d9a1b2c32e8794817b0184859400b8016111c05e8d4b0766072c1d081c7039a11d422f847308ee35946998d5917e619bc0ae8c21095605ac02180e30216045c6268d05055a3c8c04087df114e3d9c818903919c601bc646415d817a352c005847717e611cc6ac823b02ba33140e681cb1e4600ac22f8d3300a611d46b2866f088e072403f87df114e3d9c67890390a6e3234034806f189a338c8188f9b1a0a0d0c12e81bd032d08ee0ae8cc5009202f46a5800b08e6356423a8d650396071c3b88d77046b14cc637415d817a352c005847717e600ac0ae8c6d008e02f46a5800b08ee2fcc01584751aca11cc6ac82350ee235da11ac15d18da02f46a5800b08ea35942398d590396071c299816506661df468e415d817a352c005847717e611d46b2864f08be34cc029866f08e635642238bc7037e40fc3ef87710efa1d947b38d771a3a35f467890390a6e43248278ce2801702f46a5800b00262a3c0ae8c4d00da01840348d3317e6323422984511aca3564093865910de40ac610842d18da35dc168802b0a1e04a466280558ca60c9402a415d846a338c547800b0096004c05e8d4b07660e841d483af01ce08ec646806300e22fcc699845308a235946ac81270cb221bc8158c2118da35dc01582d1198a0acc19f815d064a09ac68282dd0572453c56942d190de049c1d983a1075e098413282b106763dc211dc00b002602f46a5823b05a22fcc017802b198a30843338e5a85a3002c043800b00ce34cc11d81690026)) (q (ReplayFast.packedGroup 6 0x1941d9806105ba03ac05b80670016246c08f808b129d047e0ca816d0896115469540eb8116251a05bc2230022002c3098067016d02f607580bd00ce11bc08f4223997e002a0b2c0d30d8d050604f81b104e503ae05e846102c902f6001800b01d60504075800b023202f40ca800a81d711ec07541bf802600dc008415d80be1ffa076c05f118503ae07580030016071c0e6817501da010c259815c82db19ec67c40ed97de2f9c3378211088e002c0e581c7039a197c02184b3004e10bc071804b0a560a241548bcf17b200d407640eb88f2002c32a90fd0016184c00183b307520b7c075811f02ca01848ad816d037e021c1d983a1130a099c15541bf87420ea4144808704de0bda0b6c00b023e004c0b2915d022a0aca0b2c0030016050665f8174823f002c08cccbf002103ae2e285bb17be1f9c05bc5c50b76018426d40038016000c05b84470c2603ac170915c81d703ac05bc00b0006236c14685c50b76059426a81650016000c08c80b70d0a084446d86550d4612cc32381bf0d8d02de05b81650232236c005811f042e228208fc165016e334c028811f0232236c00580030caa32e4017807d0fbe229c2a88d370d4619fc65f84b30d8e06fc3238c9d1a4e236c00580030caa01dc0e385bb039212cc21784790e6a05046954165921204620a0c61102772404486891704e207fc1cb89328233059446d811f016e004408c81410096007c00580030caa304c015807d0fbe229c859806b19a6154469b86a30cfe1b1c0b6813a82cb236c08f80b7002204640a0800b0006195424041198096349c491807100da04620a0c491000605948298011009602dc08f80030016304c309802b00fa1f8c42f814082cb1244008804b016e047c001846308f2304c695802b00fa1f8c42f870706cd050635d8d36816f236c00181cb038e02dc015802d0282088c602886f04ca3064608833f02ca0cd4160433f8006050405b802b005a30144378c1904460994608853305831dd461441418016000c46d80b7051a00b401784310caa17142dd8141000e316c65f847909663304217850f0a66332426b80530396072464a861101021f7c3f28f67113a40bc2bf8ccb0eea14dc29e8cb718ea01a41af819c8283002c46d81c7039a20fa05bc8db0006002c14680b70282002c00186550d460b0425986c685c707340e482db00d60412160c8db0282002c001805300fa1f8478c8431037e19540e381cd20ae3e9431487fb00161a8c14482a91ec63e4c65941bf8cfe1a8c322867302da184c09d84f3056505b6351891c828300440058003086205040b681bf00d201ac029807d0fbe3d9c0299057086a31dc29e847919b506fe00886550cfe1a8c2e283b30b760ea40df82dd0dca135c275891f0d8d06fe2e285bb049e3e5419f87d282db014c03e87df1ece229c08f800302da06fc7d286290cea30947db824f113505b6008806b02d9050600580030c260724067805300fa1f7c453811f0caa050487e81bf88620b8c8ad8fe88283014c03e87df114e0044035814082db415c44f41419952154464b413b8b8a16ec21186e4823f002c160800308f20b8467c800b11b6047c67a816d00a6000c32a83a10b6633f40df8011181e007c015814100fa04ec68387e31a1e1a8c33f885f02ce183c363849109c5108e08084d6837f002c46d811f19ea05b402981c7039a06fc25980e305120aa465a807d0fc23c6482f8f6285c3002c46d828d00050b0646d811f19ea05b4211428d88ea0a320b6c447089a20e208fc11f088e23740368c3b11b6248c66680510006002c3098d0705c20b1c4128ffb20de380c607411f91ba01b461d88db124601c463d8ccd00a2083403b81c91212303c040802b01460b043f08d07097e047c221843f13a625dc471816c9213000c837800a91bb000c005906f0021236e009804300212366102820313fd22d61008a06913f246467248838b760ea43d147ff8cfa40823f3c4db07660ea416f8011039a07248ae810b020905de40b908302ed03ae00184470d0641640054003801603ac00182cf888e32fa001c00301d6340400581cb038e073432f8043096632fc21780e31f560a241548cc3005e1f9c66f82111246009c697804b00d601bc03e8c4919121f843ef8f191ece3d8c16788830ca635a46b78ced11691f9e017807700a201f43f087df1e32229c7b185510c52194c6b4889f1ada3124294810b09a2121a204c04312450b4632f8a3e800703ac02180eb001612cc001892301d601dc00581c7039a057607182a904e9000e07580770016000c351815d081200a4017802d05a2137425981c7039a038c1548c5b0cbe32fc217852b090d0b4603b800b038e073425980e305521f9c62d865f085e0b5c29982d119811026204804322a6002c0e381cd1a4e12b4159810b01c630fc14482a9009a32e403e881910fd102602184090fc20202204cf1909ba01dc00585c5038e16ec2d985c1039a197c2598cbf085e038c243852905120aa443f8cbb1992014c337864d00fa3fc41c142bf8e0a3c520aec00b19ea014c0df807d0fc23c6415f84b302b90afe0058289055221fc65a41bf838e07340df40ed90fe3da474a400381d603b410882bf0006454c69b866b0dde002c0e581cd0086009c450804b1ff9000e108800b039607340148003005e1ffc4508fc10812) (q (ReplayFast.packedGroup 6 0x89c49742d59de60fe420982d501c92f1e1e68bc5870a10425cbc3ed223925de21e860112ed1906320863b0ea12e3e347875095f312342ba46618cc21b2257ac63b0d91237649c88dc95e31784790428787e23b52055c0ab050d281e2f590db140e1a8c07241598bd20f5c0ac491f8e16389439542c98a16171a0f5c80f106e07ac164816904620db2450c2311141227e330833882b7056c1eb81c70bd243541958015123e227a577c3370cca0cea46ec8dd17092bb62d2851087930f2414d8fdb0f1d2b665418ad38f5e29fa549c5d30d621e3a032c27304f601947894a9190660a6a547c0431f9d288e1f7911c930f2554511474d87de3b5a2f6c68d0e990b361f4880f106e07bc16685ed130d2a3639e85010ae605c42a14a259e7201fa406c80d119d25563d98954933b19fc4ce48db91b607ea21ac73d0a0217d421a49d38dbe274a199d12f066644fa0c0c1812081288e50a8b82848b061c1224a158f5e2e1a503c33f21da03924ffc6070f461e8436f88d293a71b845cd43d587aa1c9c361879293a30c3c1b648cf919e1e3a4e7c1fb00d23b5a4d3c0ff03ed267634087a49337180426a49918d021d324b0c60903f6258476b49878da61e8a4c2c017033125ee2f48cbc92ef40242b249738e921e924b3c16903d9151e218854692c71804309496182f603fa356c3a70f49168e24686df0d59090e30386e104861e943408276869f0d3c2d181ee92731efc49c49558f922efa49cc7c9177924be0a98336925b06a40fd41b9833a06e248ac78905060ee21a7c1c3101e20dc1a7885a8203060472840ff81fe3f2a07ec10101f905660ac891492573b34419c8331011060e3058182924b181c3d149238e560cea38ac14b02b2009a189c3130e29248649c8646869f0b241a781ea91a71d1c469491f8296009a48eced303c600fc06f491b83c63b4c01f8fb4922f088413a490d8c6e18cc3a8490b808610ba484c0210331238e303879e91bb1eec5c148db82d20d5a469c7430c8d056e1eb815a918705c42fa81ec91431b4c165489f87ae3b4a44ec60109b103a602d80e885df00d417745c58b821712047c44b011d044e0288112908719c4421489b88a2242a1c1c66f070510de0288f90802b005421b486d808e234a42bc3ef167d047e491811e817b194c05e483f87ee446241cc08b226d20ae0168a90902b0f5486c47ff88b6431233cc0351029132602884c886b304cc1ac45538086154a0e2c0570cf104ae0e2812a8ff70f1c2bf448b8bf6122a21fc5fb087d075e1e581d685c3176c17047e787a6445a3f2c1a1172d1f4e1ed8ddc82b717940ad47358bba426a383c04720d919ee0388e108ceb0fbc7ff432b838e21b20f0c3d103c1088e3308222825f0cac09741438cc6050a339c3d310ad185623e90988c2701cc734460f80923dc22e2c60b01ca0cfc0c186870ea117061f78a188aff17548a644eb8baa3bbc8a644e38bfe132e2c68620895f078c8a380de895b17f430a448b891213b426c448187b6437a238c0d103e510fe2ed9122886b3d140f64423874e0e6c18282ac8813033c1fe82f6876718241b3c0f71dad0cfe30583fd0f410bde76b80ce85c70eb41ce82210559075e2eb81d685c3122427684b485a301ac7d842cf89da188a159c2b309b10b162f481e285830fc44df42b39f7201b426a422380820aa411741bf8912171c25384d882eb128c25785c682db197462f412f825e122a0b5c0512075050e02390b08277132c30084710cb215ac84c85e10a063daa08fc65908c61204039842d1cd604662f084890ae90436031812d033e066205ec325043d02de32f9016811f017c162404b89521b1a001c00b0006023c0ba80bd009641bc5f3404b816e012c49640bd811e000c05b80bd02ea002c0868487197d0436001808f016e2fac5f78bdf0e0a012c5e681750016071c0e6810d12462f6c15c9031104a12cc42080e305120bca086c04302e902de001808f00960ea40869149016e05d40218142821b000c0478175024e000c047804b02ea002c086811905a22f9a08cc5c50b764432086c003011e2fbc08680b702ea002c25680bd17da16ec1d486a30d161b94789877117f6197404182a904f60d743d0410d8006023c0258bcd017a2fb45ef800b17b6015c0868be702322fbc2278fc68233000c047812702e904361688174816f000c047817500160b3c047800302ea002c00982b317ae07248ab404b8006023c0ba800b016e004c025810b0565012e001808f016e01b45f380bd17da01a45e9806b17b619f42dd85c10aca012c5ef8beb0892430c4aa888d17ee21d45ff882b0d0e3e6c1a18f170eda2fea05bc0bd0006023c5f68175039202dc7dc82b702322fac0868bdb12422f9c224815c821b046405b82e30219046605b8003011e05ac0ba410d811e000c0ba85c50b76102426a40b7817a000c0478bed02ea16ec2d9810b17d62f5c30f8611016d03ae1cb8270816f072c0e381cd0392010c7918027042204ea047c08f016e018408640b78016023c05b8087088e046205bc08f037e072c0e680870136009c0e480cf193630d41d48211229224ac15c8c96811f06fc005808f002212cc7d5408f811e02f400583b30b760ea42e082230022019c032806100c60b742b280b701d605b46808cf518f633f408f90f282db02f411180110752) (ReplayFast.packedGroup 6 0x333a308cce319ba16e42d8809d08d6336464c861f0c22293a667c7670eca345a524c8a71492333a671c46f0aae069c7114a4999e641fc63e87850ece34443be8cff06ea156467b90750e9d0576131825f04ce05746818cf30ee634343be900f19fd1bb63768cf70d1234220aec8a904c6097c126826707560ec465d8d1b19c2338c698815d0e6e41f4446834b06de355c64581a71a360e8c1d5840d194a100c524415d84ce093413188a91976338c6988ce902ba3382674c2671ae2338c698824d19c21e1c3c282bb1ad6091c1a18efa99cb1e243c3820f0cce191a671c267049a098c12f8cc499bf0ae42688c4a998b338468d8789076a170c3c383b70b720eac2d883b1041e199c2328c0f0c8e35c41b7868906960b7c6b582bb15fd32ee3c485c3076e16e42d8820f1976199c6078cc499af1dcc6754cbb99ae32ea66dc66f0ce2335266bc7890f0e083c33386470d0e3312669ccd1199b1d9c6774cc5998a332e3be87651a4933166628d171a4a403c664c7591a4533163b98cc5198f1d9c6b14cc5a01e1d9c6c44cbb9976344c3b9877d1a7a403c6964cbb99761de46904cbb8cde1bbc34d864d218632ea661cd1f032a3452660cd5b032a351265dccd119d61df48078cdc89ef390427b901e99730f4c3ca4cb785223d8a65ac2911b9532ce30d84ce995332a44fc86b713bd32a635a86b313c1329e02e8541087532760fd80ce993717fc1f781fa992f122478f4c9585221ba236bc1c50dae1fbc4124c8d9eca01e2644c02f00f9321633e8f96990320140ec4c7b87360e7451a861306d931de5358a2b016a283a06fc3cd01be104263ac4f11ea9055e187838902ad31be3e3896c98db1b8430384d498d31b043928798951b17d4546489b805e226a00ac1c7002907c61f381f089c7176427140bd806a02f242bc3cf10ad298e2ee8a6289d70f1c2754c6589b2123c0714c5d8036004c07141b9802e004c0dc4179828e05e262dc5290675315e2dc85c309b1314e300856489b716d426d4c5180e2111206dc01b0026036a627c6910c8d242e259890a989b18cc222433987b21e6206fc3a507360ce2010c021002e037a624c13102bd310e1078c42988f17ac3cc47158e2a3b4a621c213055905e62858178987f3c6c2138f3b0cc60cf2257c5eb1e0602942574af38cb210b24a1c94304022502188c63722c90336066802682f30c440bc4a178c662bca46cc17d036522d646c88b511b2285a61dc65f084d242e32f890a94e30fdc3a18bf28aef15dc5384c39921a212a61bd145129930d6331872a93a3111431e850c92bf01a403589d0907720ec102820312bd30c631e86330e550b1606882c4981b373c14b8e4c9807111426a4aef8cee1fd252bc57b14ad136e2de84da92470cec3858aef124529c62bd8a709213006c4844b3f860a026408d84c502492b4e07b81f883e317d40b881f09523178c30384170f2222647a4839b0dc21e8a46dc0f71de515fe05a86b50afd21761f883cf167d214605a83c88ff3178c7a4879486bf1ea4540432986520c247338ad307e23c2c7a043578e3a300a194cad30c0e3d1c37086df1e1e26ac4f9899f186226dc194837d186226dc4d588e507e21e847a386d306ae0f446178c3486af25f4472873712d6189c1e1899304fa0ba41ab89f507a6059c2f385e313ba279405a86b515223a4a1abc2e904fa0f0c0e183e5061a1dfc2eb86b310b621743fc8dfd1006231c42883c506ae0c940f48ee6865330c44db89ab06fa0ca41af8c0c865326ac4b583c31e1e267c3038f470dbe1b8461889b707ca0c3447283f10f421cdc3dd89f507a6059c2f189e5027e1c7419488db108930d63dd89f498630e2c3dd87e713e92b4e6188397150630c41cb8ad286cf18241f783669863105418489f70f5e27ca617c5eb02cd30b61f8914098531994396431987160e4418c413382660ee2612c021062a3e7a503c3fd038e1e141ef8ef1140d0d9606a814d03b904ce1b2813286bf0cfc1e88fbd07fa182c0fd835f1de603940e3878502660ee418180aa820b008400e8104984309cc138809d0d3d04ce099871306312f361f38bcc983b0e5c2084c19878617447424931872e24c20efc5e9029a077a46ac27d11a9305e1c8911098270fbc87143bd877a0ca20efc0d703bd3046153830a830303fc0c08026981f1a347b647d784fa0f043eb4c0d87a23eca1e2c3c50f1d302e1f5838b0821302678086a30dc930162628cbc98070f0c4068bce97ff0fdc30388d30dbe1e92313c3cf0c4d2f8e1f88be297f70f947524bf7879e0c0c10348d38c0e191c46986e10f492c565fb8b1516392fde1c0837d16812fce18b836e864f0c341934bef8b56393a5f6c3af1e95236e42688da901b04fc4064beb879e0c0c7c046e58c661b925f3c3ef1ded2f8e1e784129627114433e8b1295830fb4560497387ee25ca5efc13f0e3a0ca25edc6830c8d2f5e38b8bd6962b0dfc58a48338702102a2bfd109106615fa16cc3d3082102ae16c80aa91ab0f9436a85f311a92f6617f841497af085c19341eb87d207aa5e9c13f21cd2f3e1e185d1027e0752461c3e711852f360b885f506ae44140f6480d9e0a0ca20ebc5d7079620340eb4bcb8046006406e433387b20ccc2084299877e0a624c2c92f130a037a14dc3bf05352f2635284da925f006c00980de87f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x390202ec3b107560db401d83b50b721e0c3c285bf04f2017467286690cfe1a0c16f856d013634946778d111926361c1a482bb16061e9c582409b9b020eac1d8836d01360574126c3b507560b7c3c28cf719aa34e41a582bb021905761da83ab05be1e140ae8c7919ce0d342a0810d16ae1b545aa415d8f0a3e841a5882910e6329c647810d057631f2086cb010e722c1204dc3b507560b7c1d8836d19e6334463f8d131a420d4c2a082f480c7334463f8d13111a349202ec7870f0a264201dc78707561e141d8824d04be098c02e809b00c60db408685ed00760ec41d5836d0b721e142df85650e9d00ee223803b07460ec41ba86671c82403c295833b045e057417b8d1282bb0dd4295900f19b60ec41d5836d088e0ed41d1878508961d3c29b840d19863454357815c881b1dcc6758c730fea3242201ccd11a4210842a843238ee6362217bc7731a790bd615d8b00846f199c3834197907625f44e381ff12d50436131809b0ef21d7c692406380ba111c131824d00760eac1d88063021a28d41b78237034e155c0db8ce3206a065c2378c56846f098c02e8447021a28d404d82f5021a01742238263146a332c04d410d81360174131825f049a16e42df810d0cce339411b85630d0e0c8c17b8d2d08aa34a217bc44f05ee33fa191c25f049a0eac01d826300ba026c0868237088e199c2158063074616c4297840d03c60c8c201809f030a20ec276869913e5100e3c18785013211bc27c88b51e7d0c8e64f844f194108de223803b021a39040db85590a560c8a086c44700760eac1d8823706de04342018323036d11be2dc83ab021e3b5a191c44700760ed41d183b10cce10ac807833b045e034c15886af032a0c8c2258d530ece330a191c3a307620cec1d5836f1a2633dc66a8d4118ce34f4694834b06461c1458b440387620eac1b78447076a0e8c333846f1a2633dc66a8d411a5a0d2c22a8d29032a14bc2068c9f1a6a0ac460a840305262b82237c44f05eb331c68b4237846e339417a8cf7089e33fa17ac6330d0e0bd417bc3b507560b7c22383a3089e112c66e8d171a8a357c15d81950a5e33042068ca10562306c201829315a90bd662c8d12846f336c3c282f71a2633dc66a846f0d0e34e437782bb0e9e0d0c11b882510820bd42018c9e88df1e1c3c2874a85ef111c3c3878508961d2c01d81b7034e0e8c1d886330d0e166c2cc846f0ace0bdc66c8d4f0dde403c295881d06760a241174567807606dc27c8f1a88df33ec27c842a84671e143a7415d8a5e0ac204dc26304be093413387851a363384681809b1a62017c33e815d06860d2c6b88ce50d0e35ac2a8882910e622143a7415d9a06346c1d183ab0f061e140ae840d194a100c5a287a7168d05766708d310cfa017c1d583b106de33943438d6b1a06346c652840305761bc437e409b84be099c681824d19c2098c0ae809b19c2346c645834907620eac1b683b508de134416f823288df338468d8c8b06920ec41d5836d076a159a0aec267049a33841318d1b00ba111c12f83b507560ec451a8d7106de0d2c0ae846f0acf0b74119cd031a360e8c1d5823288df0574133824d19c2098c68d805d088e28d46b8834b07620eac1b7825f1a060ed41d184d105be08ce2068ca508062bf20aec25f04ce340c1268ce101370aec04d405d84ce01740ae82331a61057602e826702ba09348508ce08467099c126825f04c601746628d028137337c6b5405d82ba3d9c453826304be09341d583b11492026c1b6805d0ce240c4119846f00b622042a88c3d1a42345c81c84d11a2511be3c385b90f0a16fc63f8c3308de324c2358c830aca017c3aa85510d0e323a237cc87069641f42b34233a06219c41198c7f186611bc649834b1f36159e11b8c8305761344647446f86ea3cf464142338ce222048068d2506ea3cf4689405d849a026c0ae8f6718f208cc66d8cd500ba3a52119c09b049a31e41318cd107620eac1b685b90b7e08cc3468cef08de33742b3853f069a429404e8b4888df16e41d5846f193a3262119c7890f0e083c323866519ad026e04d866919c9026e126825f04c6057452488a70f0e1e1404d8233206242041a188c115fe1a342b0875495ff3d9c453855121020d0c57f87870f0a32ec3aa86871e7a34e265dc5370ab210e462cc77d1a592bfe3c387851a421a1c3aa85370ac210e468948c182ba229c2a88263118230f469084d12142344a460c15d114e15447b38fa118b2361c2688f3d1a8108ce04d824d02ba3d9c1198e9519a908ce126826319a211ac666409b8466026c235c68d19c9026e126826304be0574524803b041e10841d183ab081a11ac20188c114a6026c4a648c1875602744b080ce8467093413182330842333402f86118ece3502235cc9f00be3262210cd1300be334217bccd900be34a2119c24d04c6108411983ab07620dbc67188c119c60bdc6678d2485ef338c1a5877d1ac508ce210824d04be098c0ae8a49197622b442088a704660bdc8188c59069630f217bc5b9075633443088cd908d60bdc64c46118e0a0bd42018c98846708cc6694421849a098c12f815d1492229c2108cd3206231643b38c3c88430ec41d5824d04c60dbc12f815d114e0ed467482370842184457f4ce9849a097c131815d149233a467782bb09a2361a674c3b107560934131836f19c6) (ReplayFast.packedGroup 6 0x432025c05d000a09743c485c30f0e0edc2dc85b10f06083c333804b00c6303c6888759021a3432031c05119ee1dac68690550cce1e1c3c183310e6614cc2948c610ffe33fa025c05100ba19c40028551009608bc6a7870502ba0cc41978d8318e2193401680630d35057602885510cce19c484083430f12170c1db85b90b621e14107815d1b0e303c69c80810fbe3d9c83b8c8482bb01442a887870f061d640ae422f80ba0144002822f20aa0202117cce50d0e1a243c387831a821d640868d3c809701442a8805d2062339402588a9115e401c3fe822f0d1208cc2628c40846701740288801009508be3338c27147e428469c404b80a21544672866700920174002826504ba00ec3c487870f06079402586871aea0b5c2548d5f0d9e1dc448b815d9852360a025c1e500a215448188ce50cce1e243c1822f0d1205740258000845f3394349813d1ae9079637c884282bb1d6467287870f061a4c2628c55021b0cc4614408f865e183a02ec08f000a099401d8bf119c2014412e8d030f0e1e1402e8d49021a05746b584d11a62091c82b8343005600b477d8c1f18d635c405283531fde322a0aec6770576154437986fd104a217c45c84e70f721212086c00504ca0974681803b17e23384047805d0b8616e462b823309ad0176028805d1a6212fc2608d6b189619dc2a88829052a401c822405da186408c02e8d6a811f111c002826500762fc412e8d03076a0e8c2d886671c8204340478d3108a211346ab8d49035214ac29786d918d6307c0f28d6705620a4c8328ca4811f3394002826519c200ec5f8825d1a06023c344860f1ad60cbc635802d104104366728667000a0994670803b17e209746818789076a170c1db85b9075616c41d8820f19160434698808f181e1a2430783771ae20b7c6b5839506a60aec518410d888e3904024826500762fc412e8d03076a1e1c1d1878508a211346ab8d4905860b5c29582b118d608dc3078a05070e20846b88efb1ad503b616182d70561023e1448ce500a2340c3448d6b011e307c15484051acd023e67286891ad60a240288d03076a0e8c05882b1103a04f43798d4880bb13146254005800a3392014c34305ed0016086815d011e3384028803b04f200143c286690c66017434686871a6235ac014874f06864204414900701da262460f40ed9ad634c402082a3045e093462580ed088e11342978d48849b0a8c02083a30b62083c03480a502121c547e740298a6e15646ab845109a603b4014802b005a312c60f8c6b00d20a8c084886d1f9d01760ae808f00ba1d8c6b8408f821a01741d583b104c23394340869d0cfe0dbc04783a307561e14207824d16a21ebc5a6424d8f060dfc87c408f87620eac1b7820f0cb60bd42dc85bf1c820c8c6a0824d011e158a191c451064614a43b1876f1b110c8e3b18d6285ef4094642410d82ba017401d820f17e2098432d82f517d233945ee867d00be2f841da83ab0f0a0ec4340867f06de300416f8bf91f420d2c15d8829021a21cc44242f58f121e1c5ed4237805600b4603409b8cce1e1c3c1809a846b012411a415d8ef20172047c5290eba34f202ec00500762f946688ce502ba344c02e86830d12349413c8d1b1a42023c67286891a421a0c68d8237115222b445788a710be401c2648c3d05ea345c22d808085eb33943418d1b0cce0124230842b0982124468a845909c90a963c18759199e348c2948c30846f33943418d1b05ea08da0aecce500762f94218815d1a360984340869d0cfe33cc6928e41080620a44398f871a2e14a43ab8d2282bb00ec5f28cd100a21a54229827902ba200411bcce50cd21e0c34d864d1a4630c429487771a2d05760ae86f51a3d023e373815d1a3d018e02887c480bb1e1c3c285610d1a1d2a002c05d000a334463f80631a4a00ec5f282611a3608dc02887890b860edc2dc85b1041e199c6078d13100233943438d210b72083c2d887890b860edc3338c0f1a26012401d8be504c2346c11b87870f06023c69182a5044230a2047c6710c9a1dc4047869b1a2e345437382d71a3d0a9630785b9041e16c43c485c3076e199c6078d1307461e0c1d881a318c600b40598d170a52248a11bc45308d6344a031c03b000a2f94668805118fe01741308d1b07460ec48068829200e018c152844708b6114c68b8d13046e183c62d8e40854b1d6469181a3207e318a031c05d04c2001468d803b17ca0a9468f806305eb111c22d8e411a2e14a466440638c96334463f900d114e22a439b867100c61a6c11986e71a4100163b1800482bb1e243c1815c84bf34b46af82338d1233920aec2a50cc1001602e826107620eac1b6803b0f0e1e14002815d0bda30020aec15d08d633ba0aecce50d1a35c4649907f1052401c040844708b639046b1852906450016672803b1b02017413083b107560db43c28669000a33845ee8cd519de114c0ae87df1ece41dc21c415d88a60202002c03b00ba098400286871ae230046498d4108a6149c83f40058076360402e826107620eac1b687850d2600141a48c8b0e9e18cc3c385b90f0616fc2b287731922026e294872a800b19a4130803b0b7216fc840882710523fb48038873046614dc2b2815d19062fa43fa8c67000a111c04d415d8872111c0ae845319161fd4720852b18d50576223803b17aa1fd45e8809b8a56)) (q (ReplayFast.packedGroup 6 0x7c1c588f5120a1c6c47b85d70f1e0c3446388cb109a211c5e988fd158a066447f8c9b0e6623ba145c28b1201074e20a826f03a50a2e48287c11205074e0018ef1079a0f443fa84150fee100400c802501320e2c7d188f50c72191439688f103a61c6c3218639041e1b2473241d38e3618e4322872d00063bc41dd864303a61b2474141d38c721914396821104260a2c14787ff020e0b74381831d11da241447b88f30382074c3bf83e510ca233a381cdfb1be2377c3818e8e8fff190c31c86c91bb51fde1cb88d68feb0f4420a87f5079a0e5c31c86450e5a083c478871b1c3e385414781d712091fd648887bb121d03ae108820f01d50b3e2ed82ce8fd3071c3c183df1de11c6e47a871b12091da63dd89288ecf240c35989048ecb0a5c1498e0e8eb70e6c1b647458e8a1a723acc06900e2378a3aacca9131e2654358899681bb006c00980dc853b0fbc2ff89cf193619d40e4878307a619cc7858411053a0d62399c17106fa1cf41f38ede886b15cc21a470f89de32f2379c0f7208110363798b59081a1c1e3e58b428de72b0c4dc449b8b9a126a376c65710950bfe1f682ff1da9103620683b5137110363768b590de60f444dc8ac721a6433c2068a628ddb1bcc89f90db0f060f440e3912f1e0604bc4dc8ec7217a0ee41f886ec8dfb16843d046f38de626e2167c5fb059d1bce5ad87bd15862d62372c3d10bbe364c3728ed28ddb1ec45ae46e98e3a1452373c7450e82191a372cc9b007e19d2290c5e718d21e0c0e48609192e141424484d91fbe187c29087988d9f131407246bb8bfa0fc43d0469d8c061e7a334c5dd0c41199e1ec87948ccb17f42ee87a10b421e8a330c5df21350ede2e8813f076d196e37086df0c8d18be01780510c5e420204bc6810e26191a046c097011a009a325c293017500fe052803f001918ee76b839b03c5168634385a1113105b60b686a30e421b3a30fc6a30d12191a308c04d131113e62fc8e54830f176c27c862282fb05f40c380c28c1f181c24686df09b1042e0858fb48bdb113404045c38ce2014401785c3210201fc32790e90fc1170e028802f1fe9159e0288de90acd15ae01e806708ca11142b58119085516e62958f288b6300f4214459b805e013c03f457f8afe166c56b86b115b5166e35b86b3165915fe5978add0d6a2ce22b3c05119111586337822e8a7f1134119453d84ae0b72289cf7d208e2caa273c1311dda0e6c76940cd851e1fda061c0c3019903260649000890b222c43d446f8bfa1e7a235c3f70f4510e64968fbc886f182c7a34385870a3caa163ce1b1c860b1c6f0435986b20ee2210c3a30825103e2769130881b44fc296912e865f0f1c2bf42fb85f60cba201c5d10e3a3baa1dbcbcf21ea14521dac309072210521d8c3fd14310dd62f490e486a70c341be873d17990b8e1718814869b177487b434b9d223b143be8ebc86770fbc38743319cf2392414b8dcc865f0fb47bb43238bbe188217bc28f1bad0b7e30185c685af1c6471f42c38bf6171a152c8071116144a14ac6511929097e1008a0e849b2aa456481ff16dd08de319863b0d9508ce029802f0dd108be327869a845317fc31041578e52055a113c2271bfe14fc71742278a7a14ec70041e58ca232da0b5c5d90c3d058e327838282bb19f42268436827b1a8c37286c6821b177465c40ed857605aa02cc0592095026e029903e80bb1d6c000403b9286255a002c03b000a092c127820f0cce339402e868f1a261844698405d8f121e1c627403b80ba00ec002824f17e2092c3bc8be480bb00141258249049e0e8c1d8805d0136111c228844d1c82355c6a485290a560cec076409b800a0924127805d1a06092c68d80530f121e1c3338ce51f261a3c6b58d71013621c443a885f0fd201e4015802d183e31ac08687691aad0436161852b1a92407c24886ba81373394334906280c723e403f405d800a3394347805d0ee61df43b38d630136362202ec00519ca1a3c12582a51a49012e3c387850d1e1d2a002c00500ba012c031876b19d5023e0228162809700ec025805d011e1dac5fe408f80c60012025c05d0096023c22980511175023e02588a711520174338800504ba1e1c3c18227011e043467286670f12170c1db85b90b62083c0ae864d1a7a358460787651b11023e3c38783021a04f404781e508be33da09ec13d1a7a1dc469641e5811e111c22f81e51a69023e33383b5074616c42df8e410a5e14d4158808e844f012c45388a91052401c02e8671000a097410780630092199c672822702ba03b416b8391049a08a411784bf0d0e34f43ac8d40845f1be41da83ab0f0a0b7c12f82bb16221ecc58542298f12170c1db85b90b6235e469a8c0f0eb20002113c0510c9619341178d3d1af211643fe8461197e30aa0aec15d08b21a6c38286ec82bb1e242e183b70b7216c46948d51181e3de2025c05100ba001412e804b088e116422d845302ba018c11b82270452014414a8cfb2062154411942959e3601442d8820f05ae0b0c12690310aa2097c25f8c051881097e3c485c3076e16e42d88d831a72303c3ac8d86849b1e242e183b70b7216c467b8d0d181e3dea11bc23701da33ea11bd0310aa208cc076c0ed0c1d08ce6a78d2909a23112076c049076a0e8c076422f8c9619346bc8d51027a34f20aeccff0aa2097a031c7870f06) (ReplayFast.packedGroup 6 0xbbc4a48053036611b4717410f9bda029470d8109021e04442b7807708ae253c12c81bc821f15bc6f6810904aa388401a844708fa118c6cc8e2f0bda24643f08e431e320b6c12c8ed11c52251c4ac82e90cf1042626e82551c421a1410880350cb20424223847d08c636640928e2f00a6246414a82ef1c86000472286a3121612cc7a486c6821309540848e371c42043c088c25b1b31043e26e803500ee115c0928081197e1f840008f1903c9042626e8e21196211e412d8d99024a010c65f811f000238bc32882910a7d02960848e2f098202947184109801e38841368d9900a200d41058659195a32c420c867d014a38c4088812708ea37142628e4320ae114471b826b1c5204240008651052e0874350862f102e18c41a183491ece1c2470084c3097610ec3f4853707ce043c2138f8d1e49043e212858d09f9042623a84a912963cd2075c26b1c5102ce0078e2104da36640178659002601a40368e011c5e02cc71b847910de40ac2168ded1c8a143c07540a5801e38840198e3d04da36641358e29014a111c22684571c5e38dc73584d110de155c29b8e431bda2bbc70040a5806638f40078e2104da3664017805100fe1f7c82990a11c5d00ce0078e21021e371405281090aa6000437b81411b3200cc22a8e3704d2403c04fc05b1c5100ce030800f1c42042402186710c9e1a6c45588a91e32229c8508e2f08ca027c1348e291ea222040194141821e37140078e21021202942a980010dee014401784590f8a210a087c0e7001e32ac657810f1b32014422c88b10acd043e0078e2104d2041e714877d00cf38dc02fd00f00b71dcc72240339bda067c700400f995a32c40078e2f0066366409d8e3d00be38c4382810f1bc2134472182bb00b6041c0668dc480b700cc6cc800f1c5e043c6f084d11c86017c7188cb1195a04ec71e803d08ca019c17282170462050402d84551c6d043e0198d991962003c7178cad027638f402f8e310e0a119415c9031019a20946e28841197e0bcc148800080bf00cc6cc8cb1001e38bc656813b1c7a193c25f81951c86000415d86ef05221a8402f8de12062208c41288b310821ae43df82f081bb1344721405f801e1304717403380a2003c71780331c7a017c2a890311c8613446f0405f805e208c4538f19043640dc0f2844700ab371401bccbf000100ce00790531c5d003e02f803701ba003c6cc844d08a238c471b81271b8a0a3c3e88e430aa2101441180011e3202dc36e8e44801f037422380370cfa00f430a8659085a12442878033021e38c42248e37201e21bc7228ded006a02f440b881b114e1fbc0e28de1020e371414780bb001e0152019c0370cb20374223803d085a143c0198e31089238dc0db900f10de38047228ded006a03ae0948054806700dc30a84910cfa017c1728217032a049c0008dc501d6087401986d7102e378445385510243131472140dd806e0b9410b84b11b320484718810f090606540938001055e03ac4c640379c7a069471e867d05ca085c118844708a6112c2278d991c6238dc0878037007a050481b8061102e378445381c4806f38f41728217046237140d2844708a6113c6cc8e37021e00dc255814101ba24bc84385e507b614ac769421b805e40a20d2c64f0cfa428442a412182421b6c71e412182423714850881708fa32fc000826f0ca207941488e29006a086c6f683210c5a3912090d0c31c8611f47a7867f0dba20f472241158e0a0482087c67d022a043c6e28de1051e00cc0e286d71046124478c861510fe38f202dc06705ca085c1188cad196204ec2328e3d013e193c4628273034a016c700462b8dde19ac22c862a90771dcc71448278efa38da40ec7771c6d200613487ff8efa38a2282c505192d14b6897913f0a5a1cd23fbc3df188d1fd632b86550f211fa6215842d094e127c28e85c68b2b171c26786190b29100e295890a87cf005c009819880470f9c0114215827e100a00cc5d90031025e10a809689f3160427c438587d60e120abc3d902ad023e0d0808e80b3112c02c478f8bce31a23b4c40d152d1d9e1e98a628ecb072c612472d8782235238dc90913091c561eb87148e070fdc46943f9872a0fe237ec3f713fd19b624484ef1139191630186e70f41190e301863f87a60fc431cc6fd1e8d10d62c390ce8843084c10a878507e20ee2155c3fb0771059632186390426083c15581651885102e205801f0f7624da205c01f12690ef6019866d1ec50eee27d837b8b221892145c3bd06f60eec49a828b077a0eec49a83d308160c721ddc7c706f70eec1de831d06f624cc1e987af12760fc4205c30908250eee18e86430c7e18e432283ba877b0c74321863f0c7219143e487cb077723ec490437b91f60c76473831d0f92237a18ec8e7063a1f1c472431d91ce1774339810d0f5e23ac52080b70e690b761bd830d07790a2e1f887c70f6224fa0e9c5850c4903ae3b28dbf05223702012c2e70815008e0b88434803f1f243df893c802300441f8801f004a008c475402580220fc4483401f804a007c46b40258c7e18e4108820f072e3082011c09901d5007e73387af120500662c58c748023108400c8213003e0854011802507a61fa41dc800300221abc79b80e2804b00940e990cd0ecd074e3b48926804b000c77881d301d60f4447683cd0516009420a83790776))) (q (q (ReplayFast.packedGroup 6 0x2402f8d988013002401a8e29006238f401c8e1b00f2170a01cc0351c5237b40188e3d1ea2207c803802d0cf620ac7004009806a38a401680091c4200c471e8ded0cde19c43358e2f1c36390c23082490cf6184c12982d31c2e380429b8d991cba3d440278129068605da01ac0091c4200c471e80610012388401c8035008637140338e1700f6027c6cc80510ffa00c471e864f0fc2401c78c88af00fa1a6c3808e30806b019c70b807b013e36646f68035005a01346e280b31c8a198c294842d08c211cc05140b380a237b405e8ecb103d01360338e17006238f404f8d99009a37b401a802d0cc614a4217842d09561184051c19f1c61027e00482691c4101ee0338e170012388403c82691b3101e622380311c7a08c4028845308b238bc718807b008612fc6e2807d102e229c03c823880fb00b46f680bd043a391405b800080f700b40048e21195a32c4368800100f60a2414b8dc50a5e12ac08b8633210e24bc2508525099e111203dc0311c7a37b401a823110fe205c4538239097e01e626082c680cf002412e8e2080c319c401cc2511c3500de82a809a805b38dc01887771c79002600480371c2e00c471e802d201e3914131883a805b00c400480371c2e098c0308e3c801300dc70b80091bc200c471e8ded195a32c46cc802d0072019c7178079088e116c7208e370a4a14742af40799b32386c0288e3d00fa1f7c45380ed01b9019e6cc80391c3600c471e8ded005a114c82b4039806e385c0188e3d04961de47144037801237840188e3d1bda00d4007864f1c3600dc6cc80790002197c01c88ab1e3240dc43f80bd1b8a0a2472280430966242c085816d1c6218ac72140399b3238f40338e2f02c600e471886ef0241019e6cc8e3d00ce134404f40799b32003c70d8e3d006a085c17286f903ca207c78c9007115600e47178067045e166c3358e011c8645a4798406788b21304718403988a6158201bc00f1c3638f401b8f19115600e400086f900f238bc03382571c5101e671e8cad1962119403d404d8ed6391201cc00f1c36193c6568cb10cbe065471883831c5e1a442b54037a06e21fc0f28dc5051200042599004801300c471e80371c2e193c01c804d1b32119423b8e2f1c6201640048382809b00e422380371c2e003c70d80311c7a37b401a804d1d9e35ec03c87e1200e37140008f19115e197c259890b10fe02f41448e4502da027e721866b0dde08ba01cc0371c2e003c70d80311c7a37b401a803900021be40f28f191156027c03c8d98813f00c471e8cad1962095c71480671c5e258c725805a80cf19bc117844f00cd01e60188e3d006e385c6f6803503ca207c80386f9001e386c767882b1e2a116c7008e2f0cf638da01cc0371c2e003c70d80311c7a37b401a8039057a390c34582b70c9e0b9432f8cbf1b8a028c81b828f077a207c24890070856004c01e8f131b3209ec415835b1c0100e601c8d99009a01e40008cbf1b8a03346bd87050dde114c7188e43097e38ba03cc6f903ca0a443f54039801e386c6568cb1007a01e46e280391c5e01ee4b18e4b1c8a095c41d40798c9e028c066828f077a1be42489015000100e60078e1b197e00040f288171ece0164718852f04ae198c04f40379bda00dc0168038806f00dc01ccd99006238f41318106806f00c471e86ab1c3600dc01c8e2f08c2092c030c7ff1c6d00e601b844706c21f7c7b3804d209500de1b087df1ece1aac70d8cad1962390478d80371c5e421402c8001095238c201bc1190c2500c66f68cad196201846f080371c4200c4717813b1b3200b401c8e1b001e385c08880711c02044c0ae4039996232b409d8d99005a01cc08f81110086385c6e2828f04b238a433c881906c100c601b8e2100c237846f680791c62049c23a8dc5006201ec70d80b31e3600e470b40b380f6386c0938dc50146124425480010c961fc440f824f043a385a03dc1271b8a11d433e800f1c2e1b6478d800109220a4c36b4079806e388403c825b1c36003c1338e1680f337b46cc802d089a415c70d809b02121f843148f1904b2093c7148f831c2d00de03d8ded00c200dc0598e311bc200b4026826b04c209547148e171c360c7c03c87e101d23c64700821f08da18a40cfce2f021311347d240b3824e09ac6e28e29006209b46cc826104aa385c18f80a4806f00dc03dc26d1b3100de71b80611bc237b403b804d005a09ac13082551c5206f470b831f014a38c422b807b00da1f847178f1908c6087c4a78651006e0472052ce1b1bc201340938dc500f21f843ef8f19114e086410f821d051218a4000823908ce0b1a036c04d00f61f7c7b38f3d04aa386a030cded014a01a4030806d00d638046cc8e2f1c3602cc70b8141021205761328e28821300b40ae819f1c6102960528e17021238dc23c8e410a523914132876f1c51067e41087d11c8504266588cad014a385c08881091c5d05061308e20822301242318e6b0b9204647204109814a385c1338d99049e386c6f6802d149902966f680a51c36095471081091c62049c2608dc5007238ba087c2591c5100e6147803504b636640298259007238a2084cded014a386c12a8e21006a1964084810f1c6e11e412d8d9904b238a418f81110a52109c21684910086371414782191036207c3f79007191904466f68e29063e366410b8e45067a) (ReplayFast.packedGroup 6 0xf4c2f3801082170e9477a41098bf613b434b41078d462f22008c0110c710406008863e81ff004432140fd8022191201fc011007d03c60088520811b004404640ef802205f2076c0110c3d03ae008865a81d3004437340dd80221682066c0110cc9032600886e48187004406440bb8022030a006c011001902e600882f48167004438a40ad80221fe2052c011185d028e0088a9081430044607409f8022060204dc0110201023e0088702810300445ff407f8022274a03ec01102b501ee00889a680f300444b0407780221bf2038c01101f901be00880fe80db00440a4406780222e6a031c01121f50186008910a80bf0044240405b80223d2202cc0110f2d015600881668073004432340278022009a016c3690f29007e40c80bc802b17fc880401180220a2c205828b00b20e5c01689050f4e241a008c28b003e0054109820f00aa237c0088039079e0ab42598bca80b3005420a40558816005400883cf02c901462ec90ca809b039c883401f8516007a01cc0150426083c8448010806f0f64398403587ae0b1200ac28b002a0c242054033816a24ac3fd403189de03444bd402d838e0f44210402b8b2231d200ac8e7063a1eec474400f8b0a3f9a004c02b1b32002471e800f04b6386a007c0091c7a00ac6cc826d04ce38840078e16801300c470b802b1b32005423b8e3108f638dc223802d1c5e19bc004803511523d9c81c80591c0237840198e1b0422094c01f8e21022a371201ac0311c2e00ac6cc801508ee38c423d8e37005a38bc0b188011c4100c600a802b1b3200240188e450a66050c0d1833501b202740b04031802a00ac6cc847b006d00b60158d99195a32c409d8465002a38f2015ccad196200b471e80311c2e00d4700802b1c5e01c4088402b801200b471e80311c2e09947148cad008e00d4700824f1c360144106812d10de38dc1078139195632c4657841908a200e46f08069007e00346e280a1015a00ac0408a251626134c3f087df0a6e14e43f688a71f360d0c1a38345033a04ac0fa8fd1203e124405c80bb078e09f41cc40398062385c0168e3d0012093c70d886f1c6e11440a0852711c100d6004802d1c7a21bc71b80311c2e099471480351c5e101c1278e1a806b00240168e3d10de00c470b82651c6e38a4231862d0eea3912018c009005a38f432c8047195a32c40188e2f08c610b429885230abe0024023802d1c7a32c40188e2f023e386c0078e2108c618b4722802f006a38c4052826b064238a201ac009008e00b471e8cb1006238bc08f8e1b001e388402884630c5a3914017886f1c6e115c03f87e11e32156c0754031801200b471e886f1c6e11440298431005e00c41138062806300e470d8211001200b471e886f1c6e11440298035092200bc023812d04b201bc7148027113600c405087e10fbe1f8c72287ed1e321fcc42f862d08ea38c40268de1021201b407784e50c5238841748f62809b084412a803f1c42164c6e24039801200b471e886f1c6e1144023858f1c62049c1468dc50002194414b8232806b00bc004802d1c7a196402385c9085638bc23a8e31006a05bc70d4035801200b471e886f1c6e011c2e48e2f0286391408780318ca600bc44d8321041100b60048015005a050c722803108e600da018c02d0062005434a8077001238c424380350a56407c70b402d805a386c01c8e3100aa00d60168e1b006238bc01a82bf1c4100e600a8447095612a46e2800100722b7c70b4039805a00e470d402d802a111c0048671009a016c3f087df1e323d9c016841b00be11cc22f84ab095238dc7178dc5000240e410e8e01011e385a02fc015005a124402d87e310be01342238e3100be385c12e8e210e0a139202fce3100b6401c4578671002a111c380822e805b005400481431c8a1dc471b852b08c211cc80f8e2f1c6200b470b405b917e0052026c015088e0024714804d0b86388470b806100be371415181a300b5018600487df114e41fc3b98e011c8a04b40a181a301b208d202fc051088e1ff202ac0391c2d013602682e50d2a01dc13c404d80720b9434a807704f500e601a8e21006238bc3378015088e092c714803901e2371201cce2f104e19bc00a8447001211cc2018e3100021bfc2f64035806238bc00a8447049235fc70b4031802a118440e4015801218b47228773001218b472280151c2e39042958036802b38a401a8e1b04ae366401782511c4200c40048cad19620054700804f1af60a5402a40158422011c09687e5034201bc1ad8199004e181400a848f1fa100560238f3b002a3d3201ace29001218b47228037001e38841348d9900620024023852b1e762764000803509562b7c6e24031801232b465880391c36003c71082691b32116c22984591c6e38bc71881af0a5600c479d8131093e129c2ca4039801232b465882571b32116c22984591c6e38bc718852b12c6184c2a484c1097e06fc79d40378ee238da01acd9900a219c401780090c5a39143268e310dee153a018c0470a5616e479d815f065a12ac25381e2805b19c40178108801300d471480311c7a016c01b80091c5e00d4714802d006238f46f6900f0a523664720845301361f5470b4037801238bc01680311c7a37b4223847b1b32014c01b4009806a38a401680311c7a11840048e171c8214a402d4009805a00d471480311c7a)) (q (ReplayFast.packedGroup 6 0x6dc5208a0f18ee17640eb871914e514160708dc309fb250405a894489cf1eec53544e5836e134a261c4e509862562272c85d0646130c269c7a7150d130e3dd8323950a0c8c3d78a8886472a1453684c312b506de35d85fd093a1e140e385df036e0c8c52084b90a95130e7028a1110ba28b41978f0f147512ce25887bf0f76296a258ca850f922972257c4af14be2a1c3e18a88895f12bc3d487b714b912be52d87ad15090e1e1e9838689531f1c5d3437787ee1e94450837688eb1c84392808e86931d0c3a38348804b0efc1f0802486b3215c1ac446d8f6211b221bc7b108e90ab61568bd70f310d6630583fd139e40b477981c90f0a0f4c21b87e701560d621c3c3091f01090618783f7070e2054033874704823caa253d0b5011d022607a808888171f2c20544a58f962a72250c7cb15d1119e32f821a86771ad45c440898112048a07fc0ff1e1e0f5a18cc7c714a1097e787818e838b1f2c55d418f8f960d5a07fc43907ae071407f818f08ce0c720c7c3b70c1a00ec0c787bd12b5063e1f8860303f6063c19d81c90f0a0f4c3f38f470f4202ac3a08319077103fe21c836707ae10e40e283c501fe17ac12f848f8f8e287212fc7c704bd123613e82e9079107160e284878f8e28e21dec7c70779071623e81c509071f1c4ef41c588720f5c23e86031cbe0c7407f81c50bd6120c637832f1372279c14a8213135a197c05f4483876e1f1c4ca44818f621f1c5d6447d88720f5c1b483c488eb1f1c557446d8f8e2cea233c5eb01fd11962798976810f021c09144638d621ad4516428186123b52116c06305760ac41578283050208b401c436586ca158a230c971016a26621b4c309045d0bbe02383688593140c164416d829a05b216dd01905dd084e1098a08841316f4104404180820b6a22fc7870a0911261ad88dc8057177c01540a587be029221dc3e107c62ac221cc7cb0f8e296a217c2e7145510963e38b0a880b21f458f40bf87b21c9c3c940b39e0602fc86985eb038e436c89f865d0d96123436f8405097a02cc07a90fe88431ec452f4419940e0d6a205c7c716dd02be76b83a7015e18ea177cfbf01d9013e02782ee876f0edc203c7c70f6227ea202c78915f10e665f98e570731082e105869e805b1e0c86d85eb00590f5e3d883d688071f1c3d887bd17850f5e3e38a86805b00b415d43c58f8e1ef454243bd8f622c42109c3f104250ede1db8be306250ede181831280db01b40de42df8f0a0b7a1ccc2bb05610e0e301897286d34054316879881af180406b43659f5e15921a4c22506910d8e2ab8de286271f2c189435b8f960d6a1b0c6e10e890d6e3e387bd17110d5e3d887c717150cf619e913f21b61d1435f806686930a0c01c431f81d21a72164c3dd0b5a14243ca831f113100f601e90148397072c1644347807a011c0da43458912135483080ea85571e1413f82aa8413180c104433d8bd60f6c03f86e10fee0aec06e820c866b3f645908719163506ae2d681aa865b01bc285855f18a50c861058038815f16bc057417f8a123faa06ac18902fd031606280d4863f1b0c398417f82fe009a18ec7bd0f8e27e2189c7c713910bd63e38a0e85e71f1c56542f18f8e1ec45dc42dba276088c3fb42d3a27e076c86d42c7a256189215fc01d08890af6246805a81ab035401341358e2204d215dc6c30d7e00e215cc3dd070e0c3c40a89150e4e1c8c04742a38f8e2dfa14ec7c70f962dfa14ac30d06fa0d5a146c3630e262e3a145c3cf06062f9a0b5c58d02d509ce1cd8924826f0f6c1b2409f818e3c2204dc0c50b5a027c04d813684df16ac48d42698f0e3cb2133c51d192d098e7068b9884bb276417042598b9e1c7c1e24251a10e3cec7fc424f8aee165c70e42498f7a092211cc23917761f045dc42498f8e2eda11cc7b50f562eda11ac3fd0f0607241e984370b8a02ac83c833e836f3acc2ef81c70f0a17f424e86bb1482198425c81b71e22171a117c3f11e15089e4f6822f044e1eec3e489ef00b22712119c3dd019908be4f887af13d9089e4f587c713d9087e2ff83ef07a60a7421c866883031a743a28180843b0374076856281fb180c1cd83a10f46452c07e421b8c06140c2f187830f222264392839b074203f435487a28433198c21342138dbe03f2108c5e300b61e42107c4ef20f50836284831283031e143d18883073601542e386a51131035e2c185e10301031e06380d7004d082e32b86550fed04467ba851881f703ec08842098e9208244b9403f8c0a0cec1f78f03225e00fc0fd4209898e15b20fac5eb0201052e285818f02964232080c6070201078e1f78078838b178c08041bf87fa305a0dbc6190bbe424c0e38785093a12e428f41a587d62f1a0cfc1130f9e1e420ccc99d0d3d06568959130830312242ba81cd039606040c4844321ad0606212802682fb07fc01141778852109c0098c4c82df109c61d86630f21059e0b38ef282db051404f41678d9e44c20b2c3a9074203320b1c3fb0199057e38e83b682bb0c3c1c4883e82b713c40e941498bba188a0a1c3df019905062ed880a82770fdc066412b8a2e167c28d412989da3bf2090c5dd0f31047e0a280c2822b177408988990f220e6c1ec86630ea61292089c4a91875044630484890bd201bc08883ab074607ec0068ed28223071c27385c6821f0f7c257401187e2) (ReplayFast.packedGroup 6 0x2ce3618076812711245c38f0f170e047c5c38b8315ce1ad4584812b01662a6c2ea8093078e442441a87db03b204e4433882d112221345a0813d16fa068c5ba8e9302a62c745b28589072a3b4209ec733151a057a095cae717062c2417486b507ee060c08b8e5f15722a6c0498b7d07d20f1c19785f52212181c03b8925105a1e84369883711221cdc7eb81e9214e2dd432f80a2823f236c55c40b396823c0c89790d1029e02c409c8b75163a2c5438e83c1061a42bc8844033927200cc3e48bbf016603b646d8acc8167434c5558bbf03fe181c0598b59027a2ed41b081d3041a2ec2059d0d315562efc0ff8e5f02562ed2044c3dd055902162b481ab01da2262020c6851e261a7c27980888067013c3e48bbf1e1e2bdc58782e711b62b341f18041155607fc275837f00662d62020c8db159a17ac8978ee321a204e459b8bb10e3a01045ac82dd108a213439980b317690106781912f023e17ac7718041010a20e20a9c4e1092d051e0a38153004d084e407834e822f17ac77190d105a5021607a80850bd63b8c02083f7022e0e3c11f860f048629c41908276841b0a5459b83d503ae1e7c103c74101d20aec20b41d78dbe01fc07580e90419074e1ee821b0d7e02b20d1c6010b06178c281821b08ce14d411b86cb057a1b7c44141738b063952031c74903160e3c41f8373062a08fc031874907ee0f74182838f073220fc11f8317045905862c4846482bf2dd443e8b1c827b008c1a98bb110fa2cda095c3dd177e01dc319863507aa02b459b8087176100ce4c38f0f00ee1f2457b843b161e0b9c01984eb0d5e0e0405f8b3681272b9c05a8a9a811f11d43cc4003800609a404740878a0215cc0af4065975e2f3c599404f85960194007804e80a317e43c185dd02921414334404f92b2013c3dd895a809f01644ae87af12b100a610a90f51d25003e165800f005223ec14340298f5e003e02880650596075c1b388fb09ea3ea402790eb10ba095c5378a87151229dc50985d30d621c641e58a93119623344458877001e033c2be817303a204aa007cfa90bf214dc2238585087a003c7d685ad1f7e406409e8feb06ca1cac77d8e7500523a8a027c4f51f5223ec0278a6b150e2a140db8f0f18ee08ca027c8fb034623ec36684f51f520a6c02783ed1e1e0a04191404f91f6118c27a8fa90bf20c2415b86bb03a6084c5208207082a189406785af073a0f346e4855509c20584397808721ba135c6fa8e091d6203cc013822b0126001c0278db0856f118c5448a2f147a0ba42e98a77145e28f4509871904fa214214dcfa90bbe367c0079086850f1e9c542425789ea0c1c77c80f905f6095c091405180a20b2c47d81fd8f4e1ebc542405180ca0b2c028885d150e23ec3dd8a8880a301941b381d70596019447d805114d6068e3dd8a6c80a32b0c0d180510f762a1a028c05111f63c3c0fe823384661eec53942338ba61c6411987bb145628e435b827d14ca0f2452182e5050d08ce50185d3141e2804231848c83fb1eec63b41a391f62a145088a7b151228b450f8463016a0f1c24e86bb1e1e17d4369873700a228ec53a83e905d24424416883711223f5c0f490a682e715f4576849a82cf1bcc07b875917de40d46f140658596075c032817314b6059c2618a5b07fa08cc0fe417382e61394261817383ae0b2c032816707fa0ecc0d1416782ce25640b984c28477406428641738536059c11d895902e607f63dd8a5c82e717f43c285df07b63b4c0fe81c70e6a44c489f852d09e2436c2cc86c30d7e0cf416488b701d205cc2b6429b82ce068e3e4895882cf43ac0b383691439059e3dd829a80cb0b2c032816706a2068c15b894c86a30b2c03281670f16236c25742b78f86059e0b384e71509059e14d895b0f92059c2588a5e85371f2447d8a5c81c7038c08e406580ca068c3dd806483471efc52d406583ae0b2c03281a312b612c411d83df128e058c4ae41a38596075c47d8a5d143e07fc5618a1080cb019453688fb12a101961a8895b00ca25343db895880cb08ec78185df07be24740548021225e451c15b830b085e0a6c52f913f0e6a44c409d81a3114a436c11b847f00c90a6e3c185df038e25644ae89450bfa13fc13e86b5225e04e478180b105362574418913f0a5a1cd4445871712a615bc2e68514885f12cc2178a5a89670bac1748a2089631e6c26184d286d3296c0ff8a0e86bf0f64066435191f612c2043c0f5010d0b2e4ab8ad90a1621744ab8351150629fc1af850b1db20b2a1a8cf0f0597255c5148a7f146e0ba413e8a690d6a142c2598a0d03820f1c05a9109105a234441b836714360fa41b48a830f021b542fb84cd05961e74118873706a20ca41c28a4e86d329fc3dd8369150112ce2858ad903ea3d02191ca2f1512291c5098a6514ed08be1cf82851239075e25989570966075c28b8a6914fe147c506832314520c1c117851a86470c8c28d451f8966075c28b8a7f03ea146e3d78a828a2f12cc285ca590f9229fa259c1d70966139c47d80590f5e2572282c4bb0a9912ce0eb84b309cf23ec4ac44e58f662a1a269c7b314b50af63c182bd1e5d130e3e487af14bd12ce0eb88fb0f9225320ebc1d71e810c8e1978f0f146d075e259832309ce12cc26186cd03ae0c8a16bc72f05ad075e3dd8a2b0d6e075c272850483af134c27a8a2b0d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x431a019c4ef1dba00cc08e407f80061122039c01700260672032c0ab0265016e023842a804b1a1c01c400f8b6616ec04788828007009402d800f00060094183888f0651016e06986c500b5018e09790be809b0e743ad402580c6013401283b51705018e026802506522e0a02dc5e70e1d013602683b50652013604480650006024c012806316822c2402680031572016c36986d5170e181c08f848909de13645be84d501ce17d40b8873d086207c402a881116ea1f6420d85450af22d9202dc0251572018c5a08ae7161201340328003130e02641f282e922662a6c1e3811f16fa016c073811a80b713bc1ec807300b62dd2039c5e7151a224c303848909de20bc26c811d00fe02c4889833880c701340328003130e0574077404d804a285403980650006024c0128a15004a2c2455c8ae7163a01940018081163a2d0418683e904fa44cc54d83c703821e0c30384ef162a01345be80d716ea04fc2e8871d00c62114424885b10f2169c28c404d861a0fa42fa8171220e1cf439980e7109e214c7ef87d7112a0132040ce5f00ca00945be83f7000644cc54d8607091213bc0608b7501aa03d409580f509de122430385e70f061b7c26880810742171c22f850701760d12060c0b3016205ea051c3c72235028611a8ef28127236c0784089930e01ce060800280cb2964012c7c901461f240498ba9018225543e4809317522bdc587808900ca2d640769133155607fc13e83e1077e0dfc0128869101e084c46180e701d62ed2032c7c901262ea42f38065159a068c3e48065159a060c53f406592aa1f2453f87c915ee2c3c13e8089077e024c5d485e722662aac0ff806507b2055c1c48bb10ba201cc401882d03aa04e485b8899042e04f2039c7c900ca05745da85f507120c3c1ec8093175244cc55581ff07ee2bdc587827d01120f84407807303d501963e4809317522c3c0448af722662aac0ff83e1077e2cdc41987c901262ea457b8b0f011244cc5558b371cbe2ed42fa81ff07ee09f41f0886910d6203c166880503da039c5e7816901420192039c1ed01ce05a403941a387ea03dc30481f7091213bc26c8191031a3f7c05d82db0e1d05ee27785e720c201da078c1c90bce1e0c24483b301ee18242778ad30de641ec1cd85c702f64064078850c81971224065415f842a1f74031413d8d5e0a62095c7a509aa1d1c20d84448197072c30084ef0cda3f7c16d84430195047e30185e70f06122427780eb039603d405d8cbd20c21af40eb831e81d7180c2f38783091213bc83d8fdf0396183c22180bb20c203ac074850912260b7a08dc1f110263f5a077c3d9061e0fe404c838907ee03544af80f3004e051c46c40d589de02641c7811d01de0284039405b8f1e181c2f3907b0c1e1b8406e80eb00b62fb422f40c18c0e03e406040a18912181c27784d70c1e0e3c303848907420e741fb85e706da0dc4309841d01410196435880510d220dc407860709de41ec3078081161a019413e85f512ce181c24483f70bce1e0c3b280dd01020ddc1d783171dc902062f380dd0101032e05d8cbc81031e3c23a84a680e713bc303848907ee179c3c1907b09ae03743b2837306e201cc18b80bb09de418404040c18dc6083a051c7b3177d024e20084910005023e06e87a081130bac1738af680ab2a347a181f0809b169c2a34041a1a6045a001c00317521f245b6403381ea009a001c0030f36261a001c4490066013c0498b870006434c54d85d500aa04ac46d8ab90c0e2d048698a9b07ba0c1404c804106f20e5458e83c3061a013406080b1011e2dd42f187990e4a1c8402d80eb0f4a0e9c211808904ca092c4228693109a1104065404d861a434c54d83790256236c55c804d0162023c0518b74809b0c14157811b044a039c074910716f9010604c830505fa013458e822105c61c9c020404d81320c1409588db15720bf43038b4121a62a6c1ee83c3061a0df402680c10162023c5ba85e30f321c5c02d80d50e4a39740208173042e2df4193911f0e6503562f1837d061a09e4138829f01122114341884d02e6032e3998b7c81830c1430382b1167e1ab2026cb4106fa0c341e18099060a0bf458488db15720fa439b804d04620b447d78355023606cc42780b102723202026c37d061a0c1446d8ab904f209c434082250d3e03a42798b7d009a048a02ac033009e024c02a8b8680c70f0c5ef40558d860bf40018305013201541ca82210081015604c83050d7e1abc46d8ab90c0e2d048698a9b0baa0f7458e8b15061a018c05880cb01820aa40478b750bc6015408f8b7d01aa404a08fc30d0bea05c439e91070e66039c42788530246218444a84dd09e612645b285a50af2150a020c27b008209c202ac0550d1e1a0413a408f8786306438e880c80c70c3418280990d861afc46d8ab90c0e046c59f80e7220e2df4074879e8007000c357812b0482000c3578b1d07ba04ac0478b7521a62a6c08f8063016202cc5be408f8bc6023a059cc1921ea0852031c3830dc2018a001c3f7000602cc00582b881671afc1204003a1a62a6c1ee8b1d016602c4001813d17063064404880710ee222c0a9821516ca2df4279843d03160824636806280070fdc1ee86bf0d860a9c150800281670f74059811e827b2dd42f1879908ea04ae14185a2823f181c1fb8305167e0ac415783490f49) (ReplayFast.packedGroup 6 0xc6c194402d805a0b3c032402d8096019401687af171100b68688f0321b60c6c11190bd182244fc3cd811714c2017c016883907fd01c63d789c88097012c0388091010a003c1678bc0810b3c242f49093028a078429b81c70f06021404dc00f13ed02461e883f1183901c64e5800f009617a429b81c70f060f7c0388b8721a2364c8978145001e2e1c042c4890bf613b42e3823b056501c60ca8064809701c40258071063601ec03ed12f028a451c89f85eb03c241ac45288870ecd01ee007832880e3272c03290db0d5e0c6c8688f03225e02c409c806f16f62dcc5c5802b0a0217345b5857102a61214374406fa1a244fc86d865d0bd6071c2fe913114c212f439880a51ea612e42374065801e271a025c00f13fa06dc4fa404996761f0c59e404180e23c343718040801f003c03240418096042a007c06f0092010400780ab22520212007c041079a003c16a807a8083003c02080a0801f003c037c041080d019e037814502da019c00d80c480df04dc03c83a507b6077404d8ed280cf18240a6814502da01bc057400f801e01960208312801f0c6c020800f00920f4c1db8064801f0fc431383f10092003c1e9878500ce01f404885eb227e436c7698f03025e0ee43538ac1014d0246020860d0f8e037203ec3d3008218346c881f50075019e024804100ce07d463740678092010408085e300ce089c72f80410f8e01de4f382951371019e02087c7010e279a024c31d00830104733847c8083063c3e5804100ee1f1c05d825f0091010621c807d0082019c03b82a31cbe1e143e384a50e0e0a5406b811880fb010430691330891019e03b82a30c1a112489987c7094a3b841d880ee808301dc1518e5f0c06183422484390762019c02087c7094a1c1c14a81190bc6140c233858301fa1e5439080f30301019e03384390c1a1124100804100f9018e1ff806280ef183403b809101f63b6420140bb8f962c7a048cf0f00ef01dc05f83d680ef01dc0488387017e0f12048c0bf012202ec05f8077023e14dc1e2835905ea123c18c820106a502fe73380778f8e1f2c52d87cb0f8e183407d81471686047c54e80c106b601dc3198635017e2c7c04381190cbe084205fc389061e0f6405f8727113d051e060835b028e2aec46188110fb205c42f7873d214e0d4c20281188183047c0a587cd0f72081410180c111b62aba0a5c11f0296080403e414b80ce051e30688db01f504f639c873d168d04ce09f82a51d25047e08f813d03ea04cc1eb413d887204ce08f812ba266010208fc3c51cce0d6a08dc77f0e3e16a208cc7c716ed03be0e78201018100b61ed802c8097012c07740dd81ba27ca07fc5f3227103ee0c78986801f0e84007409186360242024c31b009103ce10e889881e30724196402d838e00b2077c3ad051903b6239819e81d711cc3f440dd92fe08044b640d581aa30341498cb481ab398417b8e7e81a301cc0d9408d86022162019c6b7067500c6162839f06ea05140ef80d108e23b74019808d0061034e23089e281970c341be815e81832a2c1028aba81570c6c1f887e707260ccc0488ed91285024e11e8276810b10e418d82ff0109024603d808507ae10e41f8848f04020f1419982f4810b012403d843907ae0fc41e683c510fa2f1424787c714a2008c53940678f8e0712024c049015601ec03382f30402021404882f3040202141c9814f0fce10da042ca791416024c0fa82f080cf02ac0248067076e0c1c447808481271f0453d40858f8e29e2033c09301560124033808514f2289c3da832f0f8229f450581f514f5024688e83f10471021689482f080cf02ac02482490952179c08082f0809302ac024849101fe399c2038491225203fa024c0670156021488e83f1090244741f88403072644741d58048810b120c048840680930f3402440678156032c03d80d300ce21f4201406781a603fc27784890c020f3430684030f06179c06091210f2a072c07a80f30d821af43918067004e11044cd841f01ba317c2ce8085070a064a069c60101fe00441e240cb8156101c07f80918c06004418e4049891205e42f380c101ea03cc0138147012201240d981bd066e0ebc2a6403193b200c2055c09300f60a743e381c506261f2c1f4818f0c1a112443e8b770b9615ec0558a9d0402034c07f840b06c203543fd80cb094103562f88803100a203c45181ef03da185c073816909be05845b340d38c1a112408f818e81970f540eb82070d39030630087830bce03ac06540ab829e00d407f40938126121c0559129077902ae3e5842481271f1c57d407b8126236c03d40a18f8e26b203dc0a1018201ec14587cb01550286060807b0f96269406980a1135e1f044d640d38f6226c2060c07b01771f1c52140ab8f8e2c7a049c07b08d9022630483d1065603ec3a6407b81120ff41d9807b01120ff488e831280fb1f1c54e407b8112236c04481bf01121f2c1db860b07fa0c2c17689cf00f601f420c8c3701c2370427e8a5480fb0bb4185860d00fa30dc127887d089101ee81682ed06160ff43c281c901fe046403d8a57186e38742ac914080f7182c1fe8785039203fc0a58159091217a403d85c70aba0cfa044c0890f96288c1ab408f8e7a26f2044c0890f961082044c3ef182d01960e4878507fa039419f8ef300ca40b2036c58300d9020618683e50fae)) (q (ReplayFast.packedGroup 6 0x26a006c3ef07660324006803f00c7018c052400d86ce089c00a809f1826242406c80e907a20224304871b001a077206cc367044e005406c804e81d3027c1b38227002a0fbc1e883e70656424413781fa813f0fbc8718367044e00540c68191013e013a006c3ef0e9a00340fd40ad896e171a007c103001e2ad40568b3901d2014458f40e9815a2ce452180e9152a04ac01040e9801e2ad40818a43015a2ce42ee80e9166a161c11440e9839e290c29b8065135902b605689ac817f2b4c03240ad801e2ad43d388db1675003e05f8a95001e290c0ff8b1f1cce26b202fc5030bba1e0c2fc81650436119c2e386a501fa03a4056846f0d1205ca007c9ad001e017c58f400f801e040c4d68139167623ec3d38b388273040c27a85fd00b229040c38b390bb21b342bf82d71661003e09c800f167104e608188fb1359003e4d6885d0f4e2cea001c00f0005013e007804e826f003c49c4133801e26da097c00f13e5047e0078bbc8233003c4ee4117801e2d2a088c00f13c9043e0078acc8217003c4be4103801e2cda080c00f150503ee007899281ef003c55040f3801e25aa077c00f12ad039e0078ba881bb003c5ce40d7801e2efa063c00f178103160078b9e8183003c4ea40bf801e2cdc2ef90cb135901460e4821f1936014433a40b18f7e2722057c58b203d02a63df87c9155901d603a8070812701544e5407d8bf21bcc07b83630c4501560078b85012601545c0858714b90156007807d170a14dc02a8abd010717fc27a81670c4501565c4800f01262e1452e858d010601541c482cf00fa30fa02ac00f00aa2e142fd807d16d2024c52e86990b1a2de42b78b45151a225c431818716e2138422e4055801e024c5c28a5d0b1a2de427a843101522d1402a80e71bc63f8a054c00f14ba020c1c48b850bf6024c2c6807d030e30fa041c00f01262e1452e858d01062a7c5bc85011642032c05987af168a02c45c6800f01262e142c68b7901062a7c2e885fb0ade061c2358b71167e04cc57540a19e76011c12e4093801e433c5c2407d80fa2972045c5fd030d020e0078ac3170901fe32a8dee80fb003c1dd8b8480f3003c03f406f8f662aba032c7c9009201943df8bb680cb003c02487bf177a1efc03287b300922ab403788db178501be56781ff010e42745d940658f92017e02487bf1671012600788fb000501062fc85870cd100ae255908680430054113802b001e0ca4010402b8bf2177c8554021809600762ef8015215a089a00ac01d002a2e5c010801d226a01e40524021829e007600a806f0042007402081b700561e9c3dd8b3a80572ce43d78b3c803b0074167806e803b0084015801d00ca017c024806f0bbe14dc0e3878307be43448978f03021e24740a2892f015217ec2e389d10a1a136c31b870d0106048202fc0650042031200ec021003a017c062404980921eb4038405f804202fa015c02b00dd0086037801500420f441f68eb3082206bc81940278ed63ae2010c06f0bbe14dc013805f02a216340aa81f309c6189431085b51fca12ac3318043125e0084215819d08ee06d202fc02700ca01bc00a810300ea017c03840758f7e02ba02fcf03227e436c5308223225e051489f8f0300be045c16380c70b223eec41e81ad0125017e89f90db0cba44bc0a29147039e017c17c808b047a308413a8379114a0684105862508d201d4073807d0f5e1ecc3b49127157501f603e912701422afa03ec40d0f922d1a013c0270f4e1eec3df80651715009e00a806f004e0194038c0710f5e1ecc5c4407180e22e32013c3f30bbe071c1ef90d1225e451c89f90db028a1974398831704d209fc142822f004e0b1c7dd824480833acc0a2814d07da0784339810d1f8a3afc0ed88a5058d007603780150a6e071c1ed805f026e0aac00e804080df005402583d11dfd019678780148097003c02589c6802b019489a801500de06dc03e87a7136101f60378065226a00544d782cf00f901be03780c0818b2c8c3d78b1e8183019489a8015134a02fe3d989b080df01bc3df806f00ca005489a87bb163d01be032913500de0054053cb210f922ce2052c00f13e901e600787bf138d019600a8079017e005401680a50f7e44a40324079801e01e2052c00f002a01e6016814f13e9019e007897d004626da016c00f1355005600a87bf005a0054052807900ce032427180c080cf00b40528f07019214dc00a8079027a1d3c033831b0f16143c397871f0192029c1768e86814f0324185407987fa01e40a680431ff10296031801480e31f245e1406780ce00b200ac071014e00b4062801522560292062c071005a019c08b80a480e300b405380c91396281c03889cc814f003c01689f5140e27dc05387b3138d029e8a381e2805b00b43df80a6811f1ce404740c18f4e2dea05fc00f0f4e27da05dc5cf0e3e124c0888258815f1eec3d38b8a81571acc3588ae4814f029c01680ab036e1e9c3dd89fa815700b43dd89c8814f00b4031c00f0f7627ca016c02d00c602963e489f88123003c4cf4063805a018c04840a18f922b42031c7b3225e0f7c6c9878308020c6c0e380a1227e436c037806281430f7c09d87c913f50246016804b801e1f244f9402d805a0b3c048402d809600b404880a107a226044fc89a3038636444dd872d1262265a050c31b00f902460168085801e) (ReplayFast.packedGroup 6 0x39dc02c807d052a036203ec0590076012c067807d019603665c887bb172500b6062803f018200ec025802d019e087c271807d019602c45c840c581ba033c0628b2901d2449406c40e9964e037455980cf018200fc01680231cee2c9206ec0c107de087c88e8b2901b31eec59540c5834a44a401640c18182000c09080dc80fb089c03e8b948077031401d89d6818b2b0c018803b818a1eec01d80dc818b2b0c06280b100ee06dc4df40c5958601dc06282c1028503163d78ac313b502c63d78ba480ef1f2405887b300ee276a058cba101621ecc08f9131174502c627a811e814b13b40748cbd01b2122a04dc2cf009d009e04d876d0eae009a04dc09b1d921d8475b409b8ebe1ddc760409194ce024405280cf01350296062821f21c1026e016912521c1024607e8ba2809743bc54c80f700962a9402c80b080971eec551403f809600fc5a7404b936a23ec08b403f8f762d3201dc003018100b63a7800904c61ce439e8b50802300343dd802d009600ec07980a5006200fc30180110232026c04880fa8137012c5fb803e80cf01ec025402d8096089c01d80f9013600b4031887d02220694033409b844e018c01d80f90216012c1e9835302663644077403b81f2065c01d80310f5e026c1f8911d00f504863dd803081f303e4025411f8f9200c207cc0f9072201ea07cc3ef017e0b640524091865e3c3c048408580ae229c081403181f20214007803101f301e4006408d89ea0fb41808413073e105407c853d011900d63dd803482371774001410f8bb6122416140af8f0602ba081c677149503fe37a86eb1b7103c62ec857481cf00343e487af1399035e3e4800c817f1eec00640bb8f5e0032058caa70f5e2a8a057c78500e9022e0578f1a8113133c4e8408391f601d2040c663024101c63dd802080df16bc2db405f80ca0cd2018c3b5001900860278083004201c45d5402181ce01bc0068b6f0062003c89a805f00422e9c2c387350101020e073806f001a2dbc018800f00e22eac2ee81570042020a038c06f0f7e2dba037c03100de003a018c31b00622dbc733800c8063039c00680711552177c018808386822e9a040c7b3175901c60e780e700ca161c3df90671755017e5b78b5300e2003c02f824d017e003202fc7bf1756039c2718ac90f660d4c5d6805f174d01c65b7887d0f7e2eaa037c00d01ce44a45d687a711f62eaa010c02111f6008404188fb010201bc0588089006205f429b806500e2111c04587bf16b60e2461f408191f60202058c071088e14dc2cc85fd2206013a038c08900e2283c037807114e607fc0be808714a2003c1fb835f016101c603780890a6e019401883bb172205f45a683f706be2e82037c0bb11b601bc20087bf11f601c205dc06f0f7e23ec56740b18f7e2a12044c1cf006101be001810f023e236c01ac7a701ad00c601084f5006200848988089001e00d403740898a6e0c6c0448065141d022601891330256013a018c0210f7e2a1455680890f662f0c3308591016200c45d540b189220942044caad0b1a445201ad135006a013a041c40100e902063df8bb28043000c09b400d811201dc4fd812f004225fc00689f90a6e087c0404077801a27e4010897f025e281c4b683fd06be003c044807713ce032c0414089844e2564010897f025e00344fc85dd0f06161c0c281f9068e03c2041c9b91e0e2562040c7b3139101de03b812f001a27e42ee8021045225fa03bc12f0b1a2562006c0b112b200844bf83ef001a4474007400d825e00844bf8f0713721704113800d12da032c27189e6804304bc4ac802100ee25640978021010602044fc80bb0bb617644ef808913cd020607f822712b2008489283d32116040c4ca808115822682040c021025e01644fd878112b244944dc873f0106070c1be80808207008449889588177175c07f82270bea2564097808303861e9c4fd85fd0c4215bc2c689e7027e1404059811b01760b3c4ef40ff92b204bc2fc85870c42020c09785d90042256402089f913ce176c4ef808994ca24c44ca407792da06dc00a89fb044e01040814021939204a4044822713922564041831b03ce04bc010896d1ede1efc4fc8e5f00be01da044c12f0bfa27244ac808303ce00544b68f6f0f7e021c4fc89e70bba132a041c12f001e03fc04189c9027226e404489f9021a1ca44f38023044e01044ac4139810627240d2800e8107020c094c7b313f503fe00781e7025e04e404189fb025e272407f810d020503fe4e4812f01fe17e404189fb12b2161c33481038f4e27e207fc08313f6089c38b800f034a422c04489f90e52279c07f8893111225642b98501001e04bc89a896d0ba21442044c0830f4e27ea041c00f03ce04bc09480830206051c4e486bb034a02220a3c12f027310040a34083801e256489489c9010604bc0078959225227241f1913512da04a42ee83d902c6226439487230276279c4dc802306fe089c2c3814b132a0bb4275813882970d8415d4129801e04a4097800f027a020a0a3cf6f226a256209ec5dd0ccd04e621f89de8207040c094c9c922522562081c12f0802256489a83b11edd020e3df89f880fb040c03e80828207000c87840fd8f92443a03ec4f500fa1892074ca8f05c1036606d9035025103263198af4813f1d54339811901f61ad409740898e16407201fc12f0f5e))) (q (q (ReplayFast.packedGroup 6 0x40c0878043085a18dc3198191857e14320c7c04f031b04f409c8176831711ec2d840798cfe12fc23f8185098a01e20c3c1350192421a0c2c67f0335060e2e380d58746035202dc67f0c6609ac13681bd0212016a0c0c137023704d408d417d8e5e26a41a54129825a04a204ac09d012a04e40408153085105ee0e682b482f304e4040417391c601d201ac035130500c685480308043008401840fb81f600c20b8d09b0061007600e803080ef01dc018403f807e00c2033c067006101e603c803081e303c4018410f821e00c2046c08d00610146028803080df01bc0184083810600c20b6d0ad00610286050803082b7056c0184149829200c20b5c1b7006105a63348030822b04540184109821200c20a0c1410061006600c803082cf08a4018416589f200c20b1c34d0061058663a803082bf3acc018410d821a00c20aeccb30061056689a803082af19cc01841559b3e00c2030c0610061054e562803082a341ac018414f8e6a00c20a6c7670061052e7aa803080b3016401841478bf200c20a1c619006104fe2c08030827b1634018413b8b1600c209cc587006104de2fd8030826b176401841338b2200c2097c5fd006104b62788030825713b4018411d8c4600c208dc6210061044630e803081b7186c01840c98bb600c2052c49f1e5d0126018848909da176c2fd8049014a036c60480c91805040e170803081ab0eac06a8c1d015d03563c1878501a903f67f180308083010400840f59cd6004c84b404584e209e4022913c8083010400640e38cb238ca008c01101ae270405d89e300b202fc4f040df81ae027c4c540dd8cb2066204fc09f0022016405d8998816b27844b780b5132d034604886cd0001032e24f80471fa22bca055c02f09d20792045c00d0f76022a038c00d01161ac4038408b8116003204fc0bf132d026600687bb13d1022e3e4809280cb01945d9406981522a72032c7bf16ed01560608f351d6901262ed810305c209740648013088a042200dc117003500862c8858d187d006e01890cf006213d4018804f0b22006c02a84ad0bfa0e3c04c802100ee022c0d9836b04ed0086018816b1e75006e024811b009e006c08580310b0e16342c8830900ca03f4184826b072a008404f80ca80cb0e54032405f80be01a406e80e91b6501a66d680c51d35017e6da8eb501be3a7200dc031009e02ac18280990256017c27d85911da206ec0968073033a006c034911501c5017e095804f0062017c561809900620c24182804909ea17ec0688111088a1a34237807481a3004c07a811c80bf02ac02780310256026402f858d01a1017e095804f013200c405581bb00c604b40ce80690066366a010c06506120c14366805f0e5e008476240378c7a18cc11b8036823b04740888c6481a310a479d80d08257013c21a8030825300c42c386248197073c032800f16862dfc0658b768157236c02ac0310612020a019c4f500610086184830500aa02ac57486b300660082090d0870b62049208fc5df0061026e04d803081ab07f4080402381aa037c01141018136040200ac015044d046e5618030823336dc75680d91d3d045e167803082231a24268844518ba0472085d0cf0061040e6048cbc819b1a2462840258e160092014c0291382103c00840298206089c06683df07b20f744b289a50052262a066c5cd0022040c11385010ae6000c066813b07fa26cc4ba8a8d11262224288410380221774856894c80071c5c38e8719134a000c04940fd953e1eec54e40fb89e20dea072c3cf1b21023e81680e5067e3bcc0478fa681f31fd471940f7813e003203dc07b12f103ce31280308013115c00440ef8af20022074c4530011037e228800881bb113c00440d9889a0022067c44b0011031e2198008818b116c00440c188b20022058c4550011027e34c800881231abc04f407788f201da02bc0570205023e2ae8134800704f4001408786be000a040c43f006101f632c805a806f226401b879080f725a40ff89c2806b25c40ff89cc806300d4018407989e2378c63a4077809e163479a40678bb60abc27b84b480c706f4027404b836a013a020c4e1001100fe80a80810855000e00180108077046c2ee8010800b001478d8e41093e2bc201ac01100f201ec01a83f10502004201ac011000600d43d780c6805b023c11340238662008c6e382911ba5008e14782931ca5004603180110bd6019c77180ee8013002403b90f900ee0024774802d16d617f42ee8023019e10243678622804701dc0048ee90046021c2c68a52804701dc0048b61004601f458c402380ee00240208b5f1dd217740168b6b0076012c09e872306be0f641fd83f707fa2264583803f156e008c5b18b67065e052c571408780ee0024774802d0e6a2daa03ec077001200b45b5803b00960a54043803f1cbe2d8a020c07700123ba4016840f16d500b603b912d0013030404d80c1005a2b1402085870b82033c03e803f01220e4c89480b1123e002439d90e08163105406f82611179024601685c1019e03042c38041158a1cbc2898e350ef60e5c713407d87d60e346c881a503160e7439781bb06da096c45e402d805a449403e80910162413203ec0c1005a3c1c067838d082a44946c88343018a0c6c73b86bb0e5e144c63d8e271c5a1de471d8255048e3862016c0c5018200ec025803f005a) (ReplayFast.packedGroup 6 0x36c099813d002a044c44c8074800b04f40028007026603da003c007001604cc0224007826600540578017027a04e46a38007003604dc009401b8266005c0c68007822e3a5c09981390036089c063813d1b5e39048438c3b084e001c6ea80030c920a5c0148eaf121a0d0c3178e6d06ba045c09e8133084e04e40148eaf121a006c61d80031c82001c8438dd5052e36bc74b8227018e19241a1862f1cda0dac51981b2805304f4099811704323ab400d8e970272089c2a08e0703521d74746401b9d2e04cc09e801b1cf6005c6d7812500a6390402a80070156000a013c13d002a0074006802700f61f243dd8029012500b600a8075022e00ec0b74027802a00b40064017802e009a016c7af006900ae071818511c5009e0a880c9013a04d42d84017827a005a00ac02f072e399c0138133027a005409783f12252037488b872f13520f3c015812b0d9a1d5476287791d2100ae08e80c900821b343aa8eb0802b00b40728037005a00bc1cb8e67002a010c0138133027a017c20a805b04a601240154037805e399c00a8043004e04cc09e805f006e012401b802700be04cc016802f072e399c02787550006069c023403781ca00b60178e67002a010c0138133027a017c016874f126201243668755000100be1cb8e670086009c099813d00be043402b87230f0600ec02883d308220ea4017810d02ae197420a8303006d00be0828137005e03f201bc03b0f0604dc08b86cb006e1a9408381910b8d015e1cb810d02ae19740138415027a12f418181170d95011608b8040802b009c02f811f002a05640af81550fa6051400d8033035a06bc061812300d60112021c3ed004e04f40218ebf223a045c0a640239c7638b407480228087045c046802702663afc3668755000606c45ec40278086433402f802702160e5c09b808102d2015c5048c2d02e244a488b86df04da243409a83cf0d9202440be4057826e05a4040804300be042c866874f005a0c0c068404380be042c11390cd002a449402b808100860c0c36680e10122375c05a87a701a5015e892805f0216089c0b8912901ca04d4064872f13521b34048806c808703bc02b804280b70fac1b7839d1b21009e07d805f0102016c0a88135030e086421380a1037a0e34486802680b7018c86680f3025a016c0cd406d80863af2033c12d01c5018e828846901e5017e04a8397027206f40bc805f02523cea02fc1390376062406a8147026a140c0bd806c80bb04f40c04057826a0582018c03b0062226202ac90b027632fa027ca1706221d2a026c1c9011d00c61cd9140803f007c3bc876f0231005e08b818a802703240c9817513b200c400b80130111011e20a8253008d012e09587ce808f013460540438ae6026200fc01f00863a240608e8a808703a406c8e8c8063128c61d402b8d9a1d5400140239b2e1dac6ca401f9b4e36940678da8801704f409980330036002a002c03300360014005c11702410016099809a800700140018f3515e6010c0814003826a000c07e4005800600140058dad1b62033c6da400b8016030406c8e9c80173aac0748e98800700140058033003e008c02f814301b60154004804b02561f3c0278139027a00ac21384290c6e005c28681830972003400180e90dd63a82001c01d027a00c46ec8ec503a226a44b480a900420e4c001400981aa036c0a18a33008e14ac255849f01d6060c31b8009026204e428640559c5603a471c404b9bf203a46f94023804604ac0274023826e0154011811b1e69008e02a8005003e049c019800b0192127c0cd818300b616fc02581bd04ca008c15780de80ab04ac03b401f800a007c02e849f00aa017c0938d8b1b6636b401980e304d6099402b8da300ce367414780de80bb001400f805f1b6636b40198f3501c6015e00081650a76089a02ac005003e017c095807d00c5012e065807c803f04ac027812b01b6050c5fa800b02da04f400f8db50852109c02580170c6e12e4772401f8066007c071826b00021d8c6d5404b806603fc006402f89763b9200fcda3001a1bc40c28db88013011c09888c9189100160058005003e00240408489026e032413384cf032500260028009003f359c32c80b8801300140058009096e02b400f80f102ba3cd475a804b00ba3b1200fc00b015a3c6c26084bf0c2605dc07a802f00ad002609b801f000a002c04280b101e23cd47558009031e0152058c00b02ee03d409a8eab0b8e002428e8eb480af398c6f38ec31ce63b146fc80571db602f2042c5af031e052a00fc005001636d45fa8659003e109c2158135002639ac2ba813f096e052a00fc65917ea002c081810f008610b428e8080800b002c0028bf5003e36cc0588db1010a36ec09580ad843204dc25b8f2e809704ac25b8a3501e23cec0254085803e1dc46d9402f826e12dc7e8401f831e007c2a48bf50016043a00fcbf5001606543098da117ea002c78d8a3302ee36746c781350a52147409b855f1b76171c6c680bd098e205c0428db8800b0304062819702163a9c00286131cde130409584bf1bca013c78d8ebb002a3984264882310523c64017900710fe184414480e11bad001606280c1032e3a9c6ad800b028e001409a8503015900160a3800b000a39840158dd7098204ac0508de5043237dc308801f1d79065e08b818e832b064c28e810e8327)) (q (ReplayFast.packedGroup 4 0x1e1475c8d551d6e19044868c39026a0444052800500061b1c0388eb480030014001812f00560504003879f00fe01c40004007800605040038005044e0074320890d0d0200e436380970e163af400c812d003620540888ea9026a003a00bc12f0ef61dbc3bc8ff708d6004c00b8f0f0136000c002801d044e007c0108111026a032439780071d6e3aa403f8ebd001f1bec24a800f00ca02cc034402180ce3adc3318fcc803f00140018ff70076018418582ed1cfa0584071401780263fdc3a183f70ef61dbc3bc8087061e026c0018005002e3c3c00d8379186a205200dc30b05da39f43768e80802f017404d4013802a026a005c08301cd002600a8a44800f001c0198010800f000c07940058216000e001803b01fa04ac001803b027a03b2001c003035204cc00a80af002e04f409c800501b6050c003807500560134720842900e63fdc235827720ba3f4a003c12b000b000c03780070352005c099813d026e045c26a818500420012003c003026604e400a80cd146a05ca002c72f003d000e099813d0006061482881091e69000e0028003026604f409c812b02ed000e0038005002e04cc09e80151c82044c001800b022a012c011876b0f1a328c70980091bd606cc1928395014d002e099813d0059001e00280330286009c81681fb0736) (q (ReplayFast.packedGroup 3 0x308c4168bfb182e0022003cbf70007001400389cd0026000c04d4013800a022a007c005017d002e00280ba800f035c002c005013500060008153000d000e001814e800f001c04d8003029e1de43b7877b0136000c3b18001000e002c3a0815b005630d475b400b828e1e7c75c8ec10056195c005817f0e55002e0b180790061001e00580070f5e0054080400780160de4705800c8003004c00580130136005c3bd876f0ec61de41bc8f0f000604bc0008163000e1e7c01880791d71001e001803b02ce190448680071d6e1c2c012875104e61a3444c810902c20bbc01f803d0371001e01d816101f100060008003025e) (ReplayFast.packedGroup 2 0x2c09b80050002000c00789fd021a055c0b480b702910006001800717d60014001800702d6016400687bb000a045c07086cd0eaa02d4000838b1ba1001e002800302d601641f8811700220034003809f0eaa1b340708f0f001e25bc4d189bb016a07041e380a304fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31269 : (runProg 6 (evenMask 217) (s31269,get4 s31269 0) p31269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h34 h60 h64 h80 h84 h98 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z781,(R Z4906 u12 12),Z781,Z781⟩,⟨Z1606,Z6024,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7305 u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3689,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1076 93),(R Z5049 u12 12),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1862,Z6258,Z1862,Z1862⟩,⟨(R u113 Z2603 113),Z7670,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4102 u12 12),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1235,Z5526,Z1235,Z1235⟩,⟨(R u45 Z2084 45),Z6470,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 Z2857 64)⟩,⟨⟨Z543,(R Z4782 u8 8),Z543,Z543⟩,⟨(R u60 Z1426 60),Z5741,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2269,Z6684,Z2269,Z2269⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z920 84),(R Z4955 u12 12),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u98 Z1753 98),Z6082,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7432 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z1131,Z5152,Z1131,Z1131⟩,⟨Z1954,(R Z6324 u80 80),Z1954,Z1954⟩,⟨(R u49 Z2682 49),Z7787,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4319,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1322,Z5606,Z1322,Z1322⟩,⟨(R u98 Z2170 98),Z6520,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z2978⟩,⟨⟨Z594,(R (R Z4822 u8 8) u120 120),Z594,Z594⟩,⟨(R u93 Z1487 93),(R Z5784 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z6813,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z971 84),(R Z4981 u12 12),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z1808 103),Z6136,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2515 113),(R Z7481 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z276,Z3861,Z276,Z276⟩,⟨Z1161,Z5272,Z1161,Z1161⟩,⟨(R u103 Z2010 103),Z6374,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2777,Z7830,Z2777,Z2777⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4733 u8 8) u12 12),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1359,Z5658,Z1359,Z1359⟩,⟨Z2209,Z6596,Z2209,Z2209⟩,Z3037⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4850 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5868,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),(R Z6934 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1028 84),(R Z5016 u12 12),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u98 Z1846 98),Z6188,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2555 113),Z7547,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z297,(R Z4010 u8 8),Z297,Z297⟩,⟨Z1198,Z5443,Z1198,Z1198⟩,⟨Z2042,Z6428,Z2042,Z2042⟩,(R u103 Z2830 103)⟩,⟨⟨Z508,(R Z4753 u8 8),Z508,Z508⟩,⟨Z1400,Z5710,Z1400,Z1400⟩,⟨Z2235,Z6644,Z2235,Z2235⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨(R Z720 u80 80),(R Z4874 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5984,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),(R Z7080 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3455,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z802 u8 8) u12 12),(R Z4911 u12 12),(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u64 Z1626 64),Z6038,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7372,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z174,Z3708,Z174,Z174⟩,⟨Z1095,(R Z5056 u12 12),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6270,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2613 113),Z7697,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z382,Z4134,Z382,Z382⟩,⟨(R u84 Z1244 84),Z5537,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2121 109),Z6480,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2893⟩,⟨⟨Z547,(R Z4801 u8 8),Z547,Z547⟩,⟨Z1442,(R Z5748 u120 120),Z1442,Z1442⟩,⟨Z2277,Z6704,Z2277,Z2277⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨(R u84 Z924 84),(R Z4961 u12 12),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6090,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2490 49),(R Z7442 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z5161 u120 120),Z1140,Z1140⟩,⟨(R u98 Z1962 98),(R Z6334 u80 80),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2719 113),Z7800,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4362,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R Z5613 u120 120),Z1330,Z1330⟩,⟨(R u98 Z2176 98),Z6572,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z2991⟩,⟨⟨Z601,(R Z4831 u8 8),Z601,Z601⟩,⟨(R u93 Z1491 93),(R Z5807 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z6833,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3569,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z1016 84),(R Z4991 u12 12),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1823,Z6146,Z1823,Z1823⟩,⟨Z2522,Z7503,Z2522,Z2522⟩⟩,⟨⟨Z284,Z3875,Z284,Z284⟩,⟨Z1169,(R Z5281 u120 120),Z1169,Z1169⟩,⟨(R u103 Z2016 103),Z6390,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2782 u120 120),Z7840,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z489,(R (R Z4738 u8 8) u12 12),Z489,Z489⟩,⟨Z1368,Z5666,Z1368,Z1368⟩,⟨Z2217,Z6608,Z2217,Z2217⟩,Z3044⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4855 u8 8) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z5939,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z6951,Z2329,Z2329⟩,(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1032 84),(R Z5024 u12 12),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1850,Z6210,Z1850,Z1850⟩,⟨Z2575,Z7581,Z2575,Z2575⟩⟩,⟨⟨Z314,(R Z4042 u8 8),Z314,Z314⟩,⟨Z1205,(R Z5460 u120 120),Z1205,Z1205⟩,⟨(R Z2056 u8 8),Z6438,(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z2844⟩,⟨⟨Z512,(R Z4761 u8 8),Z512,Z512⟩,⟨Z1404,Z5715,Z1404,Z1404⟩,⟨Z2239,Z6658,Z2239,Z2239⟩,(R u60 Z3062 60)⟩,⟨⟨Z729,(R Z4887 u8 8),Z729,Z729⟩,⟨(R u29 Z1567 29),Z5996,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z7165,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4919 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6058,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2453,(R Z7403 u80 80),Z2453,Z2453⟩⟩,⟨⟨Z178,Z3716,Z178,Z178⟩,⟨Z1108,(R Z5098 u120 120),Z1108,Z1108⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z7724,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z389,Z4182,Z389,Z389⟩,⟨(R u93 Z1286 93),(R Z5583 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u34 34),Z6488,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u113 Z2933 113)⟩,⟨⟨Z555,(R Z4806 u8 8),Z555,Z555⟩,⟨(R u84 Z1450 84),(R Z5770 u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2286,Z6766,Z2286,Z2286⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3530,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R Z4967 u12 12),Z936,Z936⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨(R u49 Z2505 49),(R Z7466 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨Z1145,(R Z5231 u120 120),Z1145,Z1145⟩,⟨(R u98 Z1968 98),(R Z6344 u80 80),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2748,Z7809,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),Z4514,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R Z5634 u120 120),Z1348,Z1348⟩,⟨(R u98 Z2180 98),Z6580,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R Z2996 u124 124)⟩,⟨⟨Z611,(R Z4837 u8 8),Z611,Z611⟩,⟨(R u93 Z1495 93),(R Z5843 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6858,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1020 84),(R (R Z4998 u12 12) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1827,Z6156,Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z7531,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z288,Z3880,Z288,Z288⟩,⟨Z1180,(R Z5309 u120 120),Z1180,Z1180⟩,⟨(R u103 Z2022 103),Z6408,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2786 u120 120)⟩,⟨⟨Z498,(R (R Z4742 u8 8) u12 12),Z498,Z498⟩,⟨Z1375,Z5671,Z1375,Z1375⟩,⟨Z2221,Z6620,Z2221,Z2221⟩,(R Z3049 u124 124)⟩,⟨⟨Z682,(R Z4861 u8 8),Z682,Z682⟩,⟨(R u93 Z1529 93),Z5964,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),Z6987,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1036 84),(R Z5036 u12 12),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1854,Z6220,Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z7616,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4062 u12 12),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1223 u20 20),(R Z5469 u120 120),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2061 103),Z6450,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u64 Z2849 64)⟩,⟨⟨Z531,(R Z4767 u8 8),Z531,Z531⟩,⟨Z1409,Z5723,Z1409,Z1409⟩,⟨Z2244,Z6668,Z2244,Z2244⟩,(R u60 Z3066 60)⟩,⟨⟨Z750,(R Z4893 u8 8),Z750,Z750⟩,⟨(R u93 Z1583 93),Z6008,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z7224,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),(R Z4927 u12 12),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6074,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2466,(R Z7420 u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u84 Z184 84),Z3722,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1117,Z5138,Z1117,Z1117⟩,⟨Z1948,(R Z6300 u80 80),Z1948,Z1948⟩,⟨(R u60 Z2645 60),Z7771,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z398,Z4313,Z398,Z398⟩,⟨Z1304,Z5598,Z1304,Z1304⟩,⟨(R Z2161 u34 34),Z6510,(R Z2161 u34 34),(R Z2161 u34 34)⟩,(R u60 Z2958 60)⟩,⟨⟨Z562,(R Z4812 u8 8),Z562,Z562⟩,⟨(R u29 Z1483 29),Z5778,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2292 u124 124),(R Z6791 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z959 u20 20),(R (R Z4975 u12 12) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,Z6118,Z1789,Z1789⟩,⟨(R u113 Z2510 113),(R Z7474 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3821,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1154,Z5263,Z1154,Z1154⟩,⟨(R u103 Z2006 103),Z6366,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2756,Z7821,Z2756,Z2756⟩⟩,⟨⟨Z459,(R Z4694 u120 120),Z459,Z459⟩,⟨Z1355,(R Z5648 u120 120),Z1355,Z1355⟩,⟨Z2191,Z6588,Z2191,Z2191⟩,(R u60 Z3005 60)⟩,⟨⟨Z615,(R (R Z4845 u8 8) u120 120),Z615,Z615⟩,⟨(R u93 Z1499 93),(R Z5859 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6874,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3586,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1024 84),(R Z5007 u12 12),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1837,Z6164,Z1837,Z1837⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7541,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z293,(R Z3990 u8 8),Z293,Z293⟩,⟨Z1190,Z5438,Z1190,Z1190⟩,⟨(R u103 Z2027 103),Z6420,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z2810 u39 39)⟩,⟨⟨Z502,(R (R (R Z4747 u8 8) u12 12) u120 120),Z502,Z502⟩,⟨Z1389,(R Z5698 u120 120),Z1389,Z1389⟩,⟨Z2225,Z6634,Z2225,Z2225⟩,(R u60 Z3054 60)⟩,⟨⟨Z696,(R Z4866 u8 8),Z696,Z696⟩,⟨(R u93 Z1533 93),Z5974,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),Z7022,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3333⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3672,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1040 84),(R (R Z5043 u12 12) u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u98 Z1858 98),Z6244,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2589 49),Z7655,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4081 u12 12),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u84 Z1228 84),Z5512,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2071,Z6462,Z2071,Z2071⟩,Z2853⟩,⟨⟨(R Z537 u12 12),(R Z4777 u8 8),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1413,Z5736,Z1413,Z1413⟩,⟨(R u60 Z2250 60),Z6680,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨(R Z772 u80 80),(R (R Z4899 u8 8) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z6016,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z7278,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,(R Z4907 u12 12),Z787,Z787⟩,⟨Z1623,Z6030,Z1623,Z1623⟩,⟨(R u109 Z2420 109),Z7312,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3691,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1077 93),(R Z5050 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,Z6260,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z7679,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4106 u12 12) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1238 84),Z5530,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2110 109),Z6472,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u64 Z2858 64)⟩,⟨⟨Z544,(R Z4783 u8 8),Z544,Z544⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5743 u120 120),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2272,Z6692,Z2272,Z2272⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z921 84),(R Z4956 u12 12),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u98 Z1754 98),Z6083,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7437 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,(R Z5153 u120 120),Z1133,Z1133⟩,⟨(R u98 Z1956 98),(R Z6326 u80 80),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2708 113),Z7788,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4330,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1323,Z5607,Z1323,Z1323⟩,⟨(R u98 Z2171 98),Z6524,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z2979⟩,⟨⟨Z595,(R Z4824 u8 8),Z595,Z595⟩,⟨(R u93 Z1488 93),(R Z5785 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2304 45),Z6824,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3550,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z972 84),(R (R Z4987 u12 12) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u103 Z1809 103),Z6138,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2517 113),(R Z7484 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨Z1165,(R Z5273 u120 120),Z1165,Z1165⟩,⟨(R u103 Z2012 103),Z6378,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2778,Z7833,Z2778,Z2778⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4734 u8 8) u12 12),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1360,(R Z5659 u120 120),Z1360,Z1360⟩,⟨Z2212,Z6602,Z2212,Z2212⟩,Z3038⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4852 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R Z5871 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),(R Z6941 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1029 84),(R (R Z5017 u12 12) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u98 Z1847 98),Z6192,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7552,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z298,(R Z4011 u8 8),Z298,Z298⟩,⟨Z1200,Z5454,Z1200,Z1200⟩,⟨(R (R Z2052 u8 8) u39 39),Z6430,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u103 Z2833 103)⟩,⟨⟨Z509,(R Z4755 u8 8),Z509,Z509⟩,⟨Z1401,Z5711,Z1401,Z1401⟩,⟨Z2236,Z6648,Z2236,Z2236⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨(R Z721 u80 80),(R Z4875 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z5986,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z7087,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4915 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1627,Z6046,Z1627,Z1627⟩,⟨(R u109 Z2424 109),Z7390,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3710,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1096,(R Z5069 u120 120),Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z6272,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),Z7699,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z383,Z4138,Z383,Z383⟩,⟨(R Z1251 u120 120),(R Z5538 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2122 109),Z6482,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z548,(R Z4802 u8 8),Z548,Z548⟩,⟨(R u84 Z1444 84),(R Z5749 u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2279,Z6726,Z2279,Z2279⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z925 84),(R (R Z4962 u12 12) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6092,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2491 49),(R Z7456 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R Z5183 u120 120),Z1142,Z1142⟩,⟨(R u98 Z1963 98),(R Z6341 u80 80),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2720 113),Z7803,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z429,Z4382,Z429,Z429⟩,⟨Z1343,Z5615,Z1343,Z1343⟩,⟨(R u98 Z2177 98),Z6574,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R Z2993 u124 124)⟩,⟨⟨Z605,(R Z4833 u8 8),Z605,Z605⟩,⟨(R u93 Z1492 93),(R Z5812 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6834,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨(R u84 Z1017 84),(R Z4992 u12 12),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,Z6148,Z1824,Z1824⟩,⟨(R u49 Z2523 49),Z7504,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨Z1170,(R Z5299 u120 120),Z1170,Z1170⟩,⟨(R u103 Z2019 103),Z6394,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2783 u120 120),Z7844,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z491,(R (R Z4739 u8 8) u12 12),Z491,Z491⟩,⟨Z1369,Z5667,Z1369,Z1369⟩,⟨Z2218,Z6610,Z2218,Z2218⟩,(R Z3046 u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4857 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z5954,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z6952,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1033 84),(R (R Z5025 u12 12) u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1851,Z6212,Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z7586,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4046 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1210,Z5462,Z1210,Z1210⟩,⟨(R u103 Z2057 103),Z6440,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u64 Z2845 64)⟩,⟨⟨Z524,(R Z4763 u8 8),Z524,Z524⟩,⟨Z1406,Z5716,Z1406,Z1406⟩,⟨Z2240,Z6660,Z2240,Z2240⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z745,(R Z4889 u8 8),Z745,Z745⟩,⟨(R u93 Z1580 93),Z5998,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),(R Z7196 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4920 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6066,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u64 Z2454 64),(R Z7405 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3718,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1111,(R Z5111 u120 120),Z1111,Z1111⟩,⟨Z1934,Z6288,Z1934,Z1934⟩,⟨Z2626,Z7725,Z2626,Z2626⟩⟩,⟨⟨Z391,Z4198,Z391,Z391⟩,⟨(R u93 Z1287 93),Z5588,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u34 34),Z6500,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u113 Z2934 113)⟩,⟨⟨Z559,(R Z4808 u8 8),Z559,Z559⟩,⟨Z1451,Z5772,Z1451,Z1451⟩,⟨(R Z2289 u124 124),Z6770,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z953,(R Z4968 u12 12),Z953,Z953⟩,⟨Z1773,Z6108,Z1773,Z1773⟩,⟨(R u113 Z2506 113),(R Z7468 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z255,Z3811,Z255,Z255⟩,⟨Z1146,Z5237,Z1146,Z1146⟩,⟨(R u98 Z1969 98),Z6350,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2749,Z7810,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,Z5638,Z1349,Z1349⟩,⟨(R u98 Z2182 98),Z6582,(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z2997⟩,⟨⟨(R Z612 u80 80),(R Z4838 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5848 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z6864,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1021 84),(R Z5002 u12 12),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1828,Z6158,Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z7534,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨Z1181,Z5418,Z1181,Z1181⟩,⟨(R u103 Z2023 103),Z6414,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2787⟩,⟨⟨Z499,(R (R Z4744 u8 8) u12 12),Z499,Z499⟩,⟨Z1380,(R Z5676 u120 120),Z1380,Z1380⟩,⟨Z2222,Z6624,Z2222,Z2222⟩,(R Z3050 u124 124)⟩,⟨⟨Z684,(R Z4862 u8 8),Z684,Z684⟩,⟨(R u93 Z1530 93),Z5966,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),Z7004,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1037 84),(R (R Z5038 u12 12) u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 Z1855 98),Z6224,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u49 Z2586 49),Z7618,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4066 u12 12),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5474,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2063 103),Z6452,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z2850⟩,⟨⟨(R Z533 u12 12),(R Z4770 u8 8),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1410,Z5724,Z1410,Z1410⟩,⟨(R u60 Z2245 60),Z6674,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z3067 60)⟩,⟨⟨Z767,(R (R Z4894 u8 8) u120 120),Z767,Z767⟩,⟨(R u93 Z1590 93),Z6010,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),Z7260,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z905 u20 20),(R Z4932 u12 12),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u98 Z1749 98),Z6076,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2472,(R Z7421 u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u84 Z186 84),Z3725,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1119,Z5143,Z1119,Z1119⟩,⟨(R Z1949 u34 34),(R Z6302 u80 80),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2651 u20 20),Z7777,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z400 u80 80),Z4314,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1307,Z5601,Z1307,Z1307⟩,⟨(R Z2162 u34 34),Z6512,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u60 Z2959 60)⟩,⟨⟨Z563,(R Z4815 u8 8),Z563,Z563⟩,⟨(R u93 Z1484 93),(R Z5779 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u124 124),Z6798,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z960 u20 20),(R Z4977 u12 12),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1791 u39 39),Z6122,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2511 113),(R Z7476 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3823,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1155,(R Z5264 u120 120),Z1155,Z1155⟩,⟨(R u103 Z2007 103),Z6368,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2757,Z7823,Z2757,Z2757⟩⟩,⟨⟨Z465,Z4706,Z465,Z465⟩,⟨Z1356,(R Z5649 u120 120),Z1356,Z1356⟩,⟨Z2197,Z6590,Z2197,Z2197⟩,(R u60 Z3006 60)⟩,⟨⟨(R Z616 u80 80),(R Z4847 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1500,Z5862,Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z6875,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1025 84),(R (R Z5008 u12 12) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1838,Z6178,Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z7542,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z294,(R Z3991 u8 8),Z294,Z294⟩,⟨Z1193,(R Z5439 u120 120),Z1193,Z1193⟩,⟨(R u103 Z2029 103),Z6422,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z2811 u39 39)⟩,⟨⟨Z504,(R (R Z4749 u8 8) u12 12),Z504,Z504⟩,⟨Z1394,(R Z5703 u120 120),Z1394,Z1394⟩,⟨Z2230,Z6636,Z2230,Z2230⟩,(R u60 Z3055 60)⟩,⟨⟨Z714,(R Z4867 u8 8),Z714,Z714⟩,⟨(R u93 Z1534 93),Z5978,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),Z7028,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3674,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 Z1041 84),(R Z5045 u12 12),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u98 Z1859 98),Z6246,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2590 49),Z7661,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4082 u12 12),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1229,(R Z5517 u120 120),Z1229,Z1229⟩,⟨Z2074,Z6464,Z2074,Z2074⟩,(R u64 Z2854 64)⟩,⟨⟨Z539,(R Z4778 u8 8),Z539,Z539⟩,⟨Z1414,Z5737,Z1414,Z1414⟩,⟨(R u60 Z2254 60),Z6681,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R Z773 u80 80),(R (R Z4900 u8 8) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1594 93),Z6018,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7280,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z793,(R Z4908 u12 12),Z793,Z793⟩,⟨(R u64 Z1624 64),Z6034,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2421 109),Z7323,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z172,Z3694,Z172,Z172⟩,⟨(R u93 Z1082 93),(R (R Z5052 u12 12) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z6262,Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z7680,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z347,(R Z4114 u12 12),Z347,Z347⟩,⟨(R u84 Z1239 84),Z5531,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2115 109),Z6474,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2859⟩,⟨⟨Z545,(R Z4799 u8 8),Z545,Z545⟩,⟨Z1440,Z5745,Z1440,Z1440⟩,⟨Z2273,Z6694,Z2273,Z2273⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z922 84),(R Z4957 u12 12),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u98 Z1756 98),Z6086,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7438 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1134,Z5155,Z1134,Z1134⟩,⟨(R u98 Z1957 98),(R Z6328 u80 80),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2713 113),Z7789,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4334,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1327,Z5610,Z1327,Z1327⟩,⟨(R u98 Z2173 98),Z6528,(R u98 Z2173 98),(R u98 Z2173 98)⟩,Z2989⟩,⟨⟨Z599,(R Z4827 u8 8),Z599,Z599⟩,⟨(R u93 Z1489 93),Z5788,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),Z6830,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,(R Z4989 u12 12),Z979,Z979⟩,⟨(R Z1815 u97 97),Z6140,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2519 113),(R Z7486 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3868,Z281,Z281⟩,⟨Z1166,Z5275,Z1166,Z1166⟩,⟨(R u103 Z2013 103),Z6382,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2780,Z7834,Z2780,Z2780⟩⟩,⟨⟨Z486,(R (R Z4736 u8 8) u12 12),Z486,Z486⟩,⟨Z1362,Z5661,Z1362,Z1362⟩,⟨Z2214,Z6604,Z2214,Z2214⟩,Z3042⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4853 u8 8),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1507 29),Z5907,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),(R Z6944 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1030 84),(R Z5019 u12 12),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u98 Z1848 98),Z6198,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2557 113),Z7558,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z299,(R Z4030 u8 8),Z299,Z299⟩,⟨Z1201,Z5455,Z1201,Z1201⟩,⟨(R (R Z2053 u8 8) u39 39),Z6434,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R Z2835 u120 120)⟩,⟨⟨Z510,(R Z4757 u8 8),Z510,Z510⟩,⟨Z1402,Z5712,Z1402,Z1402⟩,⟨Z2237,Z6654,Z2237,Z2237⟩,(R u60 Z3060 60)⟩,⟨⟨Z722,(R Z4884 u8 8),Z722,Z722⟩,⟨(R u29 Z1564 29),Z5988,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),Z7153,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4916 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1653 u80 80),Z6050,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,Z7395,Z2435,Z2435⟩⟩,⟨⟨Z176,Z3713,Z176,Z176⟩,⟨Z1101,Z5092,Z1101,Z1101⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6274,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2615 113),Z7706,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z385,Z4170,Z385,Z385⟩,⟨(R u29 Z1255 29),Z5567,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2133 u97 97),Z6484,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2927 113)⟩,⟨⟨Z550,(R Z4803 u8 8),Z550,Z550⟩,⟨Z1445,Z5752,Z1445,Z1445⟩,⟨Z2281,Z6743,Z2281,Z2281⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z4964 u12 12),Z928,Z928⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6094,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2495 49),(R Z7458 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,(R Z5188 u120 120),Z1143,Z1143⟩,⟨Z1966,(R Z6342 u80 80),Z1966,Z1966⟩,⟨Z2731,Z7805,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4385,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R Z5621 u120 120),Z1345,Z1345⟩,⟨Z2178,Z6576,Z2178,Z2178⟩,(R Z2994 u124 124)⟩,⟨⟨Z606,(R (R Z4834 u8 8) u120 120),Z606,Z606⟩,⟨(R u93 Z1493 93),(R Z5813 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6851,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1018 84),(R Z4996 u12 12),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1825,Z6150,Z1825,Z1825⟩,⟨(R u49 Z2524 49),Z7505,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z286,Z3877,Z286,Z286⟩,⟨Z1172,(R Z5303 u120 120),Z1172,Z1172⟩,⟨(R u103 Z2020 103),Z6402,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2784 u120 120),Z7846,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z496,(R (R Z4740 u8 8) u12 12),Z496,Z496⟩,⟨Z1370,(R Z5668 u120 120),Z1370,Z1370⟩,⟨Z2219,Z6614,Z2219,Z2219⟩,(R Z3047 u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4858 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5958,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6973,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1034 84),(R Z5027 u12 12),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1852,Z6214,Z1852,Z1852⟩,⟨(R u49 Z2577 49),Z7606,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4050 u12 12),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1216,Z5464,Z1216,Z1216⟩,⟨(R u103 Z2058 103),Z6442,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2846⟩,⟨⟨Z525,(R (R Z4764 u8 8) u120 120),Z525,Z525⟩,⟨Z1407,Z5720,Z1407,Z1407⟩,⟨Z2241,Z6662,Z2241,Z2241⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨Z747,(R (R Z4890 u8 8) u120 120),Z747,Z747⟩,⟨(R u93 Z1581 93),Z6002,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,(R Z7200 u80 80),Z2382,Z2382⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4922 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6068,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u64 Z2455 64),(R Z7408 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u84 Z181 84),Z3719,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1112,(R Z5123 u120 120),Z1112,Z1112⟩,⟨Z1940,(R Z6294 u80 80),Z1940,Z1940⟩,⟨Z2628,Z7730,Z2628,Z2628⟩⟩,⟨⟨Z392,Z4214,Z392,Z392⟩,⟨(R u93 Z1292 93),Z5593,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,Z6504,Z2159,Z2159⟩,Z2942⟩,⟨⟨Z560,(R (R Z4809 u8 8) u120 120),Z560,Z560⟩,⟨(R u84 Z1453 84),(R Z5775 u120 120),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2290,(R Z6787 u80 80),Z2290,Z2290⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z957 u20 20),(R Z4969 u12 12),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1787 u39 39),(R Z6110 u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2507 113),(R Z7471 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3813,Z267,Z267⟩,⟨Z1147,(R Z5243 u120 120),Z1147,Z1147⟩,⟨Z1974,Z6354,Z1974,Z1974⟩,⟨Z2750,Z7818,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),(R Z4538 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,(R Z5639 u120 120),Z1353,Z1353⟩,⟨Z2185,Z6584,Z2185,Z2185⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z613 u80 80),(R Z4839 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5853 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6869,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3581,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1022 84),(R Z5003 u12 12),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1835,Z6160,Z1835,Z1835⟩,⟨(R u113 Z2549 113),Z7539,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z3886,Z290,Z290⟩,⟨Z1184,Z5420,Z1184,Z1184⟩,⟨(R u103 Z2024 103),Z6416,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2796⟩,⟨⟨Z500,(R (R Z4745 u8 8) u12 12),Z500,Z500⟩,⟨Z1382,(R Z5694 u120 120),Z1382,Z1382⟩,⟨Z2223,Z6630,Z2223,Z2223⟩,Z3051⟩,⟨⟨Z694,(R Z4863 u8 8),Z694,Z694⟩,⟨(R u93 Z1531 93),Z5968,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),Z7010,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3320⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,⟨(R u84 Z1038 84),(R Z5040 u12 12),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u98 Z1856 98),Z6238,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2587 49),Z7624,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4070 u12 12),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5477 u120 120),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2065 103),Z6458,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u64 Z2851 64)⟩,⟨⟨(R Z534 u12 12),(R Z4773 u8 8),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1411,Z5733,Z1411,Z1411⟩,⟨Z2247,Z6676,Z2247,Z2247⟩,(R u60 Z3068 60)⟩,⟨⟨Z768,(R Z4896 u8 8),Z768,Z768⟩,⟨(R u93 Z1591 93),Z6012,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),Z7267,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z906 u20 20),(R (R Z4933 u12 12) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u98 Z1750 98),Z6078,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2482 u128 128),(R Z7427 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u84 Z187 84),Z3729,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1125,(R Z5144 u120 120),Z1125,Z1125⟩,⟨(R Z1950 u34 34),(R Z6314 u80 80),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u84 Z2664 84),Z7782,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z401 u80 80),Z4315,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1315,Z5603,Z1315,Z1315⟩,⟨(R u98 Z2164 98),Z6514,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u60 Z2962 60)⟩,⟨⟨Z564,(R Z4816 u8 8),Z564,Z564⟩,⟨(R u93 Z1485 93),Z5781,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2294 u124 124),Z6801,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3237⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3545,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z968 84),(R Z4978 u12 12),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1796 103),Z6128,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2512 113),(R Z7477 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3830,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1158,Z5266,Z1158,Z1158⟩,⟨(R u103 Z2008 103),Z6370,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2768,Z7824,Z2768,Z2768⟩⟩,⟨⟨Z466,(R Z4714 u120 120),Z466,Z466⟩,⟨Z1357,Z5652,Z1357,Z1357⟩,⟨Z2198,Z6592,Z2198,Z2198⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z617 u80 80),(R Z4848 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5864 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6876,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1026 84),(R Z5010 u12 12),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1839 u34 34),Z6182,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2553 113),Z7543,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z295,(R Z3994 u8 8),Z295,Z295⟩,⟨Z1195,Z5441,Z1195,Z1195⟩,⟨Z2030,Z6424,Z2030,Z2030⟩,(R Z2812 u39 39)⟩,⟨⟨Z506,(R (R Z4750 u8 8) u12 12),Z506,Z506⟩,⟨Z1395,(R Z5704 u120 120),Z1395,Z1395⟩,⟨Z2231,Z6638,Z2231,Z2231⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z718 u80 80),(R Z4871 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),Z5980,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z7029,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3675,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),(R Z5046 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1860 98),Z6248,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2591 49),Z7667,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4094 u12 12),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1230,Z5521,Z1230,Z1230⟩,⟨(R Z2082 u120 120),Z6466,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 Z2855 64)⟩,⟨⟨Z541,(R Z4779 u8 8),Z541,Z541⟩,⟨(R u60 Z1417 60),Z5738,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2256 60),Z6682,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z774 u80 80),(R Z4903 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1595 93),Z6020,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2411 109),Z7285,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z798 u8 8) u12 12),(R Z4910 u12 12),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u64 Z1625 64),Z6036,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7371,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3707,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1091,(R (R Z5053 u12 12) u120 120),Z1091,Z1091⟩,⟨Z1869,Z6268,Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z7685,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z380,(R Z4118 u12 12),Z380,Z380⟩,⟨Z1241,Z5532,Z1241,Z1241⟩,⟨(R u109 Z2116 109),Z6478,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u64 Z2860 64)⟩,⟨⟨Z546,(R Z4800 u8 8),Z546,Z546⟩,⟨(R u84 Z1441 84),Z5746,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2275,Z6696,Z2275,Z2275⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3503,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u84 Z923 84),(R Z4960 u12 12),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6088,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z7441 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,Z5156,Z1137,Z1137⟩,⟨(R u98 Z1961 98),(R Z6330 u80 80),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2714 113),Z7798,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,(R Z4354 u120 120),Z406,Z406⟩,⟨Z1329,Z5611,Z1329,Z1329⟩,⟨Z2175,Z6570,Z2175,Z2175⟩,Z2990⟩,⟨⟨Z600,(R Z4829 u8 8),Z600,Z600⟩,⟨(R u93 Z1490 93),(R Z5803 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2307 45),Z6831,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3566,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z988,(R Z4990 u12 12),Z988,Z988⟩,⟨Z1818,Z6142,Z1818,Z1818⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7493,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z282,Z3873,Z282,Z282⟩,⟨Z1167,Z5276,Z1167,Z1167⟩,⟨(R u103 Z2015 103),Z6386,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2781 u120 120),Z7835,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z488,(R (R Z4737 u8 8) u12 12),Z488,Z488⟩,⟨Z1365,Z5662,Z1365,Z1365⟩,⟨Z2215,Z6606,Z2215,Z2215⟩,Z3043⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4854 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5935,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6950,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1031 84),(R Z5020 u12 12),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1849,Z6200,Z1849,Z1849⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7559,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z300,(R (R Z4034 u8 8) u120 120),Z300,Z300⟩,⟨Z1203,Z5459,Z1203,Z1203⟩,⟨(R (R Z2055 u8 8) u39 39),Z6436,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2841⟩,⟨⟨Z511,(R Z4758 u8 8),Z511,Z511⟩,⟨Z1403,(R Z5713 u120 120),Z1403,Z1403⟩,⟨Z2238,Z6656,Z2238,Z2238⟩,(R u60 Z3061 60)⟩,⟨⟨Z724,(R (R Z4885 u8 8) u120 120),Z724,Z724⟩,⟨(R u29 Z1565 29),Z5994,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),Z7158,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4917 u12 12) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u128 128),Z6054,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2452 64),(R Z7399 u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3715,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1107,Z5093,Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6280,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2616 113),Z7716,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,(R Z4174 u120 120),Z386,Z386⟩,⟨(R u93 Z1281 93),(R Z5577 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z6486,Z2136,Z2136⟩,(R u113 Z2928 113)⟩,⟨⟨Z551,(R Z4804 u8 8),Z551,Z551⟩,⟨(R u84 Z1447 84),(R Z5757 u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2283,Z6759,Z2283,Z2283⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R Z4965 u12 12),Z934,Z934⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6102,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2497 49),(R Z7459 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨Z1144,(R Z5189 u120 120),Z1144,Z1144⟩,⟨(R u98 Z1967 98),(R Z6343 u80 80),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2734,Z7806,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4387,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,Z5623,Z1347,Z1347⟩,⟨(R u98 Z2179 98),Z6578,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R Z2995 u124 124)⟩,⟨⟨Z607,(R Z4836 u8 8),Z607,Z607⟩,⟨(R u93 Z1494 93),Z5838,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6857,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1019 84),(R Z4997 u12 12),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,Z6154,Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z7514,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z287,Z3879,Z287,Z287⟩,⟨Z1177,(R Z5308 u120 120),Z1177,Z1177⟩,⟨(R u103 Z2021 103),Z6404,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2785⟩,⟨⟨Z497,(R (R Z4741 u8 8) u12 12),Z497,Z497⟩,⟨Z1374,Z5670,Z1374,Z1374⟩,⟨Z2220,Z6616,Z2220,Z2220⟩,(R Z3048 u124 124)⟩,⟨⟨Z671,(R Z4859 u8 8),Z671,Z671⟩,⟨(R u93 Z1528 93),Z5962,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z6975,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1035 84),(R Z5028 u12 12),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1853,Z6218,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z7613,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4054 u12 12),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5466,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2060 103),Z6444,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2847⟩,⟨⟨Z528,(R Z4766 u8 8),Z528,Z528⟩,⟨Z1408,(R Z5721 u120 120),Z1408,Z1408⟩,⟨Z2242,Z6666,Z2242,Z2242⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z748,(R Z4892 u8 8),Z748,Z748⟩,⟨(R u93 Z1582 93),Z6006,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),Z7207,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R Z4926 u12 12),Z883,Z883⟩,⟨(R (R Z1658 u80 80) u128 128),Z6070,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2457,(R Z7409 u80 80),Z2457,Z2457⟩⟩,⟨⟨Z182,Z3721,Z182,Z182⟩,⟨Z1114,(R Z5134 u120 120),Z1114,Z1114⟩,⟨(R Z1947 u34 34),(R Z6298 u80 80),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u60 Z2636 60),Z7770,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z395,Z4234,Z395,Z395⟩,⟨(R u93 Z1293 93),(R Z5594 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2160 u34 34),Z6508,(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z2946⟩,⟨⟨Z561,(R Z4811 u8 8),Z561,Z561⟩,⟨(R u84 Z1456 84),Z5777,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2291 u124 124),(R Z6790 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z958 u20 20),(R Z4974 u12 12),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1788 u39 39),Z6114,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2508 113),(R Z7472 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3818,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1148,Z5258,Z1148,Z1148⟩,⟨(R u103 Z2004 103),Z6358,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2754,Z7820,Z2754,Z2754⟩⟩,⟨⟨Z455,Z4546,Z455,Z455⟩,⟨Z1354,(R Z5643 u120 120),Z1354,Z1354⟩,⟨Z2189,Z6586,Z2189,Z2189⟩,Z2999⟩,⟨⟨(R Z614 u80 80),(R Z4844 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5858 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6871,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1023 84),(R Z5005 u12 12),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1836,Z6162,Z1836,Z1836⟩,⟨(R u113 Z2550 113),Z7540,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,(R (R Z3974 u8 8) u12 12),Z291,Z291⟩,⟨Z1187,Z5434,Z1187,Z1187⟩,⟨(R u103 Z2025 103),Z6418,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2805⟩,⟨⟨Z501,(R (R Z4746 u8 8) u12 12),Z501,Z501⟩,⟨Z1383,Z5697,Z1383,Z1383⟩,⟨Z2224,Z6632,Z2224,Z2224⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨Z695,(R (R Z4864 u8 8) u120 120),Z695,Z695⟩,⟨(R u93 Z1532 93),(R Z5970 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),Z7017,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨(R u84 Z1039 84),(R Z5041 u12 12),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u98 Z1857 98),Z6242,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2588 49),Z7625,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4074 u12 12),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5499 u120 120),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2067,Z6460,Z2067,Z2067⟩,Z2852⟩,⟨⟨(R Z536 u12 12),(R Z4774 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1412,(R Z5734 u120 120),Z1412,Z1412⟩,⟨(R u60 Z2248 60),Z6678,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R Z771 u80 80),(R Z4897 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1592 93),Z6014,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z7273,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z907 u20 20),(R Z4935 u12 12),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u98 Z1751 98),Z6080,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2483 u80 80),(R Z7431 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z189,Z3737,Z189,Z189⟩,⟨Z1127,Z5146,Z1127,Z1127⟩,⟨(R u98 Z1951 98),(R Z6316 u80 80),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7784,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z402,Z4318,Z402,Z402⟩,⟨Z1321,(R Z5604 u120 120),Z1321,Z1321⟩,⟨Z2166,Z6516,Z2166,Z2166⟩,Z2965⟩,⟨⟨Z593,(R Z4821 u8 8),Z593,Z593⟩,⟨(R u93 Z1486 93),Z5782,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z6809,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z970 84),(R Z4979 u12 12),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1798 103),Z6134,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2514 113),(R Z7480 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z275,Z3854,Z275,Z275⟩,⟨Z1160,Z5267,Z1160,Z1160⟩,⟨(R u103 Z2009 103),Z6372,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2769,Z7825,Z2769,Z2769⟩⟩,⟨⟨Z478,(R Z4718 u120 120),Z478,Z478⟩,⟨Z1358,Z5653,Z1358,Z1358⟩,⟨Z2199,Z6594,Z2199,Z2199⟩,Z3018⟩,⟨⟨Z618,(R Z4849 u8 8),Z618,Z618⟩,⟨(R u29 Z1502 29),(R Z5865 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),(R Z6932 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1027 84),(R Z5011 u12 12),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u98 Z1845 98),Z6186,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7544,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z296,(R Z4006 u8 8),Z296,Z296⟩,⟨Z1196,Z5442,Z1196,Z1196⟩,⟨Z2041,Z6426,Z2041,Z2041⟩,(R u103 Z2827 103)⟩,⟨⟨Z507,(R Z4751 u8 8),Z507,Z507⟩,⟨Z1396,Z5708,Z1396,Z1396⟩,⟨Z2233,Z6640,Z2233,Z2233⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R Z719 u80 80),(R (R Z4872 u8 8) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),Z5982,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),Z7050,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3677,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z5047 u12 12) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,Z6252,Z1861,Z1861⟩,⟨(R u113 Z2602 113),Z7668,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4098 u12 12),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1232 84),Z5522,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2083,Z6468,Z2083,Z2083⟩,Z2856⟩,⟨⟨Z542,(R (R Z4780 u8 8) u120 120),Z542,Z542⟩,⟨(R u60 Z1420 60),(R Z5739 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2264 u12 12),Z6683,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z780,(R Z4904 u12 12),Z780,Z780⟩,⟨Z1604,Z6022,Z1604,Z1604⟩,⟨(R u109 Z2412 109),(R Z7298 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31269 ok31269)
