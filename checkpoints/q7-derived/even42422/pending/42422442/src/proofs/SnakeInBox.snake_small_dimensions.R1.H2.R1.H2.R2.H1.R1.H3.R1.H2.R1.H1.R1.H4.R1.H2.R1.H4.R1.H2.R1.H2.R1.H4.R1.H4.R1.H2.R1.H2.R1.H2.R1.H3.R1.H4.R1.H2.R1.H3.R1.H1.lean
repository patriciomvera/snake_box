import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s41614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105591) (lf 1130538757407031332) (lf 57349)) (node (lf 4362330137) (lf 123154966773795) (lf 1107967979624628246) (lf 4362330137)) (node (lf 1581241) (lf 109960827043870) (lf 1581241) (lf 1581241)) (node (lf 12765570287955020955674) (lf 1080981569856520236) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 9740205143286557491204) (lf 3514795) (lf 1153059505665212472) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 1008895937198424092) (lf 1071957873766465592) (lf 12416589961)) (node (lf 8657575985) (lf 9371648634557661675544) (lf 8657575985) (lf 8657575985)) (node (lf 843843) (lf 8265105215404137693238) (lf 843843) (lf 843843))) (node (node (lf 96216999387275) (lf 3359035) (lf 1153059509691744372) (lf 96216999387275)) (node (lf 97318524477583) (lf 864786796906020910) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 1144000075715035164) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 137997836648456) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 30238650327059) (lf 3244397) (lf 7674521152677973508110) (lf 30238650327059)) (node (lf 101716973740197) (lf 1144024269602144328) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353681) (lf 918833285130780702) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 698140415546802196) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1204363) (lf 2089211) (lf 1130533259983028262) (lf 1204363)) (node (lf 1351717) (lf 878296495538143256) (lf 7674593222366639472676) (lf 1351717)) (node (lf 1564843) (lf 864786795630952494) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 8265042160611307880494) (lf 1810525) (lf 1810525))) (node (node (lf 10268844169) (lf 3162391) (lf 138005219033156) (lf 10268844169)) (node (lf 15772000427) (lf 100066497314846) (lf 1153030364848504900) (lf 15772000427)) (node (lf 1728707) (lf 7527046284777389129752) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 7896161332227578953792) (lf 1990851) (lf 1990851))) (node (node (lf 114910844559501) (lf 3260743) (lf 7674584199774221926408) (lf 114910844559501)) (node (lf 11879702701) (lf 918841538447507508) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 1080962877084827676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1153059502443986952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963853893275631750) (lf 3187075) (lf 8559964871516177481748) (lf 963853893275631750)) (node (lf 1499191) (lf 131955623100483) (lf 1499191) (lf 1499191)) (node (lf 12544200348022960848916) (lf 1144019866924613662) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8892402629997261095088) (lf 1062934734143586324) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 9463472261) (lf 9445881521099734106334) (lf 1130512369932877872) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1008889885857439768) (lf 9445525690541763067942) (lf 8412526040113556504708)) (node (lf 499765) (lf 918839886764146752) (lf 499765) (lf 499765)) (node (lf 14832738461) (lf 7527136372163099492404) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143932933) (lf 3195173) (lf 1153059506604736582) (lf 42333143932933)) (node (lf 90673421184014633310388236) (lf 117653516083230) (lf 9445669823322025230406) (lf 90673421184014633310388236)) (node (lf 15503909063) (lf 7379562404179991855128) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 9371954905720602493000) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004465171) (lf 3375445) (lf 1152996279988027400) (lf 29139004465171)) (node (lf 12953460881) (lf 1008913531129298998) (lf 12953460881) (lf 12953460881)) (node (lf 13624729743) (lf 1080976071224557596) (lf 13624729743) (lf 13624729743)) (node (lf 1080994218401956012) (lf 1130531059214909452) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10330428896601853558792) (lf 107214463729699) (lf 936830091722784788) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 702645114417414168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650899) (lf 1008923970718318622) (lf 16577650899) (lf 16577650899)) (node (lf 16443662549) (lf 891797948437413910) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4764917767) (lf 17248952545) (lf 101165472186424) (lf 4764917767)) (node (lf 11879637157) (lf 783715955829489692) (lf 891809487940780080) (lf 11879637157)) (node (lf 4228309023) (lf 131955757809750) (lf 4228309023) (lf 4228309023)) (node (lf 6510338129) (lf 1144046258828066868) (lf 6510338129) (lf 6510338129))) (node (node (lf 112710479093893) (lf 3178801) (lf 1130537662458789992) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 819749694678155308) (lf 9445840980998586548332) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 8265105198911463276568) (lf 14027399367) (lf 14027399367)) (node (lf 15638257863) (lf 698136016694919176) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525703317) (lf 3318163) (lf 9445795890026731372552) (lf 117108525703317)) (node (lf 16308920467) (lf 1008911876090257472) (lf 16308920467) (lf 16308920467)) (node (lf 14027432137) (lf 1008900880973791262) (lf 14027432137) (lf 14027432137)) (node (lf 17114734831) (lf 1130504671069667342) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269899) (lf 98965710725172) (lf 7305658333195195957270) (lf 1269899)) (node (lf 12416639157) (lf 783712106733486108) (lf 12416639157) (lf 12416639157)) (node (lf 15101239449) (lf 7084369473998944649260) (lf 15101239449) (lf 15101239449)) (node (lf 16577880279) (lf 828752501791981604) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 90119) (lf 2023609) (lf 792724804284579878) (lf 90119)) (node (lf 6509797401) (lf 16107462800) (lf 9445624760937472376854) (lf 6509797401)) (node (lf 499755) (lf 123154966773790) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 7822230230848925761582) (lf 2056413) (lf 2056413))) (node (node (lf 1188989885655097348) (lf 3227913) (lf 114354578554907) (lf 1188989885655097348)) (node (lf 828759099600830600) (lf 131951864864796) (lf 8560181064089500958776) (lf 828759099600830600)) (node (lf 9445602264933595545776) (lf 819738698689265688) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892581) (lf 1144046258962284598) (lf 1892581) (lf 1892581))) (node (node (lf 11745239183) (lf 3350935) (lf 6789068426640514777096) (lf 11745239183)) (node (lf 131403384938639) (lf 918829992434565166) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921925) (lf 8264916049926136627228) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145189) (lf 1130517864806744072) (lf 16175145189) (lf 16175145189))) (node (node (lf 84022336846697872777953286) (lf 3285391) (lf 828740401325604878) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 1008918477656555596) (lf 103916265447589) (lf 103916265447589)) (node (lf 7718215763) (lf 900819985864507422) (lf 7718215763) (lf 7718215763)) (node (lf 132507191877809) (lf 1130494775867523092) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1597587) (lf 1711438234930479196) (lf 1130537658029604902) (lf 1597587)) (node (lf 10773348927599370608674) (lf 819744752580083736) (lf 7674674287159932289060) (lf 10773348927599370608674)) (node (lf 1466523) (lf 131953073455150) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 9371864819434403758126) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379382255801213173892) (lf 3326231) (lf 1130517868967493702) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 107215269134366) (lf 1107999865461932100) (lf 8633859947400709554314)) (node (lf 97926090784102505085681668) (lf 6715398552731947221016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 8265105220901695832128) (lf 7315726437) (lf 7315726437))) (node (node (lf 7674638247921714299016) (lf 3457353) (lf 8560081958509419560968) (lf 7674638247921714299016)) (node (lf 12953460911) (lf 1008905279020490804) (lf 12953460911) (lf 12953460911)) (node (lf 990906280989769868) (lf 7379562406379015110684) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315693613) (lf 738675560435449868) (lf 7315693613) (lf 7315693613))) (node (node (lf 963870385950048390) (lf 3416479) (lf 9445408587055846572052) (lf 963870385950048390)) (node (lf 65424767508503) (lf 131955757965398) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916693) (lf 1008916274136809502) (lf 14295916693) (lf 14295916693)) (node (lf 1990771) (lf 1130537656821645332) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 1044931880975925296) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 131952335323160) (lf 1062940778772856870) (lf 10846928735012479320070)) (node (lf 12953559221) (lf 131954281414720) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 1080969475765305396) (lf 8523620447) (lf 8523620447))) (node (node (lf 86321394720907) (lf 3162407) (lf 1071971070926241872) (lf 86321394720907)) (node (lf 97318390292645) (lf 123158389325854) (lf 9445795924111591833670) (lf 97318390292645)) (node (lf 44535120453701) (lf 8265006119719660945432) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1080987069562224716) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190542357) (lf 3490133) (lf 9002902895471056437256) (lf 46731190542357)) (node (lf 1466419) (lf 900825489529700416) (lf 1466419) (lf 1466419)) (node (lf 16040845455) (lf 1080981568782778396) (lf 16040845455) (lf 16040845455)) (node (lf 69826438324271) (lf 1098963530625744908) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893321) (lf 107212585435160) (lf 7674737328758622568468) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 810731505474502680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430036119) (lf 1144037459110920222) (lf 14430036119) (lf 14430036119)) (node (lf 16443416757) (lf 1044920335768289302) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208302727) (lf 1157564758318907584) (lf 936849887965347896) (lf 11208302727)) (node (lf 12416589991) (lf 819740898585133084) (lf 1098975073886830640) (lf 12416589991)) (node (lf 8523341855) (lf 702645106767003672) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 7896071254737473241142) (lf 15101321425) (lf 15101321425))) (node (node (lf 7526974222789667537028) (lf 3277107) (lf 1071986464089030764) (lf 7526974222789667537028)) (node (lf 1433647) (lf 900814488306475052) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 1144046256949018648) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 698140414741495816) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 3514795) (lf 7674521151578461880332) (lf 117108525670533)) (node (lf 64325255864371) (lf 131954483134528) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206729) (lf 819750793317302302) (lf 15101206729) (lf 15101206729)) (node (lf 140203773485231) (lf 1130512367651176462) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 121506572181645) (lf 105562780491840) (lf 6789194535126662774806) (lf 121506572181645)) (node (lf 106115288719513) (lf 900805697045331996) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843401) (lf 7822284272944942678060) (lf 1843401) (lf 1843401)) (node (lf 17114783927) (lf 891802896575283236) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1138821) (lf 2007273) (lf 137999849914406) (lf 1138821)) (node (lf 1297089471254331416) (lf 734172511369134104) (lf 9002947939163911618582) (lf 1297089471254331416)) (node (lf 352283) (lf 810742500590780460) (lf 352283) (lf 352283)) (node (lf 2056415) (lf 7527091332868290822190) (lf 2056415) (lf 2056415))) (node (node (lf 10268778631) (lf 3178765) (lf 138004279394372) (lf 10268778631)) (node (lf 1044936280432230536) (lf 94568939094046) (lf 8707908139066776682552) (lf 1044936280432230536)) (node (lf 1153027620096901296) (lf 954846689523646488) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876131) (lf 8265042170506912530496) (lf 1876131) (lf 1876131))) (node (node (lf 79724190736521) (lf 3547567) (lf 8707529810309797806088) (lf 79724190736521)) (node (lf 8781505959783715651726) (lf 1144009973803499566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710733) (lf 7822203199355556839452) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145161) (lf 1130533257969762312) (lf 16175145161) (lf 16175145161))) (node (node (lf 100615582834835) (lf 3342709) (lf 8707800029585975410702) (lf 100615582834835)) (node (lf 134702591025301) (lf 131955086164035) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 131953609588766) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347121) (lf 85222083821588) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1409359877) (lf 1711431637323710524) (lf 1153059504457252902) (lf 1409359877)) (node (lf 12148121765) (lf 864774695835664408) (lf 8707800041680603316260) (lf 12148121765)) (node (lf 2056347) (lf 1008905282241953844) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 9371954891426951331886) (lf 761933) (lf 761933))) (node (node (lf 2885804043) (lf 3490077) (lf 1130533262130511942) (lf 2885804043)) (node (lf 59926403964965) (lf 109964249595934) (lf 1108015258624950340) (lf 59926403964965)) (node (lf 1630279) (lf 6715425574329711493144) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 9371954901322555981888) (lf 7315693637) (lf 7315693637))) (node (node (lf 1204243) (lf 3391821) (lf 8560117987306438590472) (lf 1204243)) (node (lf 132504104607919) (lf 878307492667850806) (lf 132504104607919) (lf 132504104607919)) (node (lf 1062970472298815628) (lf 8265006121918684200988) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507057873069) (lf 1130500272888872972) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759301653) (lf 3539325) (lf 8707655917696434176020) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 131956428505123) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 963882476215304222) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 738675561106538518) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1006706695) (lf 70927023611969) (lf 1071953478740197424) (lf 1006706695)) (node (lf 12282355879) (lf 1143997876692082712) (lf 9445669805729839185958) (lf 12282355879)) (node (lf 12685058205) (lf 1008916277358231624) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 8265042163909842763828) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093899) (lf 3309863) (lf 1107999867945271376) (lf 112710479093899)) (node (lf 97318390243469) (lf 16107724830) (lf 9445777915210640457808) (lf 97318390243469)) (node (lf 44535120453641) (lf 8265042148516679974936) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 9371954912317672259668) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801122309) (lf 3424599) (lf 8707800026287440527368) (lf 46732801122309)) (node (lf 3691405331) (lf 918839882200670272) (lf 3691405331) (lf 3691405331)) (node (lf 1071978771065159822) (lf 783720896249823262) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1648386740300103726) (lf 698139315632504846) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 12416393365) (lf 10939924510) (lf 8560226080294565445652) (lf 12416393365)) (node (lf 31339772813337) (lf 918817896531591192) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 7527055302971760164908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 1071941933532561430) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 1062950677531951160) (lf 13355835527)) (node (lf 15637880999) (lf 900809546141335580) (lf 8781587024572645507120) (lf 15637880999)) (node (lf 12819292335) (lf 6715317487938654404632) (lf 12819292335) (lf 12819292335)) (node (lf 17248821457) (lf 7896107283534492270646) (lf 17248821457) (lf 17248821457))) (node (node (lf 7527046286980976582788) (lf 3522869) (lf 1108015261108060268) (lf 7527046286980976582788)) (node (lf 61026184060943) (lf 963864884029186092) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012041) (lf 819740897712521244) (lf 15638012041) (lf 15638012041)) (node (lf 9076870068535266164902) (lf 747682759421771784) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957885309074) (lf 3342691) (lf 828739301813977100) (lf 7822230220957885309074)) (node (lf 31339638464533) (lf 918844286085726280) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206673) (lf 954858784151683102) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 1130531059349127182) (lf 16040911023) (lf 16040911023))) (node (node (lf 990895282651873420) (lf 109964250185800) (lf 7674674279463350894614) (lf 990895282651873420)) (node (lf 12416639129) (lf 1008892088102420508) (lf 12416639129) (lf 12416639129)) (node (lf 1008923978503880856) (lf 9371810775139363586092) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 140204310421687) (lf 1044925283906158628) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1138823) (lf 17248886969) (lf 1130517866820010022) (lf 1138823)) (node (lf 1351843) (lf 83567380250648) (lf 8781695096670051434518) (lf 1351843)) (node (lf 1548459) (lf 1008900884195442732) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 7896071250339426730030) (lf 1728667) (lf 1728667))) (node (node (lf 9731907717) (lf 3162383) (lf 138004682096708) (lf 9731907717)) (node (lf 3020251147) (lf 107214061027358) (lf 1044943972181000260) (lf 3020251147)) (node (lf 614467) (lf 1143997876691779608) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 7896125303430559924288) (lf 1892515) (lf 1892515))) (node (node (lf 114908697059465) (lf 3293509) (lf 7305586267904576503816) (lf 114908697059465)) (node (lf 35737416622125) (lf 864790088998453300) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 9371729701549977747484) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1130537656016338952) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782161559) (lf 3277175) (lf 6789077440436839301140) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 963886874261880899) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 954868679756480542) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 936833944576983060) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4630618117) (lf 14093889002892771967038) (lf 96761587040283) (lf 4630618117)) (node (lf 15369412773) (lf 918841536568459288) (lf 9445669804630327558180) (lf 15369412773)) (node (lf 4362575917) (lf 918834389206007862) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 7896026217641687826484) (lf 15101305037) (lf 15101305037))) (node (node (lf 7453250302387237781643) (lf 3522847) (lf 1130537660177088582) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 116559171977246) (lf 8560226107782356140102) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 7084369463003828371480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 8265096218100487585864) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3178833) (lf 1044909887320522760) (lf 14161207443)) (node (lf 16174686381) (lf 918834384642531382) (lf 16174686381) (lf 16174686381)) (node (lf 16040730823) (lf 8265042150715703230492) (lf 16040730823) (lf 16040730823)) (node (lf 132507057627309) (lf 891797947766325260) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1677893641) (lf 3441023) (lf 8560117993903508357140) (lf 1677893641)) (node (lf 101717107859607) (lf 1144037459110920259) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672326) (lf 963886874261880862) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852679253) (lf 1130500273559961622) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1543626759) (lf 17249067201) (lf 1130538758212337712) (lf 1543626759)) (node (lf 15503646887) (lf 107212852936732) (lf 8707691961886615994416) (lf 15503646887)) (node (lf 4362592303) (lf 1144026465202847820) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 1080980470881746996) (lf 1827031) (lf 1827031))) (node (node (lf 95118293082253) (lf 3440941) (lf 1130533264412213352) (lf 95118293082253)) (node (lf 130304812884133) (lf 783720904101576748) (lf 9445840965605423759440) (lf 130304812884133)) (node (lf 57729259970569) (lf 9371864807339775852568) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1144046261109768278) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626131) (lf 3391835) (lf 8707908112678497615880) (lf 99516339626131)) (node (lf 12148170899) (lf 954870336271843392) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 900814488306286622) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 747682759824424974) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 237595) (lf 107213927612460) (lf 9076861015148939018260) (lf 237595)) (node (lf 1405154423445291032) (lf 131951597060120) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1761481) (lf 7527082324569524437036) (lf 1761481) (lf 1761481)) (node (lf 13798732086116386258998) (lf 747687708499165220) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 7305658333200028598407) (lf 3293443) (lf 1130537659237564472) (lf 7305658333200028598407)) (node (lf 15637815461) (lf 954852741669879836) (lf 891813885987291192) (lf 15637815461)) (node (lf 1581121) (lf 7822122132363240767512) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 1080976072969388086) (lf 942181) (lf 942181))) (node (node (lf 9961448981879698046982) (lf 3178809) (lf 1108016360619688046) (lf 9961448981879698046982)) (node (lf 91276186993368266130636814) (lf 131952938606636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5167996939) (lf 954848888546902044) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760200) (lf 828747552714588168) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1237015) (lf 3260777) (lf 936825693676273676) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1008916278633300040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556881) (lf 1144009971319816222) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363565) (lf 1098963530759962638) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86441664369572064459407374) (lf 116559172468820) (lf 1044917583901917206) (lf 86441664369572064459407374)) (node (lf 12416622745) (lf 95667175669790) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 7822338316140471222316) (lf 761883) (lf 761883)) (node (lf 16577896681) (lf 1071946881670430756) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 90117) (lf 17249001657) (lf 1153011673150554139) (lf 90117)) (node (lf 6509813785) (lf 123156242235488) (lf 1153003976569421846) (lf 6509813785)) (node (lf 12953526425) (lf 112159850332190) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 1080987067414741036) (lf 1827037) (lf 1827037))) (node (node (lf 1188989884648439812) (lf 3547567) (lf 108856349327387) (lf 1188989884648439812)) (node (lf 15637881009) (lf 1008892084880957468) (lf 1098979471933341752) (lf 15637881009)) (node (lf 96718788228421268288241712) (lf 774702701744472088) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942187) (lf 1080981570527608886) (lf 942187) (lf 942187))) (node (node (lf 9731956875) (lf 3391803) (lf 1153059509825962102) (lf 9731956875)) (node (lf 131403519221927) (lf 878307492130979886) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925323) (lf 6641602571436743295004) (lf 1925323) (lf 1925323)) (node (lf 16175145191) (lf 891797947497889800) (lf 16175145191) (lf 16175145191))) (node (node (lf 47830836371475) (lf 3309933) (lf 7674584203072756809742) (lf 47830836371475)) (node (lf 101716973740181) (lf 954875276826345539) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609772716176) (lf 1008905279020367902) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074417) (lf 738675560972320788) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1335435) (lf 2056435) (lf 1071947981182058534) (lf 1335435)) (node (lf 29140078338053) (lf 783715955561054232) (lf 9445480653445977653284) (lf 29140078338053)) (node (lf 1564827) (lf 900815592649981998) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1080973873409228846) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187435657) (lf 3211543) (lf 140747891277892) (lf 110511187435657)) (node (lf 11745452171) (lf 100060054863902) (lf 1044949469739221060) (lf 11745452171)) (node (lf 46734412161093) (lf 8264916047727113371672) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 8265096213702441074752) (lf 1990819) (lf 1990819))) (node (node (lf 114910844559497) (lf 3293511) (lf 7305658325498614562824) (lf 114910844559497)) (node (lf 106114751783085) (lf 954862082686738484) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939107644646129676) (lf 7084369465202851627036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 698136016963354636) (lf 1941613) (lf 1941613))) (node (node (lf 963870386017198226) (lf 3219847) (lf 8707538824106122330132) (lf 963870386017198226)) (node (lf 65424767508531) (lf 1144030862041055299) (lf 65424767508531) (lf 65424767508531)) (node (lf 12544308438262509879316) (lf 918844280247222302) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445818464107209818288) (lf 1130533258775068692) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 10000343173) (lf 9445881521099734106302) (lf 936845484885409819) (lf 10000343173)) (node (lf 1368103) (lf 1008895936929988632) (lf 828753595465138214) (lf 1368103)) (node (lf 4094009373) (lf 954868683783176256) (lf 4094009373) (lf 4094009373)) (node (lf 1008927826794610844) (lf 7822284277342989189172) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 42334217805837) (lf 3227941) (lf 1044949473161969744) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 117660831105054) (lf 8707908146763358076998) (lf 90673421238059478307651596)) (node (lf 14430036103) (lf 7527136356769936703512) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 1144046260170244168) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190509587) (lf 3391829) (lf 7674737322161552801800) (lf 46731190509587)) (node (lf 16174817457) (lf 131953610481718) (lf 16174817457) (lf 16174817457)) (node (lf 16040681615) (lf 8265096193911231774748) (lf 16040681615) (lf 16040681615)) (node (lf 1067481769849749676) (lf 1062934733606715404) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84122774184073) (lf 16107724835) (lf 1044916484390289428) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 83572547633176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 131955757334558) (lf 14430134423) (lf 14430134423)) (node (lf 16443662517) (lf 1130512368188047382) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4765048839) (lf 17248952513) (lf 138001057873976) (lf 4765048839)) (node (lf 12416508069) (lf 878297595318222876) (lf 936845484885573680) (lf 12416508069)) (node (lf 8523341879) (lf 131956428898400) (lf 8523341879) (lf 8523341879)) (node (lf 8657838173) (lf 7379562420672666271798) (lf 8657838173) (lf 8657838173))) (node (node (lf 112711552835717) (lf 3211569) (lf 1108013062084804712) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 864785697394393132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 1080981568514342936) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1130481580922486792) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190661) (lf 3375457) (lf 5534689831825006821388) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 1008913531800387648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206733) (lf 131952938418206) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735727) (lf 85221681168398) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286173) (lf 107214464483380) (lf 7674593214670058078230) (lf 1286173)) (node (lf 101717107974297) (lf 810733704497758236) (lf 101717107974297) (lf 101717107974297)) (node (lf 1745097) (lf 1080963977670213676) (lf 1745097) (lf 1745097)) (node (lf 16577880247) (lf 1130504672546062372) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 548871) (lf 17248985321) (lf 1130500274633703462) (lf 548871)) (node (lf 6510092317) (lf 16107724944) (lf 8560226081394077073430) (lf 6510092317)) (node (lf 499739) (lf 16107307038) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 1080962878292787246) (lf 1810587) (lf 1810587))) (node (node (lf 84122371432583) (lf 3260681) (lf 114359611818052) (lf 84122371432583)) (node (lf 1044936280432230564) (lf 131954482839580) (lf 8560226100085774745656) (lf 1044936280432230564)) (node (lf 1153027620231151800) (lf 864774695634059288) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 7527172407557188288576) (lf 1925349) (lf 1925349))) (node (node (lf 11745222795) (lf 3375425) (lf 666607516205088776) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 918841538044854318) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162635) (lf 1080958479038251036) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908965) (lf 1044920334828765192) (lf 1908965) (lf 1908965))) (node (node (lf 84023517438318590189256710) (lf 3342703) (lf 8707691943194918322190) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 1008918473160097859) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 918834384642424862) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 792718756500865044) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 7158066364012550996100) (lf 1711438234930479164) (lf 1107976778201088038) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 819738699561877528) (lf 936838887815807012) (lf 10773348923200854310916)) (node (lf 2056371) (lf 819754097892048948) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 1080980470479093806) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3424537) (lf 1044943975603830854) (lf 1138699)) (node (lf 1417261) (lf 109955994902558) (lf 1153035862406725700) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 7084333434206809341976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1080981571198697536) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845489248256140) (lf 3244363) (lf 828737102790721544) (lf 936845489248256140)) (node (lf 11879702673) (lf 1008913530995081268) (lf 11879702673) (lf 11879702673)) (node (lf 1062963875027697804) (lf 7527136358968959959068) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315497005) (lf 1130493675819008012) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 3441021) (lf 7674584206371291693076) (lf 1253401)) (node (lf 65424633258023) (lf 131955757334595) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832803989) (lf 131954817695774) (lf 14832803989) (lf 14832803989)) (node (lf 7986913395) (lf 1130538756333289492) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074183301) (lf 2105473) (lf 1130531061630828592) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 131951596429336) (lf 8560226090190170095654) (lf 10847144912193109418018)) (node (lf 12953559213) (lf 1144019868133081152) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 9371810779537410097204) (lf 6510338079) (lf 6510338079))) (node (node (lf 95117487743115) (lf 3211559) (lf 1130534362313244752) (lf 95117487743115)) (node (lf 95119232770189) (lf 16106414110) (lf 8707908152260916215888) (lf 95119232770189)) (node (lf 57729259987013) (lf 1080969473886257176) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1144046260438679628) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801155093) (lf 3539285) (lf 9076689871766028861448) (lf 46732801155093)) (node (lf 3691421747) (lf 900827140743299136) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159878) (lf 1080987066340999196) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826438291503) (lf 1107970729880502284) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12416393367) (lf 89620667826204) (lf 8560181044298291658772) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 819738704729260056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650839) (lf 139654083887134) (lf 16577650839) (lf 16577650839)) (node (lf 1103514964915290292) (lf 1130531059885998102) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 1130517868027969592) (lf 13355786375)) (node (lf 11879637129) (lf 864780749122306076) (lf 1153018270220582960) (lf 11879637129)) (node (lf 12953575607) (lf 6346382606463792283672) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 8265006136212335362102) (lf 17248821471) (lf 17248821471))) (node (node (lf 7527046280383705464964) (lf 3375413) (lf 1130534364192292972) (lf 7527046280383705464964)) (node (lf 61026184060971) (lf 900827139401121836) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147913) (lf 774704900767727644) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 1130485978969063432) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 3162467) (lf 7674584201973245181964) (lf 117110136348821)) (node (lf 29140480991253) (lf 1144019866924638272) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 864786790262095902) (lf 16174948553) (lf 16174948553)) (node (lf 16040943791) (lf 936833944174329870) (lf 16040943791) (lf 16040943791))) (node (node (lf 846763051944411276) (lf 107215269789760) (lf 9445525681745670045718) (lf 846763051944411276)) (node (lf 12953526455) (lf 918820095554846748) (lf 12953526455) (lf 12953526455)) (node (lf 15101141145) (lf 7896071249239915102252) (lf 15101141145) (lf 15101141145)) (node (lf 16577781943) (lf 1130512369127571492) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 16443580601) (lf 891803996086911014) (lf 1204357)) (node (lf 303139) (lf 702645109250031640) (lf 9076734915458884042774) (lf 303139)) (node (lf 11584834534455200006170) (lf 864785696119324716) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 1080963977804431406) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370119) (lf 3195149) (lf 129752774836292) (lf 110511187370119)) (node (lf 1044936280432214152) (lf 94562496643102) (lf 9076861034940148318264) (lf 1044936280432214152)) (node (lf 1597507) (lf 963853888912605208) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 1080973874617188416) (lf 1925351) (lf 1925351))) (node (node (lf 97316511015053) (lf 3178821) (lf 6124994647185017716744) (lf 97316511015053)) (node (lf 8781505959783715618958) (lf 819754099167117364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132727140421) (lf 7895990175650529263644) (lf 51132727140421) (lf 51132727140421)) (node (lf 1908937) (lf 1071941932593037320) (lf 1908937) (lf 1908937))) (node (node (lf 118207768879251) (lf 3162487) (lf 8781587005880947834894) (lf 118207768879251)) (node (lf 134702322458773) (lf 131955087138892) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1144014369366392862) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 137998641954836) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483101701) (lf 2089087) (lf 828759092217905179) (lf 2483101701)) (node (lf 11611185285) (lf 878307490654584856) (lf 8781587017975575740452) (lf 11611185285)) (node (lf 9224227824150015983770) (lf 131953476108340) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 1144046258425413678) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3522845) (lf 1071965573368102982) (lf 9597722763)) (node (lf 59926403964941) (lf 112161125400606) (lf 1153051255569743940) (lf 59926403964941)) (node (lf 12027736550504451858498) (lf 7084360455804573614104) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 1144046259633373248) (lf 7315693605) (lf 7315693605))) (node (node (lf 1543675923) (lf 3440973) (lf 8707691939896383438856) (lf 1543675923)) (node (lf 132503030849681) (lf 900819991971561526) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027415751) (lf 1080969474154692636) (lf 14027415751) (lf 14027415751)) (node (lf 130307900154029) (lf 828747552983023628) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910025) (lf 3359103) (lf 828743699860488212) (lf 1677910025)) (node (lf 93696104703966975552176150) (lf 131956429054048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003847) (lf 1008918473160097822) (lf 65426781003847) (lf 65426781003847)) (node (lf 16309182643) (lf 747682760361295894) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1543577607) (lf 8657838145) (lf 1098975076504469552) (lf 1543577607)) (node (lf 11745419399) (lf 1144021517937393688) (lf 9076861025044543668262) (lf 11745419399)) (node (lf 12684992669) (lf 131954818285640) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1080973873811882036) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720901) (lf 3326247) (lf 1153035864219058256) (lf 86321394720901)) (node (lf 130304007577765) (lf 139648916504606) (lf 8781713142954398154832) (lf 130304007577765)) (node (lf 57729259986953) (lf 1080973871932833816) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 1144046260975550548) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657363) (lf 3490135) (lf 9002947931467330224136) (lf 86321931657363)) (node (lf 7717969971) (lf 918841539252813888) (lf 7717969971) (lf 7717969971)) (node (lf 1071978771065127054) (lf 810742494416699422) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1648386740300070958) (lf 698140415144149006) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 12416393353) (lf 9664225310) (lf 9002947938064399990804) (lf 12416393353)) (node (lf 35737953558553) (lf 954846693550620696) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761493) (lf 1080959579623637036) (lf 1761493) (lf 1761493)) (node (lf 69826975031351) (lf 1130534358420930582) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11208417415) (lf 3227907) (lf 1130533261190987832) (lf 11208417415)) (node (lf 15637733513) (lf 900827138327379996) (lf 9445669811227397324848) (lf 15637733513)) (node (lf 17114325175) (lf 7084252369413516525592) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 8265042165009354391606) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1171471) (lf 3359031) (lf 1130538762238869612) (lf 1171471)) (node (lf 25841409253391) (lf 1008900880973979692) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747592) (lf 864776894657314844) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 1130494775062216712) (lf 1908841) (lf 1908841))) (node (node (lf 7822230218758660702340) (lf 3178857) (lf 7674674273965792755724) (lf 7822230218758660702340)) (node (lf 64325255864357) (lf 918844288233209928) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948497) (lf 963865983540641822) (lf 16174948497) (lf 16174948497)) (node (lf 17114718383) (lf 1062934733740933134) (lf 17114718383) (lf 17114718383))) (node (node (lf 8117414155484147122316) (lf 112159850332195) (lf 8560117995003019984918) (lf 8117414155484147122316)) (node (lf 12953526453) (lf 131951865495580) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 7527172396562072010796) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 1130531060825522212) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1204359) (lf 2105529) (lf 1044926383417786406) (lf 1204359)) (node (lf 1368227) (lf 107212584501272) (lf 9076843001849941131286) (lf 1368227)) (node (lf 1548443) (lf 131952939237420) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 8265006131814288850990) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499205) (lf 3244303) (lf 134150821412932) (lf 110510650499205)) (node (lf 7181017131) (lf 98966985670686) (lf 1062958370958917700) (lf 7181017131)) (node (lf 680003) (lf 6420241640352802766872) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 8265060184905422045248) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559503) (lf 3342661) (lf 7674521149379438624776) (lf 114910844559503)) (node (lf 167129056133164) (lf 878307492533633076) (lf 167129056133164) (lf 167129056133164)) (node (lf 59928551661581) (lf 7084360458003596869660) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1107970729612066824) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145171) (lf 3309943) (lf 675621312529612820) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 1008922871206674499) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 963875879145439262) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419117745) (lf 1130517865612050452) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2483200005) (lf 14093884494345342271550) (lf 96767425675312) (lf 2483200005)) (node (lf 15369281669) (lf 954846689523949592) (lf 9076861023945032040484) (lf 15369281669)) (node (lf 532541) (lf 1008906381753581622) (lf 532541) (lf 532541)) (node (lf 15101304989) (lf 8264961099116549947444) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155085) (lf 3211553) (lf 1107994370387132486) (lf 1155085)) (node (lf 59926403915789) (lf 116553870237726) (lf 8707800060372300988486) (lf 59926403915789)) (node (lf 12027736550504384708614) (lf 7379517368183718068248) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1080980472223924296) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 1062924286098440200) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 954863182198366262) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027382927) (lf 1080973872201269276) (lf 14027382927) (lf 14027382927)) (node (lf 1080994218402152652) (lf 1130512367516958732) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3825410069) (lf 3473791) (lf 8707691946493453205524) (lf 3825410069)) (node (lf 135802102669463) (lf 1144037463741677664) (lf 135802102669463) (lf 135802102669463)) (node (lf 12617996332616565440534) (lf 1008922871206674462) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852564565) (lf 1130504671606538262) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2617368583) (lf 141304358904033) (lf 1153018270220419099) (lf 2617368583)) (node (lf 100617059360903) (lf 774708756574732316) (lf 9002839867066505691184) (lf 100617059360903)) (node (lf 4362592287) (lf 1008922874427998292) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 9371900851529957670964) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479126669) (lf 3457325) (lf 1071984265065775208) (lf 112710479126669)) (node (lf 130303739076749) (lf 878297596391964716) (lf 9076861061328427384936) (lf 130303739076749)) (node (lf 57729796874249) (lf 8265096191712208519192) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1144046261780856928) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670547) (lf 3440987) (lf 9445777875628221857800) (lf 117108525670547)) (node (lf 16308936883) (lf 963875879145463872) (lf 16308936883) (lf 16308936883)) (node (lf 184723389907016) (lf 918828887084204062) (lf 184723389907016) (lf 184723389907016)) (node (lf 140203907735783) (lf 1130494775464869902) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 253979) (lf 95668451541038) (lf 9445795896623801139220) (lf 253979)) (node (lf 1405158271937331224) (lf 1143997877900525592) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14430052505) (lf 7822230229749414133804) (lf 14430052505) (lf 14430052505)) (node (lf 13798700558169410289718) (lf 1130494776941264932) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1130538758749208632) (lf 1122313)) (node (lf 12416491657) (lf 954848888547205148) (lf 936849882932084792) (lf 12416491657)) (node (lf 4362543153) (lf 7895909108658213191704) (lf 4362543153) (lf 4362543153)) (node (lf 827459) (lf 9371864823832450269238) (lf 827459) (lf 827459))) (node (node (lf 1215988393071165446) (lf 3211577) (lf 1130538762373087342) (lf 1215988393071165446)) (node (lf 91277957943850287122169894) (lf 131954482970668) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12175328511995280900106) (lf 963856087935860764) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 197919140266056) (lf 1130504670667014152) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 30238650343447) (lf 3309929) (lf 8707800028486463782924) (lf 30238650343447)) (node (lf 93091568025198314593337364) (lf 1008916274136809539) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579089) (lf 819754091852234782) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 1107970730014720014) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080612377) (lf 116557896908867) (lf 1062931982679834646) (lf 2080612377)) (node (lf 1515701) (lf 98965710602270) (lf 1515701) (lf 1515701)) (node (lf 778323) (lf 8265060173910305767468) (lf 778323) (lf 778323)) (node (lf 2023669) (lf 1098968479434702884) (lf 2023669) (lf 2023669)))))) (node (node (node (node (node (lf 155653) (lf 2023657) (lf 1153011674963247140) (lf 155653)) (node (lf 6510092319) (lf 123154966773827) (lf 7674737329858134196246) (lf 6510092319)) (node (lf 1515673) (lf 116557896908830) (lf 1515673) (lf 1515673)) (node (lf 1810643) (lf 1144046258291195948) (lf 1810643) (lf 1810643))) (node (node (lf 9740205143286557491204) (lf 3178761) (lf 108862053597252) (lf 9740205143286557491204)) (node (lf 15637815433) (lf 1008913529384468508) (lf 1153022668267094072) (lf 15637815433)) (node (lf 141300197728441) (lf 783709901133430808) (lf 141300197728441) (lf 141300197728441)) (node (lf 942115) (lf 1080987068085829686) (lf 942115) (lf 942115))) (node (node (lf 96216999387271) (lf 3473723) (lf 8707502788712033533960) (lf 96216999387271)) (node (lf 131404458762415) (lf 900815593925050414) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663115) (lf 7084324429206577840156) (lf 1663115) (lf 1663115)) (node (lf 1908967) (lf 1130512367248523272) (lf 1908967) (lf 1908967))) (node (node (lf 47830836371463) (lf 3162479) (lf 7674593210272011567118) (lf 47830836371463)) (node (lf 99517816152213) (lf 954875284275494988) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 131953475354654) (lf 1728595) (lf 1728595)) (node (lf 141303419363537) (lf 1130493676355878932) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1597579) (lf 2056427) (lf 1130534359494672422) (lf 1597579)) (node (lf 55528894341157) (lf 810737553325326360) (lf 6789194542823244169252) (lf 55528894341157)) (node (lf 2056383) (lf 918829991159496750) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 8265060175009817395246) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490069641) (lf 3277079) (lf 140754333728836) (lf 13490069641)) (node (lf 15772016811) (lf 105564055535646) (lf 1062963868517138500) (lf 15772016811)) (node (lf 55531042086981) (lf 1080958478769815576) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 1080980471687053376) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 792713258540826760) (lf 3342663) (lf 792708305771692040) (lf 792713258540826760)) (node (lf 97318524526737) (lf 954870335466537012) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323533) (lf 8264961085922410414108) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742797) (lf 698139315498287116) (lf 7315742797) (lf 7315742797))) (node (node (lf 7896026202252887867526) (lf 3375485) (lf 8781325800401094754324) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 1008923970718318659) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308434414017740820) (lf 954873077803057182) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445818464106941382832) (lf 1071941933398343700) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 11074084997) (lf 9445881521099733975230) (lf 936845489918836784) (lf 11074084997)) (node (lf 30239724199943) (lf 1008889885857701912) (lf 8707691956389057855526) (lf 30239724199943)) (node (lf 499757) (lf 963875883037933632) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 7896071253637961613364) (lf 1826911) (lf 1826911))) (node (node (lf 9887652997285959254020) (lf 3309861) (lf 1130531063778312272) (lf 9887652997285959254020)) (node (lf 90673421238057828838834188) (lf 123156241842206) (lf 9445777909713082318918) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 7822284261949826400280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 1080980472492359756) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801122323) (lf 3424597) (lf 8560181037701221892104) (lf 46732801122323)) (node (lf 16174686353) (lf 131954483052598) (lf 16174686353) (lf 16174686353)) (node (lf 14966907023) (lf 1080980469271134236) (lf 14966907023) (lf 14966907023)) (node (lf 1080994217999302828) (lf 1130533258238197772) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 101715094462613) (lf 89620399390744) (lf 1062930883168206868) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 774702708455473176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038151) (lf 1144031961552699422) (lf 14967038151) (lf 14967038151)) (node (lf 16443547861) (lf 936833944711200790) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9597689991) (lf 17248821441) (lf 891813891691561016) (lf 9597689991)) (node (lf 11208532105) (lf 810737553593761820) (lf 1044931877553078320) (lf 11208532105)) (node (lf 4228243487) (lf 1144037460319125600) (lf 4228243487) (lf 4228243487)) (node (lf 8657838161) (lf 7527136373262611120182) (lf 8657838161) (lf 8657838161))) (node (node (lf 112711552966797) (lf 3244337) (lf 1130538761970434152) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 864785690951942188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 1080987066072563736) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 698139315229851656) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 3408225) (lf 675616914483101708) (lf 117110136316053)) (node (lf 1482805) (lf 131954281570368) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 1144008871808172062) (lf 16174948557) (lf 16174948557)) (node (lf 16175194287) (lf 137998239301646) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946329101) (lf 100066498052150) (lf 8560036930209727168534) (lf 1946329101)) (node (lf 12416639157) (lf 819740903752515612) (lf 12416639157) (lf 12416639157)) (node (lf 14295834777) (lf 7379562415175108132908) (lf 14295834777) (lf 14295834777)) (node (lf 17114783975) (lf 90170355908644) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105589) (lf 1130504672680280102) (lf 77978150488493595035746308)) (node (lf 6510092313) (lf 139647641436227) (lf 8707800033984021921814) (lf 6510092313)) (node (lf 516147) (lf 139647641436190) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 7084369475098456277038) (lf 1827027) (lf 1827027))) (node (node (lf 9731907719) (lf 3293449) (lf 138002668585028) (lf 9731907719)) (node (lf 1044931881714614408) (lf 1144000075715338268) (lf 8707800052675719594040) (lf 1044931881714614408)) (node (lf 1153027620231151792) (lf 900803493189894168) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990885) (lf 7822320312737077985344) (lf 1990885) (lf 1990885))) (node (node (lf 11745222791) (lf 3408193) (lf 7305577260705321746440) (lf 11745222791)) (node (lf 8781505959783715651750) (lf 131953073610798) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921869) (lf 6715398554930970476572) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145161) (lf 1130531058946473992) (lf 16175145161) (lf 16175145161))) (node (node (lf 84023517546404981246148614) (lf 3482023) (lf 936826793187901454) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 1008918479804039244) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 954863182198259742) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856721) (lf 1130500273425743892) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1089541) (lf 1711438234930348092) (lf 1130538757541249062) (lf 1089541)) (node (lf 10773348927598900822020) (lf 864774695634100248) (lf 7674737337554715590692) (lf 10773348927598900822020)) (node (lf 1400987) (lf 864790094165835828) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 1080981569990737966) (lf 761941) (lf 761941))) (node (node (lf 1006739467) (lf 3391773) (lf 1130531063107223622) (lf 1006739467)) (node (lf 26941055131685) (lf 109962102112286) (lf 1062977062656868420) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 8264925054926368129048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 9371909865326282195008) (lf 7047258181) (lf 7047258181))) (node (node (lf 936845489248256136) (lf 3293515) (lf 7305739390291907379208) (lf 936845489248256136)) (node (lf 16174686383) (lf 131953476263988) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 7822284264148849655836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429720636300764741676) (lf 747682759690207244) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1677910037) (lf 3473789) (lf 747678906567671828) (lf 1677910037)) (node (lf 65424633159703) (lf 131955758227542) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416725) (lf 1144024264971190302) (lf 16443416725) (lf 16443416725)) (node (lf 16577896691) (lf 1153006726691160084) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 738671712145571973) (lf 8658083937) (lf 1062946279485440048) (lf 738671712145571973)) (node (lf 10847144907794593103878) (lf 131954482806808) (lf 8707800042780114944038) (lf 10847144907794593103878)) (node (lf 12953559197) (lf 918844284810657864) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 7527172400960118521908) (lf 8523604055) (lf 8523604055))) (node (node (lf 112709673787531) (lf 3227943) (lf 1098992668690514000) (lf 112709673787531)) (node (lf 130303739125901) (lf 16107462686) (lf 9003056057440805912656) (lf 130303739125901)) (node (lf 40136939708425) (lf 9371810764144247308312) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1080981572540874836) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190509573) (lf 3359063) (lf 9445624753240890982408) (lf 46731190509573)) (node (lf 3557187603) (lf 918839882200645667) (lf 3557187603) (lf 3557187603)) (node (lf 999913480043151502) (lf 9371954881531346681884) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1648386740300103782) (lf 1153006726154289164) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 101715094446217) (lf 85771571191836) (lf 8707754996888236507156) (lf 101715094446217)) (node (lf 1515577) (lf 864774701003046936) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 6641611587432091074604) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1062934734277804054) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 1044936279022436408) (lf 10134610055)) (node (lf 15637815463) (lf 864776894858919964) (lf 8560181059691454447664) (lf 15637815463)) (node (lf 12953575599) (lf 6420169582758764707864) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 1080969475899523126) (lf 15101305041) (lf 15101305041))) (node (node (lf 7527046286980976582794) (lf 3424565) (lf 1099008061853302892) (lf 7527046286980976582794)) (node (lf 26941189316623) (lf 918828892922937388) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638077641) (lf 783712100156686364) (lf 15638077641) (lf 15638077641)) (node (lf 16577781927) (lf 738675560167014408) (lf 16577781927) (lf 16577781927))) (node (node (lf 6641530511650192507012) (lf 3195235) (lf 6789194529629104635916) (lf 6641530511650192507012)) (node (lf 64324987412517) (lf 1144021520621748288) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 900815587817930782) (lf 14027399313) (lf 14027399313)) (node (lf 17114718439) (lf 1130517865209397262) (lf 17114718439) (lf 17114718439))) (node (node (lf 990878240020267148) (lf 109962102702152) (lf 828744799372115990) (lf 990878240020267148)) (node (lf 12416639129) (lf 954848892573876252) (lf 12416639129) (lf 12416639129)) (node (lf 1843353) (lf 8265006130714777223212) (lf 1843353) (lf 1843353)) (node (lf 16577650871) (lf 936838892849070116) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 2007225) (lf 1130512369261789222) (lf 1335429)) (node (lf 319523) (lf 878287699444989976) (lf 9445669796933746163734) (lf 319523)) (node (lf 1564861) (lf 900814493138354220) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 7379562416274619760686) (lf 1728715) (lf 1728715))) (node (node (lf 13490004103) (lf 3244301) (lf 138004547862596) (lf 13490004103)) (node (lf 1400875) (lf 107213926793246) (lf 9445795916415010439224) (lf 1400875)) (node (lf 565315) (lf 1008889885857398808) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 9371846814931498893376) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059469) (lf 3195205) (lf 6789077433839769534472) (lf 114908697059469)) (node (lf 8781505959233624260750) (lf 819754092724666420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 8264925057125391384604) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 1130534357481406472) (lf 1925227) (lf 1925227))) (node (node (lf 100615582834823) (lf 3228023) (lf 8707908115977032499214) (lf 100615582834823)) (node (lf 6936804533563976614036) (lf 1144026463994478659) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 900825483422728222) (lf 16309182611) (lf 16309182611)) (node (lf 141303419314385) (lf 891797948303196180) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 4630585349) (lf 70927023792239) (lf 828759098861748272) (lf 4630585349)) (node (lf 15369347237) (lf 900827138058944536) (lf 9002947946860493013028) (lf 15369347237)) (node (lf 1548349) (lf 864791193677463606) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 7084369478396991160372) (lf 761885) (lf 761885))) (node (node (lf 11476770955) (lf 3359007) (lf 1130534361642156102) (lf 11476770955)) (node (lf 26941055082509) (lf 112155286855710) (lf 1108019656671526980) (lf 26941055082509)) (node (lf 12027664485213765386246) (lf 8264952076524132401176) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 8265060189303468556360) (lf 7852564549) (lf 7852564549))) (node (node (lf 10134659219) (lf 3457357) (lf 891787497708224520) (lf 10134659219)) (node (lf 12953460909) (lf 900827140072210486) (lf 12953460909) (lf 12953460909)) (node (lf 16040730827) (lf 9371810766343270563868) (lf 16040730827) (lf 16040730827)) (node (lf 132507057823949) (lf 85221546950668) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3825410071) (lf 3383707) (lf 7305739396888977145876) (lf 3825410071)) (node (lf 93696104730989123407757334) (lf 131956428505155) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 131955086163998) (lf 65426781003799) (lf 65426781003799)) (node (lf 9224480056519836713138) (lf 1130494776001740822) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617319431) (lf 17249067249) (lf 1130537658700693552) (lf 2617319431)) (node (lf 15503581351) (lf 89620666892316) (lf 828759093023277104) (lf 15503581351)) (node (lf 1564735) (lf 1008918476381487180) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 7822338320538517733428) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743109) (lf 3375405) (lf 1153059507275825232) (lf 95117487743109)) (node (lf 130304812916909) (lf 139646432993310) (lf 9076861048134287851600) (lf 130304812916909)) (node (lf 57729796874309) (lf 8265060162915189489688) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1080987070233313366) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190675) (lf 3539287) (lf 9076734907762302648328) (lf 99516071190675)) (node (lf 92487031301390908245950482) (lf 954868685058244672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770662473870) (lf 819749693805658142) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203907735787) (lf 1130485979371716622) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 828746454143238280) (lf 13087408158) (lf 8707908119275567382548) (lf 828746454143238280)) (node (lf 35737953542169) (lf 963853892805378072) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430150809) (lf 7084360466799689891884) (lf 14430150809) (lf 14430150809)) (node (lf 13798732086116386390102) (lf 1130538756467507222) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 13355901063) (lf 3260675) (lf 1071957876786708536) (lf 13355901063)) (node (lf 12416589989) (lf 918820090991370268) (lf 9076861030542101807152) (lf 12416589989)) (node (lf 17114325167) (lf 7379400274593406222360) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1080973873946099766) (lf 843877) (lf 843877))) (node (node (lf 25840603750411) (lf 3424567) (lf 1153051255569743899) (lf 25840603750411)) (node (lf 34637770711055) (lf 1008913530458210348) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 900805692213149724) (lf 1663051) (lf 1663051)) (node (lf 197919140266084) (lf 792718755695558664) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7822230220957683957892) (lf 3211625) (lf 8707691942095406694412) (lf 7822230220957683957892)) (node (lf 64325255864341) (lf 963880284506996808) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 1008901980485435422) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 1071941932995690510) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080563215) (lf 112159850332227) (lf 891795194289618966) (lf 2080563215)) (node (lf 106115288703129) (lf 1144000076923781148) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 8265042159511796252716) (lf 761939) (lf 761939)) (node (lf 9372058511608756486326) (lf 1062939682415673380) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1335431) (lf 1908921) (lf 1130531060959739942) (lf 1335431)) (node (lf 1400995) (lf 774708756306296856) (lf 9445777883324803252246) (lf 1400995)) (node (lf 2056381) (lf 1144008873016803372) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 1080969475362652206) (lf 1663131) (lf 1663131))) (node (node (lf 10268778629) (lf 3293455) (lf 138005084799044) (lf 10268778629)) (node (lf 11745468587) (lf 98960543219742) (lf 1098987168514752580) (lf 11745468587)) (node (lf 1630403) (lf 6715389545532692463640) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1080976073640476736) (lf 1925315) (lf 1925315))) (node (node (lf 97316510998665) (lf 3162439) (lf 8559964864919107715080) (lf 97316510998665)) (node (lf 167130062790702) (lf 900827139937992756) (lf 167130062790702) (lf 167130062790702)) (node (lf 100344827939109294114947140) (lf 7527082315773431414812) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1130538755527983112) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145159) (lf 3342711) (lf 7305586274501646270484) (lf 118209782145159)) (node (lf 9002857884217955877012) (lf 1008922877850550356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1008911876090232862) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 1044920335634071572) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 4630683653) (lf 141304358953199) (lf 138000521003056) (lf 4630683653)) (node (lf 99517413499013) (lf 954870333587488792) (lf 6789194543922755797030) (lf 99517413499013)) (node (lf 4094074925) (lf 131953610326070) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1080963978207084596) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957888523) (lf 3244321) (lf 1130538759688732742) (lf 24740957888523)) (node (lf 90671650296583557193433100) (lf 116561319460894) (lf 9002947965552190685254) (lf 90671650296583557193433100)) (node (lf 14430052551) (lf 8264961083723387158552) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 8265105225299742343240) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3293521) (lf 1098953083654275080) (lf 1220629)) (node (lf 132504104607917) (lf 963877534855512118) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040845521) (lf 7822338307344378200092) (lf 16040845521) (lf 16040845521)) (node (lf 1080994218402152620) (lf 936833944040112140) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 31337759285257) (lf 3506559) (lf 9445561709443177447444) (lf 31337759285257)) (node (lf 105015642742935) (lf 139654084190334) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672278) (lf 131955623100446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 85222218039318) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764852231) (lf 141304358904001) (lf 1153018272033013808) (lf 4764852231)) (node (lf 127005875364007) (lf 774704902311346204) (lf 9076626843361478115376) (lf 127005875364007)) (node (lf 8523358271) (lf 131955623592020) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 1080981570393391156) (lf 2089183) (lf 2089183))) (node (node (lf 112711552868493) (lf 3359023) (lf 1130534363923857512) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 878300894926897196) (lf 9076870070726705397868) (lf 6936768500368374268044)) (node (lf 12101424440460528091144) (lf 1080980469002698776) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040927463) (lf 698134917183275016) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321931657349) (lf 3473755) (lf 9003074032256896827400) (lf 86321931657349)) (node (lf 12282388627) (lf 963877535526600768) (lf 12282388627) (lf 12282388627)) (node (lf 184724396580936) (lf 954857684640038942) (lf 184724396580936) (lf 184724396580936)) (node (lf 16175194343) (lf 792718756098211854) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286299) (lf 107214061830190) (lf 7674584207470803320854) (lf 1286299)) (node (lf 1405158271937314840) (lf 85771570888732) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1761433) (lf 8264952087519248678956) (lf 1761433) (lf 1761433)) (node (lf 13798732086115580952630) (lf 792723704772952100) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 40133852209159) (lf 3350935) (lf 1153022668266995739) (lf 40133852209159)) (node (lf 15637880997) (lf 954870333855924252) (lf 1044936275599589432) (lf 15637880997)) (node (lf 70922862534705) (lf 8264843990133075312664) (lf 70922862534705) (lf 70922862534705)) (node (lf 876647) (lf 1080980471015964726) (lf 876647) (lf 876647))) (node (node (lf 1215997189164187654) (lf 3277113) (lf 1153059509289091182) (lf 1215997189164187654)) (node (lf 91277957943850287122169870) (lf 1144008871808360492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679563) (lf 1008892084880654364) (lf 1679563) (lf 1679563)) (node (lf 197919140249672) (lf 74771354312712) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 47830836387863) (lf 3342697) (lf 9076861010750892507148) (lf 47830836387863)) (node (lf 93091568025196665124454420) (lf 1008916280780783688) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353737) (lf 864790088797028382) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 1130538755930636302) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4362330141) (lf 116561319952468) (lf 1071939182068793366) (lf 4362330141)) (node (lf 12416622745) (lf 100065222246430) (lf 12416622745) (lf 12416622745)) (node (lf 778315) (lf 1080976072298299436) (lf 778315) (lf 778315)) (node (lf 16577896633) (lf 1130537657895387172) (lf 16577896633) (lf 16577896633)))))) (node (node (node (node (node (lf 286725) (lf 16577798329) (lf 1153059504323035172) (lf 286725)) (node (lf 4362313753) (lf 123158389719136) (lf 8560181045397803286550) (lf 4362313753)) (node (lf 499763) (lf 117657408552990) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 7084360467899201519662) (lf 1810635) (lf 1810635))) (node (node (lf 1188989885655097350) (lf 3211529) (lf 138001997414468) (lf 1188989885655097350)) (node (lf 15637880969) (lf 131952335355932) (lf 7674737348549831868472) (lf 15637880969)) (node (lf 869299194305118384) (lf 810731499300306968) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 9371954895824997842998) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731956871) (lf 3522875) (lf 5534689829625983565832) (lf 9731956871)) (node (lf 131403519221903) (lf 900827139535339566) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 7527046286976412385308) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 936833943771676680) (lf 16175145189) (lf 16175145189))) (node (node (lf 47832447049751) (lf 3244399) (lf 7674638246268285353998) (lf 47832447049751)) (node (lf 134702322573477) (lf 963882476215304259) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 864791188308672542) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 747682760227078164) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1335443) (lf 8658002029) (lf 1098969578946330662) (lf 1335443)) (node (lf 10773132750418740527108) (lf 810731500307120152) (lf 7674638258362913259556) (lf 10773132750418740527108)) (node (lf 1466539) (lf 1008901983707070510) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 1080976072432517166) (lf 794717) (lf 794717))) (node (node (lf 13490135177) (lf 3293463) (lf 936857584546742342) (lf 13490135177)) (node (lf 15771984011) (lf 105557613084702) (lf 1098992666072973380) (lf 15771984011)) (node (lf 97926681115943860034904130) (lf 6641611576436974796824) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 9371900858127027437632) (lf 1876069) (lf 1876069))) (node (node (lf 936828446616682632) (lf 3375433) (lf 7305703361494888349704) (lf 936828446616682632)) (node (lf 132503030849709) (lf 963869282075697204) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062970472298815690) (lf 1080963976596471836) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315742765) (lf 698140415009931276) (lf 7315742765) (lf 7315742765))) (node (node (lf 963870386017198214) (lf 3391869) (lf 9076473705580984451092) (lf 963870386017198214)) (node (lf 65424767508519) (lf 1008923977362178134) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509764628) (lf 963880277192015902) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445818463007429755056) (lf 1098963531162615828) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 10000375941) (lf 9445881521099197104318) (lf 1130517867491098672) (lf 10000375941)) (node (lf 56628540203047) (lf 1008913529116033048) (lf 936839987327434790) (lf 56628540203047)) (node (lf 499741) (lf 1008911879311720512) (lf 499741) (lf 499741)) (node (lf 6510338135) (lf 8265006135112823734324) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797121270128132100) (lf 3326245) (lf 1062963871671484496) (lf 9887797121270128132100)) (node (lf 90673421238059478307602444) (lf 123151745310750) (lf 9076861042636729712710) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 7896071238244798824472) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1080981572004003916) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 3473749) (lf 8707754990291166740488) (lf 29139004497941)) (node (lf 132504104607889) (lf 1144014369366499382) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040648847) (lf 8265105201110486532124) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 1071941932861472780) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 83572547936280) (lf 1098959680724041748) (lf 10268893333)) (node (lf 9076626847213796245654) (lf 783709907710230552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650887) (lf 131956428505118) (lf 16577650887) (lf 16577650887)) (node (lf 16443547829) (lf 1130517865746268182) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10134560903) (lf 141303419248833) (lf 1130512370469748792) (lf 10134560903)) (node (lf 15637733541) (lf 819744752848519196) (lf 1062946276330995760) (lf 15637733541)) (node (lf 8523341871) (lf 139654084034686) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695248) (lf 7822284278442500816950) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 6346382602072256233604) (lf 3309873) (lf 1153059508886437992) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 878307491996762156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012103) (lf 9371954879332323426328) (lf 15638012103) (lf 15638012103)) (node (lf 16040911047) (lf 1130484879457419272) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 3490145) (lf 7305586270103599759372) (lf 99516339626117)) (node (lf 31339638579237) (lf 131954280783936) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 810743593928343582) (lf 14027432081) (lf 14027432081)) (node (lf 17114718443) (lf 891797947900542990) (lf 17114718443) (lf 17114718443))) (node (node (lf 85837127663780156267462668) (lf 105564056191040) (lf 9445480645749396258838) (lf 85837127663780156267462668)) (node (lf 12953526455) (lf 864776900026302492) (lf 12953526455) (lf 12953526455)) (node (lf 1745049) (lf 7527136367765052981292) (lf 1745049) (lf 1745049)) (node (lf 17114783959) (lf 137999715696676) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1106053) (lf 17248985273) (lf 91269867536422) (lf 1106053)) (node (lf 1297071879068287000) (lf 139651064135806) (lf 8781587010278994346006) (lf 1297071879068287000)) (node (lf 417835) (lf 783720902826508332) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 7379517380278345973806) (lf 1827019) (lf 1827019))) (node (node (lf 110510650499207) (lf 3326217) (lf 127553751547972) (lf 110510650499207)) (node (lf 1044936279761125512) (lf 1144021518205829148) (lf 9445669815625443835960) (lf 1044936279761125512)) (node (lf 1153027620231119024) (lf 918817891967811608) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876163) (lf 7896107289032050409536) (lf 1876163) (lf 1876163))) (node (node (lf 783705509597364358) (lf 3522881) (lf 7674512142180183867400) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 131954482987054) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710789) (lf 7084333436405832597532) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974505) (lf 1062934733338279944) (lf 1974505) (lf 1974505))) (node (node (lf 84023517546408279848181766) (lf 3309941) (lf 1062927584633323534) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 131955086876748) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 1008906378532012062) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347153) (lf 1130504671472320532) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 872488965) (lf 1711438234393477180) (lf 1153012772662198299) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 864780748853870616) (lf 8560226089090658467876) (lf 88255274414894044026257412)) (node (lf 2056363) (lf 918833289694380084) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 1080987067548958766) (lf 6241820701) (lf 6241820701))) (node (node (lf 5033271307) (lf 3440925) (lf 1062958374113345606) (lf 5033271307)) (node (lf 24741897609229) (lf 109955995164702) (lf 1153049056546455620) (lf 24741897609229)) (node (lf 97926681115943859833552900) (lf 1080959578281459736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1080987068756918336) (lf 7047258149) (lf 7047258149))) (node (node (lf 936845489248239752) (lf 3375437) (lf 7674674271766769500168) (lf 936845489248239752)) (node (lf 106114751783057) (lf 864791194952532022) (lf 106114751783057) (lf 106114751783057)) (node (lf 1062970472097464460) (lf 7896071240443822080028) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873101) (lf 792718755963994124) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13745439023113) (lf 3506557) (lf 792714902841458708) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 1144031961552699459) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 954875276826345502) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 1153059503249293332) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1105927) (lf 8658083905) (lf 1130533260654116912) (lf 1105927)) (node (lf 10847144912192639614982) (lf 1144003925751349272) (lf 8781587019075087368230) (lf 10847144912192639614982)) (node (lf 12685058221) (lf 963880281084444744) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 7896107282434980642868) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049483) (lf 3260711) (lf 1130537660848177232) (lf 95118293049483)) (node (lf 103915728511141) (lf 16106676254) (lf 9076843033735778336848) (lf 103915728511141)) (node (lf 57729796874311) (lf 7527172385566955733016) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1080987070099095636) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801187861) (lf 3408215) (lf 8560226073697495678984) (lf 46732801187861)) (node (lf 7717953587) (lf 918839888039215168) (lf 7717953587) (lf 7717953587)) (node (lf 1071971074081079438) (lf 1144046257217454108) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1648378493627318318) (lf 1153059502712422412) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10268876937) (lf 107212853870620) (lf 9002902902068126203924) (lf 10268876937)) (node (lf 35737953558581) (lf 900803498022076440) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 7084333445201925619756) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260759) (lf 1130533258909286422) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 1130531062167699512) (lf 11208351879)) (node (lf 12416508041) (lf 878307490923020316) (lf 8707800048277673082928) (lf 12416508041)) (node (lf 17114341567) (lf 6641530511643681980440) (lf 17114341567) (lf 17114341567)) (node (lf 17248821469) (lf 9371810780636921724982) (lf 17248821469) (lf 17248821469))) (node (node (lf 7527046286980775231620) (lf 3506485) (lf 1130537662727225452) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 918841537910636588) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399305) (lf 810733698323562524) (lf 14027399305) (lf 14027399305)) (node (lf 15503777959) (lf 1130493675550572552) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822122132367603810436) (lf 3309923) (lf 8560081960708442816524) (lf 7822122132367603810436)) (node (lf 64324987412501) (lf 918844280247222307) (lf 64324987412501) (lf 64324987412501)) (node (lf 16175079633) (lf 918829986595848222) (lf 16175079633) (lf 16175079633)) (node (lf 140203773452463) (lf 1044920335231418382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990895282651873428) (lf 109960827043907) (lf 7305739397988488773654) (lf 990895282651873428)) (node (lf 1515703) (lf 963856091828633628) (lf 1515703) (lf 1515703)) (node (lf 1646745) (lf 1080969475228434476) (lf 1646745) (lf 1646745)) (node (lf 140204310421719) (lf 1130517866685792292) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1597573) (lf 2105577) (lf 936839992360697894) (lf 1597573)) (node (lf 417827) (lf 89620398456856) (lf 8707908120375079010326) (lf 417827)) (node (lf 1548467) (lf 918828891647868972) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 7527136368864564609070) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432581) (lf 3293453) (lf 130852286480452) (lf 84122371432581)) (node (lf 3154485291) (lf 95668450738206) (lf 936857579513495620) (lf 3154485291)) (node (lf 581699) (lf 131951596126232) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 7822338327135587500096) (lf 1892547) (lf 1892547))) (node (node (lf 97316511015049) (lf 3227973) (lf 675614715459846152) (lf 97316511015049)) (node (lf 1450033) (lf 864790095440904244) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 1080959578549895196) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 1098963530357309448) (lf 7449976939) (lf 7449976939))) (node (node (lf 118207768879239) (lf 3252619) (lf 9076861011850404134926) (lf 118207768879239)) (node (lf 9002857885867424759972) (lf 1144026468625399884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 918839882200645662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419314353) (lf 1130512368053829652) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 2483134469) (lf 14093889002893308837950) (lf 1130504673351368752) (lf 2483134469)) (node (lf 12148056197) (lf 918817891968114712) (lf 9076734923155465437220) (lf 12148056197)) (node (lf 4362575925) (lf 900819990696493110) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 7822239241346715402292) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476787339) (lf 3490079) (lf 1098987171132375110) (lf 11476787339)) (node (lf 59926672416805) (lf 112163272884254) (lf 1153056753127964740) (lf 59926672416805)) (node (lf 12027736542807803314182) (lf 1080962876816392216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 1080976074177347656) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161191059) (lf 3490125) (lf 936823494653018120) (lf 14161191059)) (node (lf 11879686289) (lf 918834390481076278) (lf 11879686289) (lf 11879686289)) (node (lf 14966988999) (lf 7527172387765978988572) (lf 14966988999) (lf 14966988999)) (node (lf 132507057823917) (lf 891789696731144204) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759301641) (lf 3408255) (lf 7674674278363839266836) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 131956429316192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 1144026463994478622) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 792718756635082774) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764803079) (lf 17249067233) (lf 1107982275759226928) (lf 4764803079)) (node (lf 12282290311) (lf 85766403506204) (lf 7674674293757002055728) (lf 12282290311)) (node (lf 4362592311) (lf 131955086721100) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 1080976072835170356) (lf 17114603743) (lf 17114603743))) (node (node (lf 112709673787525) (lf 3391789) (lf 1062977065811017832) (lf 112709673787525)) (node (lf 130304007577741) (lf 139651063988254) (lf 9445795929609149972560) (lf 130304007577741)) (node (lf 44535120437257) (lf 1080976070956122136) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 9371954913417183887446) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108257235091) (lf 3359067) (lf 9445669789237164769288) (lf 117108257235091)) (node (lf 12282405043) (lf 954868679756505152) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 864785690750451742) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 738675560569667598) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269787) (lf 94568939913260) (lf 9003074038853966594068) (lf 1269787)) (node (lf 1405158271937331252) (lf 1008889889079164952) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1843415) (lf 7379508371979579588652) (lf 1843415) (lf 1843415)) (node (lf 13798732086116386390070) (lf 1153059503383511062) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1130534360702631992) (lf 13356032135)) (node (lf 11879620745) (lf 918841536836894748) (lf 9445795912016963928112) (lf 11879620745)) (node (lf 1144019871287656622) (lf 7526974227183351070744) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 876645) (lf 7896125297933001785398) (lf 876645) (lf 876645))) (node (node (lf 25840603750407) (lf 3506487) (lf 1153059509154873452) (lf 25840603750407)) (node (lf 61026049777679) (lf 131952939393068) (lf 61026049777679) (lf 61026049777679)) (node (lf 7181279307) (lf 918820090991067164) (lf 7181279307) (lf 7181279307)) (node (lf 1621353597059760200) (lf 1130500272620437512) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822230220957885309060) (lf 3228009) (lf 9445561705045130936332) (lf 7822230220957885309060)) (node (lf 64324987297813) (lf 1008916274136809507) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 131953072652318) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 1130534357884059662) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 4228112399) (lf 112163273441356) (lf 936831191234412566) (lf 4228112399)) (node (lf 12953526453) (lf 94567664025630) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 1080973873275011116) (lf 761931) (lf 761931)) (node (lf 17249001717) (lf 1130533259848810532) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1597575) (lf 1153056760913526968) (lf 1062940781927301158) (lf 1597575)) (node (lf 1466531) (lf 774702703288090648) (lf 9076861016248450646038) (lf 1466531)) (node (lf 1564851) (lf 810743600102408238) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 9371810776238875213870) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13490004101) (lf 3326223) (lf 135250333057092) (lf 13490004101)) (node (lf 11611234443) (lf 107214463729694) (lf 1107994367903711300) (lf 11611234443)) (node (lf 1663171) (lf 7084324427007554584600) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 9371864829330008408128) (lf 1925283) (lf 1925283))) (node (node (lf 114908697043081) (lf 3227975) (lf 8707538817509052563464) (lf 114908697043081)) (node (lf 167130062790700) (lf 918833285130903604) (lf 167130062790700) (lf 167130062790700)) (node (lf 100344237589254090412032012) (lf 8264952078723155656732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1153006725885853704) (lf 16040943787) (lf 16040943787))) (node (node (lf 819738705199775878) (lf 3449251) (lf 7674521155976508391444) (lf 819738705199775878)) (node (lf 9002857885867424645268) (lf 131955623747668) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879364) (lf 131954280759326) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445818464107210014896) (lf 1130531059751780372) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 4630814725) (lf 141304358887615) (lf 891809493645049904) (lf 4630814725)) (node (lf 125906229502117) (lf 963853888912908312) (lf 7674638259462424887334) (lf 125906229502117)) (node (lf 4094074909) (lf 900825488254632000) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 7379562419573154644020) (lf 14832803997) (lf 14832803997))) (node (node (lf 24740957888517) (lf 3178789) (lf 1153030366660919366) (lf 24740957888517)) (node (lf 90673421238059478307651620) (lf 117658683621406) (lf 9076734941847163109446) (lf 90673421238059478307651620)) (node (lf 15503794375) (lf 1080963976328036376) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1080987069293789256) (lf 15638241445) (lf 15638241445))) (node (node (lf 29138736029715) (lf 3342673) (lf 1107960283043233800) (lf 29138736029715)) (node (lf 132503030833297) (lf 1008906378532118582) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040730767) (lf 8265060165114212745244) (lf 16040730767) (lf 16040730767)) (node (lf 8855504637150434525356) (lf 1044920335097200652) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825410057) (lf 3539327) (lf 891794094777991188) (lf 3825410057)) (node (lf 135801968320663) (lf 139654084452478) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134471) (lf 1144030862041055262) (lf 14430134471) (lf 14430134471)) (node (lf 13724904574675183108148) (lf 137998776172566) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617434119) (lf 141304358772929) (lf 1153059505128341552) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 878296495806578716) (lf 9445561724836340236336) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 1008923973939626070) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1080987067951611956) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3457327) (lf 1099005862830047336) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 819749701120606252) (lf 9076897092324469669996) (lf 8707709976289488486564)) (node (lf 12101532526851584983048) (lf 9371900836136794882072) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577798375) (lf 1130480481410842632) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339658901) (lf 3490139) (lf 9076861008551869251592) (lf 99516339658901)) (node (lf 16308953267) (lf 1008911880586788928) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791060552) (lf 963864884028997662) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192058031) (lf 828747553117241358) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269907) (lf 98966986424372) (lf 747680006079299606) (lf 1269907)) (node (lf 106115288719541) (lf 774704907478728732) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843413) (lf 1080962878158569516) (lf 1843413) (lf 1843413)) (node (lf 17114783987) (lf 1130500274499485732) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1188963496369373188) (lf 3449251) (lf 1153022670079524920) (lf 1188963496369373188)) (node (lf 15637717129) (lf 963856087936163868) (lf 1062950674377506872) (lf 15637717129)) (node (lf 8657575993) (lf 1080949682676662296) (lf 8657575993) (lf 8657575993)) (node (lf 942183) (lf 9371900852629469298742) (lf 942183) (lf 942183))) (node (node (lf 1215997190170861574) (lf 3309881) (lf 1153055655428358260) (lf 1215997190170861574)) (node (lf 91277957943849737030778894) (lf 1144021519279570988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15772262603) (lf 131951864561692) (lf 15772262603) (lf 15772262603)) (node (lf 16175145191) (lf 85221278515208) (lf 16175145191) (lf 16175145191))) (node (node (lf 47832447000599) (lf 3195245) (lf 666610814739972110) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 131954818703432) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178546321) (lf 900818886352863262) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363561) (lf 1153059502846640142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6509813789) (lf 117657408553027) (lf 1098960780235669526) (lf 6509813789)) (node (lf 12953526425) (lf 105562780467230) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 1080980470344876076) (lf 680011) (lf 680011)) (node (lf 17249001705) (lf 1107975678689460260) (lf 17249001705) (lf 17249001705)))))))
set_option maxRecDepth 524288 in
private def p41614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd491553cf842a06dc1d293cf010d5176176824ca8b7248ca28824ca8b3223ca2bc909124a20faa2ac47b0639514e4bd86f8a87750ec469545192c22342436c86d1225513e34d8774a89b1aa437c544b8df251269cf8972a88f0bbc126544580d2127410d8131026600ac8d581cf02de02a40f481030255510e13781b524510016029818d000a0212a20c6cb0f561f6c2d885b7245a127403b86ef098a131ca1c84e9245625ec890896100a600d4446943f83660212a1ec3ad114950ee484897d0de950e626394378df250d6356922aa8671b5c2db84b8a863504402b897b285f0214a16c96111190f26375806b09890f1e1e3841f079150ae020811127e9062e02c81f5031550a602c80ad00194e061099380914b08544525427842a0e9c12793bd0df5509610a82ed049a03e4a11c8cd1137265c44d54218d421a54a0fc5c909895076009800f033d506e00781a0914b1b3c02f824e873f2624452439b873e105c1cd54198ade505e32a8672a68319743b08840834f11d49a041a3834e006c0d1536d8fd24db23a2c4fd0a991d0609a816c8d171d143458740a82b0b0ca09c9ad11b7263446d54118d9a1be29bfc37326fd503e23883c0a81b1a8c015540b826a0682a04c6890d161dd297ad2f505f9501e484897ca78f4f1c37e54058df2500e43689728457084c01b82bb045550063de83dca7ff04d40b953fd82d60e629fdc3fb072d4fe6059810ea7ef196430f53f5816603aa9f9c34b274f104c9d389a4a7d7056c9f5425f8dda097a9f8c6030c0e152a9f7c401091d26fe4df89078826244448353ed876223d64dc899f11e94fae31f92e6a78f4f1c4b941f183ba07c29f4c401090d4f9e0f081dd01d116362c687b4a7cb087414f802aa7c72f0c5e081ff17ad4ee602b93b8a7c30e9c12753df88da121a9eec10702594f6e02b803327714f66442886d90da247425b53d7803a1a9241fc6db096f125c25b4305860a20fc3ba53d58c2615329e9c49700c612e29e8c21b0dd21a929e7c24f279b4be444245c38272170c2cb53cb8caa15329e4c27b05b94f1e436891d096d4f1604188c191824f0e4d18886a78325dc472c99711c94efe37b824d277b4be44b9493d92c224f29ddc9a111c124e69cf8938a773125c25b8083276f24744d08884a76b136c2678f04a76741e41b88fa8a76301942a653af8b3e4eb64d58945933e25129d5cc4917e607f460553a98d4a208c3d8861ea74f26d448053a588b2120a9d1c43b105512ae24a84aaa743125c259539f934224729cec60b0c3a14a29cdce931b5608046695399842608aa9cbcd2919ea080463a539580ce02a28ccc1b9036606fc8cc5393978607f45e6539180ca01ac2a6538f97aa2f2c0c38bc2a71b01bc9c3538ba7163ba40d68ee4a71706e40d98f80a7131104415538780ee15323d7c8230f5d4e1624a86ad09aa12aa9c1c4fd0a511ebe3d7861ea7030dc4357803b04594dfe10a805f074a0934078c3d91192268447c40ed81da004407847f39042196c3f98844a6fb1114395882ea6f3195c9bc537b8c46199a9bcc82110be4dde237884689233abc4278eda82ef140c412865d0ece211c210872082e305c40098176891f124420a848e90e30034438886ea6eb20843ef88450c1a1ed29b9c9b312c54c76191931c9157267c455537188ea21229b7c6af0455231e24e88c6a6db11cc421536b8b8e13129b4c6c90df521de47c88fd10da21dc4c9897926af1f6c33c86f88017002c0009356a6cf0d7c219536586ae0f0a47dd35911f54d8e4d08972a66b077499a5361826a0692424c82110914d7e4c488fc931f4d7437c498592e621ee4d089848b9b21ec4c745378a6614dc2e6861e9eef3ddc7ba861ea6bb4d644ba535b92c224629acc9a31181231e2e484e1098921f643e88c68173078405c53578d5a1be499384aca66b187c20e81f2916b4cd445a53558c7213f42b18528a6a708cc01553518a7614e4188534f804206a29a6c21b04bd4d2e09a819ea6930a741908310a68f114c0f7534582d2056c0155343a08a14ec81f41ef8c7e07ba998c1dd26614d06410865d0ee6211a99fc21b0dde097a99ec44d09194cbe48b8895932e22524c0c1dd265d23c64cb89809107220c478533b9346245299cc00b00021ac439684ab266f26044cb8916929b26d44a648d79352235a99ac9b51349254e4b4895290ff21fc4a8533392a625a447b53318c824cbe22681f0a65b24644b088c49163190445848439042210a995c00b00021ab425593298df24c9e48a89a312e94c6e194931aa64b23b44cf89aaa6470a741865321910226ba98fc9b313494c762258486a6370ffc243531987ea4baa98bc21d043e10ca98ac29d05c54bfe22b92fe915b26a44565313a60e120a988c231089e0b72987c49f0942187a986c34b06f54c2e2c385bca6130a742278432a60f269c486530599ea32346bf930388a2057c973530183e207b42288172a5ff0d2c1d852fd8c6a20b297dc8bf25f3268446452f7937e120c487c883121d25ae436896b0d0d4bd641c92f39376237e4c688de91bb26d446e49a79352269a978c9b511694bbe4de88b792d222da4d9c9b513654bb61f992eb8892121a974c68712e626844b548b183ba039422981f09103220445841ef83ba05840f752e783ba07ba972c721085a187a971c5030a95) (ReplayFast.packedGroup 6 0x4f84a1c92210dde1312a61c0930dd6154ca1c86c90d9e48cca619220a98b08541275467911a2584468888f121225f4a60849d0126477448c922100ee1bbca3384c528ef51dc91b4919842a1b3c48c5467a9821bac447890912fa12740498077098a519ca1c54c1a45a5304491896112f65312a60d12100ae5302a62c093286a5042a61c30304bd51e60e29478a8b70854a4082f728b5097e039821b077e097aa60c093297f1b3425b535792fa26749ab54b5911e22a400254678cea1bf2a23c10b00554d8610a944692a316e43008951133e256a48ac6cf0715226635686c90ded1f5640692388007448404983170de60a34149881b101220541f78405247248dc91a86cb0d561eac37a897312f626844b08899123a264c44694bf245a127403b86ef267e0ba448a84c7098a16c42e487d50fb6477441a80532466151c8c180ff01fa05ec001807e922b01dc04992370d961aac37a897b12c2223404389150b92519a48ac9751346245404986ab2456125401a84ad0b3a46aca5a805326c24772a5fc0930d96125c2698057097250cc2d891dd00e6069409a94bda35600c40dc8084a96b00d4a4fc97b291325844468082a9074c9ca0854778d9650e2a36c7190e75501e44794070ded51aea03888ea45f1dcc9b84093a45e2074049499ba79a01fa490c8d30d0e24244b848f980ea520a2d4c5a90c3d15162a2861e8aa7127403a85cf0989024e91489212442154c91786e10126131c24e88f900d61314a3685b10dbe520c91b91dd0db2017c408899b246923e649092212452154c917912128d601d48ee83a5036e522491b805527c223244d088f907b6205ca3b5489900a48baa35d12112424884914922f0aa61b8424e8093098e13142d8946d28d648d4a2f86df246d51ae408922ea8bf0154a4f523188fa0f6a490d22f2452205c490827322412486917855300ee1b7c91b948323ba0ea491c8053245e154c03b945f291209b4913847d00fe48c41ed48ff92c223fa2a9d22f28d6154ca5a912100d2488403391dd074a48b436d804f092e48bc4028811246e48d42db87ab0fb624844cc54b5a96a48b2a5dc1bd06ea03c24bfc9a312fd154e917881d0aa552e627e861e8aa748a4916922f296a4484a5c8285244d153e2a7860f0aa552e69178811246a205c91c8805246e52eca5c9220a97711f43d586d700c60e9c9f088d3119224244d0899d11f21f6c1eb83db0b6216dc1ba81ab23ba502c8d554b984e648baa5bc6b50b3a1efaa5ac093099a48aa078c3a701e24f82490c989124212eaa59c0fd2963268444c4987932e261aa43c2b90d62146ca4354afa7760c6aa46c215291951c646489a111f251c24c5c74f11a624244c554ad90b652ae32b8672a8c30ae428d80c6a8bb19749874901936a2404209523191fa26244454093a45e5184049881d00ee488410a806b224201d48ee804f245206dc1d2923128b9526e46489a1110a021a918c07500d601dc91091212452013c038918323ba06dc00f93cf0db248dc3fc92350ffe48e41d2949b244e1b5491987830dc2007417492310fbe1b843b3870b0d4948c63ba8719104e48c2a4dc21505da517604393cd0491393e237885d0919024e9179461103a024a1c5c21528b9024e916838b00ce01a40499221245247741d284f1100a526a049c06723ba024c727438ba45a4484914804f071601cc910945f037e51621c5d229092e013c8ee8805102248dc91a86d70b6e0ea4a1987ab071552a635d87190eee1cfa25ac4970969529e1d29462a94b073ca50c0430151525e38980a8a8af018ca2b9462a8c35184890922f292e0a1c91486e1093a13ac2628273244251b4a4194a0a947508c07e54a184e6488491485b123ba017c4028811246e48d4a4fc6d913374f843d587db1336234aa4ec7ed078d526e1e39499836a32eaa4bd461224248bc143922d2452201491b82732442018c9f09457a8ae234aa4ac1010055393e9148805102217740e79237246a0e6c8d585b706ea393aa49c4b7123f03f444d891ea92318fc0f6548fa452489c23d8cc1090e4bb42268c750e8207948d5548d849a0c749ddd3bb119122864d088a092330e94127438b924624643ed438387160e0c2195459a8b20212a45c4fd0aa14f8610a93e0a8db0e9c1d2946d246d52260db948323b9521e38b872c8e9b20d43a6548582660632a41c6e1093a139ca0f54518d2e1a64015536b892e0eb4a19946328a2248a36fc49d0dbe139c9b554818da612daa3fc057096d51f63ef86a4a8f719d49dc499b921226724b6c9a312da1a1a48cc961133517362e68918a8f306e48d5546783664772a30d22f28c2519aa3bc47f247151d610a805527c31b649f040898e321cfa043c08700020222a39c495006a12b20e2c1c526c1519e917922d28be2014a33547188f60f6aa37c6db277151b62e791dca8d30a9421953c38a8e04b23eed3c312291f663ee867f0fb15186370849d09ce13142e485c723ba48dc0299461111e2234442890912c226844ce88d1114251a491082150db20eb412754698dc2127427384c50b8e48dc2e491dd28d20ea41389228a8d351a4a35c81d245151a6370849d09ce13142e491dd00a6171c91b85b1036e063ca3487db0da248cc2a381f5230551a63d588112469519e91b94658dae4ee2a31c2150db6093aa30c08328bf)) (q (ReplayFast.packedGroup 6 0x23fa4a4c96912cd24de4b48948921325a449b489f9212227a447c909111d23a64b088e890f3258443c492392c2248a44ec9611139225e4b08896926b263449a4929931a24a2476c99f11d923f64d488fc90eb26a443a4931935224c2481c9b5120523ce4da88f286ab26241aa493b9312266227dc99709f524b64cb893a917b265c45e48939346224a435c9a110d51a1e4b88686925725bc343460192b61802482c95d0c01240e4ab860091ff257c30048fd92b2180227dc92b09f523a649684fa8827241420948759206104a1aac8e906a9003643a800c90e721cc006486b90d6003243cc8790019234e34d873c918f0774a4848a980ba5202453c0752841228e0319462879312741e4458d90461632115c6b30455170e25085c290ef20849a0483f80c620fa437c46d2639211e4109376908b01d4463413b83be04ea3dac8230f690aa610e82a89083208442047f3904221123ecc821108d07ae0ee81ea83db07740f641f383ba07ca120c21904811c864128720898b12742624363843e0d8a2cbc4a10b2d1f5622392fc8aa7197491744b38dd6154a1dec4730fe5063e03b933e81570bdc049c21529460932008c42708420f0a001c3bd098e0044916849701261b3400185b10966248c4b0897b0df5000e0498011245a1b34a1a83bd098e4f1c03192210156000c13792290df225e44c488fd2456002c2cc826b244e027c0c7806708f61f548d5813502e606941b283a107ad1f56008922d278e018c910800304d6489c137922908f6024c3669435077a131c05586f912f2262447e818f03764d5c1ed43bd877a16c4008922d012650d4a5a86858d9a125ca2584b2877b02ac008922d278e018c910818f0006019c02e918303460ee491483bd04d61a1404c811122d6502c8d581bb297a523a342c00301560044916818f00ce024ca5291ab245606ec2658bce831f000c0e480aa8023063c24e80030156019ca0f80ab0b92024c91086cf042a063c24e80030156019c26286e7246650d40e4801124520a040d1922707420bbca1d824a8023000c05581c9286a063c033849d098a1b9c91983c9246e024c91086cf042a0e9c342918311a6092c17482ef244e045c0548011021d1a1604986cf00b650ec9f042e787de068a127c6cf042a51dc12740aba3ba531c91481b5298e48a4001897d23ba024c055806100b248b48c1826b244e151c91986c905ce50d4a6592370dea25cc4bc89a11312264c47e923885cf47740558061245a25f4377800300d20b9c24e84c5298e48a41d485c7246d0b9e8ee80ab00c248b40c7c4e9000502ae91594c72452000c9e394cb246e47741d4897d0dde01a443b84c7093a13142d880ab04d6489c173918303ea11ec0c783db11fe229a173c97d0006531c43b84c700d209ac021809324524f1ca65923723ba0ea436586ef093a13142df94350cb216c47f68fef0a82187c2d59445224102ae24a8093298e48a400193c7299648dc8ee83a90d9625f43778069093a21dc26384c50b7e533c2d8821b1fda46ac099803d031a228c45489a3121221bc4ce87db0fb21a143d5800d246a02ac1739183285245ac020802b027607d41ae8c8885cf000ca6592370a8e48cc41a87d485c30b8420c82e6a9a3181c2a85121a2421bd2a67d3c712fa1bbc0018069093a21dc26385dd098953363b287a0a98f000c137897ca24344840c6497da3ba25f491054c1822e043a33bc6770de925f6001805f278e024c36794cb246e0eb445288d391a624244be94350dea024aa20c0ad01f921de8ee944110ed510e084812aa883000c9e394cb246e50d404994c10d9651dca1e48778126000c9e394cb246e1b2ca1a91dd245251e491094c7000613a4035849d0dde13142d894cb246e0ea404986cb286a1be443b89731342264c91cd441246a000ca6592370752203491c847d28860f6aa65c4e9093a171c1e453638c06181c2a648c98d9a23249b19410a9835304910491d9212234a464c215092e232448e824f09720e84a64c5b10349531e1359226a86b50d404954c389fa14b29e3c093245a52d49e353bf842a0bbc9df53c7a45a024c366849724561ab49e354c184de000a9b8c65b26e1500e3669402a97b024c91694b5899648aaa3cd3e128ef4ef437c54399002123aa1bc6ad0d9a5012890c8a112e5000e890809300061364915541f8dde507a9abc3a10345250e4b2888d9352250a1ddc21b051d097e4b0888d010d000e00192272242024ca60825f0b62171c2e4923723ba4d5c91494370776242444788a9287150de1d69436a87306cc0025357875206dc1dd890929690eee365935684bf000c913912104be0eec02a943784d248821ddc25f29824484049947723ba50dc1dd92370d9650e4a5e5467842a0bdc126543980ea024c0e283a10772488410a94c3049d0eeea1b94c128ee477403a825f22420eeca3c9438a86f024c4479467121248844be86cf286d12b624a84aca987234c484897d0df21aac40a9234a8ef4484a3b81b3287151de12f8093111a25844689467244250f44049236a8cf097c0018269244d097e914825f224206fca1cc0872241097ea60849d0006489c8908093111e50e4484804f00aa014c028897d244247748c186ef0602131412f9476a873530424e8003244e024c447888d121225844be88d128ce01d4a6192370d96) (q (ReplayFast.packedGroup 6 0x49d409892530d9e53ac96394f70dea25cc97c891529da465c02f8547243e4b740e485c905de4d5c12554f78d5a4ac2a76c6cf122a09348cb82ef29d953aea7592b0a9e702b4a1454eb8262494ca41c0630d9e1ab42659404826309cc96d8131098e13a427792c725aa4ac4366935da90645f4a1b805d232e53dca79413184e64b6c9ae8265247653ac1b9837125be476402181cf0b5a4ac40b98135243e548409892c6aa43132c0309436aa3f2514300413184ca48eca75837123b2010c0e7935d06e64b7c2d68173026a487c09892b100d2529413992db134616c4a8f92d509aa1bec4ba89732676228491b917d0222465c0da818aa9d709cc96d8265247653ac958535da6ba5484a91c81125b55486958836529d653ce132923aa9d71ab401f93f7045a4b1c9ac89750df61bd426a86c929e54d761b28069079a4b7c132923b07361adc0e7827325b653aca529521258e268c2e4951f25aa4ac401f84d5045a4d7437d551fa43e48ec65d9275023e14ec8be82e1232e0ad4a8f5521a47609cc96d93f72561547e0da81f519054fde01f84cb27ee08b2a75c4c709d24b1c9589411007e53ac4ba53c186364f0437d551d832604eaa8dc27f24754fde9ac89752821162e2c593f68cf702b415a803700b2084c09981e5018a224444b886b118a19ec9cc5519923621f41165517850e4b6aa8ac59902e5544e1b893812a2323ec1ee550f80b60bb4367948ca9e753cc96a550d8a7e4b52a85c2ef29da4b1aa84c6b927324cb42565507931e255aa82cbc7179a0c645e255038896121ca7ac42105c532ee65d94f4aa031abc4c754f38a724b7265dccbb23b20a14140827725b64a4c91d86cf29331abc9c09463a6b225d437a4cbba9324b1c03584e9294a048c14292d525b632ec97ec4d5256132eea4c92c700d613a4140929304d6494ca5283450656518c8cb92fd25ba4bfc2e4921f036a32eaa4cd4f528c6465ca4c812325aa01740e78285050209dc04692db252648ec26786af189e487c09a88c8a933073c135925329e652941408067050a4a4c1e3921f25b65264a7dc4cb256152661d29498a9e74ac427892db28c6465c02e84c7286d53ae9ac822c997705e413582810142029492983c725260e9465d5463850a4b6c958946309aa132ca7d5463a56209dc91d828525b653cc140929304d6494ca3194eb00864b548ec9381117e523ca7c54fba9f24b52a31d463050a4b6aa79c6cf29e9518ea7d917d04d6494c367946325aa48dc99d897529e5518e08b826b050209dc91d925325260194a8084e528c64b1aa80c6af0d9e02a4a8091d9131e4e02a80c1c3243e017ca2dc3a528b553eea7d92d504d609dc929923b0d9e4ac426a94f6a9ff057c22894fd8c824b9aa7dc53f25ba1b2413b923b256253dc26594f98a764b1aa7bc03f0d5e1bdc4ba933b26b212ac9cc8507055650aaa7ac26b24a553ce13b923b29e31abc37c54ef8d9e4c02a76c54725b953ae02085a922f94d063679340a9d34c049584531877216ac0c7452b8a56181c29854e78db6018c1779232a9071ab4a419236a9cb4e0c27e94e38c06152aa70c3090dd24d322d5c251034516a69b59236836316ac2d44189826606c40c454df87d2121a166c2cd0e3a533aa6ec2c511b6104a48fc05d11520bc448f54db86ae0e52152c2a50d495366309861d0a991d3e178874ea9af1aeca3654d58962153aa69c6930e751c7e38f94cf816a0aa2a63d2370a2e1bf2a5ec50912054cbe35880ad00720ae4063932f095552ee3209426a96b14549c246fd8dfa156aa53c4730865528e02f8918a6834d0448a549192e6523e9cf883ea90320fc9cf8973260151e699d89750df5518e41f86ad273e25cca08545f92f61beaa2dc6ad049d511635586f8a46f00e491b54358d6a12b2a19c6ad131903fe0fa80fea47308346d440ffa47203faa18c60f0ce550a61768092a84f11349734c4f874a515a61bcc37030e313aa12c21b0055508e2ac8db4a8430d7409d541f8c8207b29e3c67509551bf649689168df71bf433a86faa77f01ac4d053bd9fd23fac30f537783a60a2a9b7c51709554dae9939300a6834ef4980533fa6021ab401e8975267612b248ac05b12294c76367824ca6031ab437b52ff8dce131297ec2f71c454b964b986f492731b3425b89390ab948e6a118248a46f145c9c2523580ba2492919c91d107d48be385880510221ed4352522d8c1a18542a6522b826221c28c1d18319a548a6064802aa44f2194247522190ce123a8eec63b08a207c28d5c63b03d902ae05680aa924b20fc36d82ed123b249448e824ca30733048b5c863091d448635486f49fdf19942484fed8caa1d124daccc9192a07f463e49a99016123a4d1c6ef0989268637084c4933f03d4438499d80b650924ccc6cf284d265e269943093270774980498d8d9e4efa4c4c6cf0df525f6367947892e31b4ca2d40f180aa03c24b7c82525c925a6028891492cf0e9ca2f496180aa52ea4afc05507152576031936a92b7125ca19495980c6529a182c7870609255e109936e8453084c114422f842608ba113c213044d08b6109822c83cf07640f344a7892a129a254c495095112be24a84ae92230f3c97f41f983b607e2124c215049112e624b84b8849b0854126424b842a092a25dc497097522e648888b89167244445948ff92d2) (ReplayFast.packedGroup 6 0x49d497e92530d9e03fc8af8031232e0144a748083285a25ec37c86af04ea48eaa91d2fd24a603fc8af8031232e0144298891511a250b403f8083035e136c269921f25aa4b1c3738844aa431adc1bb807f118208b297ed2b12a424b6c07f915f232e0144a9192df2a9203fc8af80352a6e221c9ac875325f9548ea909522aa9b04b4076554984e24a4aa74c0ff29d2457aa90d54d258e548407f915f232e0144aa492b092a3191c2c38950aaa3253c2dc554daa9a4ac2aa7c4d32771553636680ff22be134ca5955218a6203fca90915eaa971abca945549806a551ea1f8082aa8b11ac98c554391ca0c6aaa0c6af29ed54fe01a8084aa43136ca2fc53925a950fea16945ea80f187c09b8596a5bb1abc364898f2a511716a038545805e01440414531aa4250fc90f85c50a6245f496e854525b61b2407f915f2a7e015402b9253258e550496a85a9256155063778844aa7f171407f915f0a6245f40178082a87f171407f915f0a6245f40178053287e54862e292dd0a8a548496d553d805e1b24a7bd4070105171607f915f0a8a53a496d45bf8b8a16fc30f45318a8a4b6c07f915f0a6253a626c92b08a634b742a292db0d9203fc8af94e924761abc29886f704bf097c4bd4cbb8a0e12aa298c54525b653a491d86af25ba1b24298940729ed14c60d58cbb258e03fc8af805300aa487c92981bf2526172429854f7a9ee54ee07f808322bd54be3208526aa4350b44bd9368a9d354848ec92dd0a8a4b6c36480ff22be06e4a748086aa43012410c94f719764b1c24e92dd0a8a4b6c36480ff22be54bc8cb80b300e200ac09a921f00a65482a97d4f701fe457c02892dd0a8a4b6c3649521810653a6a16897b29d154360d78084a9ef03fca9c915e997703fc8af805725ba151496d94f70d9250122a2c0ff22be15149638cbb25ba1514963950d24ea5484a739252aa434b742a292c70da603fc8af826727b648eaa59c035277151de2908751926a24122a2c0ff22be151402994768a8b4b74a86927501fe457c2a291d9006252cc03f888525f24d84929888726b24ac43a892fd84ce48ea3a8c0ff22be00c435c822d2a4e0ddca9745458ea214ec96a80ff22be4bf4a9c8544a5fb03fca90915e8a8b543493a92dd0ea214ec96a8071093a03fc8af8083110a222497c88e5125a4d84929821b25fa45f405980470a8a00ac09a921ea5fb156c28b92b08a8b05e496e950d24ea4d84929821b0ea214ec96a80710dc21274059804725fa4d340158267026e0d741388545078a105421082df0ab6141c0774545a1e643c40f485418a8215129b0c6d526c14bf6a86927505d20c7423d8481252620649704751aa1a49d496e80ff22be465c3a8929325fa4be4a99827124a54d5e2ad892d11114bf63a892932a7603fc8af8051110a020c03f92fd258e03fc8af88f926ad54ee07f915f006609f491d475181fe457c3a89539806a4ac2a99c6d512bd1d4e1b995328ea3543493a92dd05e203fc8af80512a6e222447294548cfb1d4433e8752aa6f03fc8af808300fe06dc90f88f919764b1aa9ac6b9095553e636a802f29f154ce35b822caa631ae49b7552fa5be204c949552d8da654ae01793b889ff13fc390552586ae0f12a8bc8fb07b1543614192932a1a4b7413692530daa03fc8af805504f248ec01995172a4a093417b91970a764b1c97e9458aa4b03fc8af80331335545e07f915f25aa545ca90c4d72561545e96e826d24a61b5407f915f00aa09e491d803305064a4ca868085110a4be4a75921f291e23e4963550d81fe06fc8af54fb8daa0154a7cc2f701064f3412654b381fe457c0d7947791f2487a9dbd4b311094d5e0d9921ea5fb03fc8af8cbb899a4ac2098c05111524edc04040ffa9f204c4963806b008203fc94981d309d202a408f92d5050e4b6c65d927504de494c36794f70222465c48a92f912e64bf437b413181fe4a4c09886cd2a2d04c607f92932a2e53ec65d927529ee04c4034925300ca465ca3b8914826353e402080ff2526074c65d9275026202a4137811f0222494c96a9197099e48d2098d4f7098e13bc96a92b12a1604c49ab8972a9f303fc949826f24a632ec93a94f9243e017c14392db0d9e09ec91d917d006e0ad44ab88bf25f20e2c8cb824d05de4b749ac897529ee151c963950d2a17133c37b54f9a2fa03fc9498cbb24ea09ec143826f24764b6c92986af056a1b3ca9488bf11864d6497c88e512ea24548cb94f925aa1bdc18d84cf2a1553e627781192a4253e29cac1c92729546e0fa8d86a6534ca4255535d80b653ca9abd48f24a504c626a935c81ff32ec93a813124a64d5c96d951b0db61b5496392dd11f2151c90f919700be0e9417680feaa375494a8d5529806e0ad49cc5525aa4a48ec35c92b0aa4b4d5c13f92daaa374d5c96d813124a6549490f94eb11964d64a8d92b126ae4b6c01f822d06e6204496f5525a6ae4b6c65d92750262494c0e488f9258e018ca9291970716232c9ac92b104fe48eca93803f23b208b4021813506ca0dcc0b985ad25bd549e01e8371045954969ab92db11f24b1c278813124a65494a90c06300ce072465d9275015200b40228041247645f415a9399117e4be49cf88a307425482a92d2b109e2044408c917d0a564b5428b84c90e1e3adaa90c1a329db16c425d54eb80be0e94a6253579976)))) (q (q (ReplayFast.packedGroup 6 0xcf4727450b83b655748c19553198256d445893471d163a3431585ed1d2256743258e3f187e11043de8d2901b2177474785870b4625044a28903135620c4287850b0a223a4c2b99178ab6b17b469c55b38ae219caad8c7610fb156b606a95acaaa7554c8c18d390bda4e5aad7c231072956b6065802aab53040c05c55a7866e08c414455a586ae0e62ad0c903128a14242cf558b91fe26baaa9d55d23065684aa9955b0bda557aaa9c8b108a6081422d81fd03b6563cac58cd118a23ad40f881eb268e180c3048621027a057c0ae81531d7210ec72887bd2b4a20b44d289ab25e226cc46e88ed2b5211ec1e78e7301420cdc09280f32b4e24041be82952aa5569e22981dd081e0d24ad3843308e211cc7108ec105f2194441b824303f21f34ad5c179078d56a621d882d1362243c4d588ed2a760dfc24183490696088418b8e7305ba569e21093e5032a095c1e055a59d7239443de884b109e11fc2408ec11d7e0cfc92d925522da145c28d925724b21cdc3bd87cb0f5a2102ad0d55d2b420814ad2840519a15696ad09183080a4e5caad955eab47120c983882eab43460caae8405198123d647a8836ab3f0374097559d889e34e40af959c9a5304f40a78d2908a656760f580d9187d54ee220953b1059566e31d92e6ab331d8c23a830d00de0c42aadc4532ab5565e3b2830cab2b163c09d555b8c764a4a69cd55b1a52081469c558f969608145be558398a207fc5f4557f82be0e62a74c231072d4e26225832329d1460e8c19583230655fc225884b0806218c6298ebf067607fc2438d3b084211ac0f780d905c60b7473a8ebb03d61c8c110813d02be394c1a584410f7a563c9c455938ae604baac8c4c10d49563e4d588ed06f9563606c81eaab1734e406c8c50ab130cf4ac3c8632b0b100c24755838806123c19e833b18a5555631a9554ab0315c4a0b557fa3062194201957d866a123aabdc13d073555e60b28398aaef02441495183aaba460c669557588424c42ab8c63b2ac5460eaae9182aacb218c2465561935e25243335183867a11e42009182aabb06ac10081fb04065574ab29561067655c4aba8d3901b245ac19d8863091a108419d8573279155d619d9573880248829e4d3c9025d55c675f833b2adf21949f7556d90ca55ae1fb848eaac34e5cab0863b1d2155a6237956790b21232ab2c1fb17d2080c628863b040230fc629956390ce5062ab0d55d272e4a4c61f955f980208045e7555d8896114c9cbd3972aba081c0fe8c8caabb33040fd8d94aab707fc0fe8e90aab3504c15f49bf8fa60d2c4df43eb88d60fac245555788ce11a46b65555869623baaa9c22105b923be22087bd029e0dec47788ed110226ac0f3883101761c8c171553ba64a0deaa9cc16b25cd54de71584a31c45548e4a2859e937f26fc41d5517865e53a6236848ca8bf18eca1353bf8fa620da975c43d0c56030c96dc14f03cd4b561ff92c78682123a958c95313794a4e06c81f0a4eb0b74150873aa4a711ac1ef92eaa4770944185521f8c7626028f0c63b03e1448e23583e90915444e8f0912300c601848895123a3c2448c02f9118a3c3014c02a805723c1476635c9528a2fb070ca05515f89d64efa879c75306e6545a298c05100fd06260de95271182021a07fc0ff22be54e487985310312151c96380ff22be14fc96a84d1243e020a879c5310312151c96380ff22be14fc96a84d10a86152490f92db21e643c4443888526764d649cf883f096e494c33a821b00de09b4133827124ea48ec949952900664e64116917d05560dc405991d9008e4ac4255850701de07a4987861f026e00aaa1ac6db04994f6e9e29528a43f14c40c480ff243e457a96dc1890a6203fc8af92db243f015c90f52db831214c490f80ff22be54e407f915f25b6134c36693d92a754bf603794e085fb1abc0198887110a4d6497c8957045a4c7421e829705f94b8626986cd27b5104e01993c52a950bf63678055263a53141a5845f05fa237c20952df8d9e53c290fc547258d465e2ce9434933f00d44cb49198d9e1be20c4d2df01fe457c8cb8051256200d4041942d12f624640c4930125b5062640e81889233062497e92530d9e207496d4189a52603fc8af919725fa494c48c81bf133e062490f83a503ea32220c4d2df01fe457c958803525fa494c0c4946f258d062648c899f031204d403a85c90349267e07f915f25be465c02892b1006a020c44292f925fa494c1d083c7298a228c4cf4919a5264b7c07f915f232e014495880350106221497c92fd24a64b8490f83c712b20e9448c92c725b607d42738d88a5c3071c0c452df8a6203fc8af92b1099a4b1c26b945e85eb060443842f38d5e00cc3678051110e22149ac92f912ae08b44b4931d298a0d2c21e82f305ea0f7648088d50585062697e925301fe457c8cb805123b200c4a749293037a01fc0c4921f2a6e4bf492980ff22be53a494991d90062465c02881bd00fe221497c838b24ea548c96d888726b209e491d875325be0f74405847f25c1548ea9192b0aa9324044d2882aaa4753a494980ff22be4764018919700a206f403f942d12f6548aa9bc6db133f1b3c96388f925b5062644288a125f2221c10a94eb074a04cc3408249133e0622a91c4d926010f76445935f01fe457c0de837107b9089e1b88226a9d3476440e92db2a46) (q (ReplayFast.packedGroup 6 0x2841a2812e9bcb159c9c143139bca11143958312ab631b141204e8f87da095c144437d858a103c1be4e8d8bfe14242d04dad8cb2130c2aa47738ee60c3a2c2c4750a431f9c32d87f286273a4461f8de51a72563c6d68e930b0a0ccc290855702120284096430f8626108418745218c4a192c0ed852126fa212c42681a71d29148631289a5135a240c49a8521017638fc74695dd1096213474a876308ea161c3ec865b1d1d38fe0b088c68b0b3854312864b0ae616149be8da52bbe56c4303841525ce07bc0af8e8d0f7a38fa2c2c573052e11945a481db134a4bc448189010b0a0d241a280a1025a04bc07981070206034c0fc802b02f2054c09d55b190962134aef8e950c1e56c2975c45125d536b661f8d3909ea57847468161118e02ec0f78419082a3a446f28e930c4a15ccaef937d135a236c6d68e152bcf04243b28333062157862ff84f51d22189461f864b1bca34e4af08e930ae6577c9be89ab135a251446d95dd0b3e168428687b70f7a04f471f83fd08a20e6c97382210c060b1491c82971c29579642a87e710ed57867488c3f0c963794af08e92abc71f9c2a955e18a1213d42b995df2bb936b614b8dacabbf212c4268e950cba1d8443b854b0aa21f943f3807109895776312956126f9576e14b82c2abab1d8c75d558384a200441864ec39096560275dc4750fb1394e31d93029a53036c0f64bcf8a16056c5e783ff1a52574c6fb4d2987fe3aecae985ed07fe3afc72981ff0892314c69d834125aa34a498c4ebb9d7621941ff8ec29d770ffc75d884b1d874b54247834318a53aeeaea958307fe3aec9f98c531d860d042378486a7e70ffcae94ebbabaa560c0ff83ff03b611a4ae9931b087a314c69d8e23068207bc14b8aaf1d7639d431393f32b6957662c9813aab0707fc22695831a76575e43192d4abab0ffc75f95d3868645aa98dc46d263557462019442a5df194423487d325dd573e22483f50915465690b81f5232956eeadd89aaab9b11a43288838ab970d9c48055c98a0a02e2ae2c46d065e121a975c15f03d5369e2368da69167110c97587bd116626c46d2544f8d2a513aa55c1370f631ec42cb52ef830e20ec97781f899a7217ca554bcf82b62f3cae288651d7e080c66955c79202235415f55c5979e4b1c62955c38c765602ae0c3f709154b1e20092c6aae71fa43f94bcf90c6056cab982032b822f3aab9c8632ae63144ae0c34727dd55ce431957302b60d1c5e781fb18022fa2adfc343244156f61b581e6a64b4c941bc415bab7a056a600c63b2831056e6d5815b1b2a30041a3916aab7b056c2008d94ab6718dca0c557b8a4217f43335557889a04f40f5549582120c42a21c44d09154c1606d9330a2df0ca42464da988da0cc42464da7865e4c620adc15b1801369639586311061368e318937c9aff18ecaab4d5989fa149a67ac57302590ab620782ad06f1194e1a587bd2a7516262b99238882321543b1936c82b716246d4820b19ea056c2858d59087217742f38da71b4a191c2c386230ca636ac20886030c0e19046d1872b26fa26ac4d689af1362251446d8949121e199c2ab92391ada0a5c18c93a5057e45bc1e682210a2e167c2d087b70f7a55ec6bf52398eca04242a8516f887236b2208c43919ea36ac31181ab260a56d43de89a5135626b44d7894511b625242d1859f0cce04f40f680bb01b6368c3958509120610446d6c2c3058a0c5c11080a11b131014558c70f05252ab609e85a08ca716244298da88b1317b40ad41698ca619ca0adc479272e32341068da90a1635642c491831b5a11749cd85811b120c5c18c8d6d288635642c0815b0c76036c6d1937d134a26cc430870f0ce61e9432287471071056e5588aad0c5a18c46d28da301b646ac097812b02d2056c04694949b133624316916e9b13460c6d6845d087236242288d7f07aa120c48689a72b6a45ba6c4d1831b5a11740ee843923c202ec06d8da30e564df44d689b111b6243c1618483052a0a5c1ea83d31ada35fc6c4832d08e221841ab905f0865460e31d88570cae56ca2c4c479272e32341068da90c76212c4278dad2736195c2c086728a17142c2c4847923064e5caaf8c8d2ab648e2addc9450b4556a628295a8ab73096ca0755b790f224aaacec7370e621a92ac9c097025d537e22e8836a307537c8c1555790c25062a6fc50b18020cfc6d551838b12142c6d585ed1b52082c67a8c0111df036405095928b13142c6ca858919ea23bc6d4820923063232557c46b29bd23be285858919ea36542258635155e0cec43283eb091e12346c483cd07ee10846bf834b11de45be2ef8da49c9f04241854aaf8a1630022c4c50b1b2a112c15588b11b465674310863b0c7e300419d80d91b5607ac6008da91b4a36547278dad109a19245558d7f2b6a26bc4a486670aae162409581092aad2aae431956a8b1336a4324884d1b4a3004adb883710721b4409e8aaf15622ab45558557025e04ac02180650212040c0158d6d02b21d246bf84410f7a20b44d589450b46169c2c484a50a2e25b44718975063e1bdc387916eab6f19244268ab1155a26dc4de89a71292199c2ab812f0256010c0328103005605646bf95b588821ef4416559d8a16112c9498c00aabb4ac42de555387ce121a8c1c403066a123c4318daaa2f308c41ac83949a53107c406957e8a23) (ReplayFast.packedGroup 6 0xb8c0ef842303c257d4aff939715da5094186821b00560304af881dd14be2a544ec8afb0b0207fc57a40c1a72e077452f8f431fea0304ac75425a72e2bb40ef81e115b657f4a1290e91fea0bbc01b901f0436563c015542595b62bb430e81df0c26078428c96052c0243242a582ef093a509480b56058c3a077c30981e12bf6086c0159603893a1552b00c1df03c2043c2b98afb15ee00aaafecadb03be07847a18f4705de0bc47968f230436043c0158afb0ae657c29cbd5fd272e3d0aaffc61d0c1614baafec2b505723fd2afdd5fb05e20bb481155fb8c3a184c30586191eb20bbc7bb55f783c257daafac41b085a0b8c30e860b209a57d479755f78ace043aa83c41b085a0b8c30e860b2a0e4134797955f2beb14bc7ee82bb15da146c81d555f9e5e413430e81df0c16078410c802b0a5e40ec24e851b0d6200e481f89f72bb62dcc25580a512363bd4447955eabb7132c266904904fe3bd2a83c41b085a0b8c30e81df0846182c0f095072bb657d418595f7043200ac297849d2bf63cb47918f351e72016c49284cb099a3cfc13f8edcabf70ae4afd8adaabef108c20d842d05c6541cafa830b2bb6187430595f705722b6c29795fb95da146cafcd00f05da3d8aafbcf2d1e463ca417682b715b557d6aed841b085a0b8c30e860b0a7e14b429f95f5057257daafac53f2bea3ca415b95f7abe22bb2afac5471e7214fc79e81df03c208640158f352be213245c98b730eca1c4408780a509e557ce052871109e52bbe9e6808295db077c0f08aed15de00aaaf8d5f10a32145479a55f19e7a146c84555db883610b4171950703be0784aed802b2126106c21682e3203e08647fa8f43056a187430591d90a5e22fc57692f90a2e431caf88539215d57c636d80632be1576e20d842d05c6541c80f8f430c3a182c24e852f212642bc01c86db00c6576c7fa82b50d722bbc9cc8517117e431c97c95f1871614fc7b955dba03e127485786db212600e434782412bb6435c13f8f0f2bdf13349dc55dba03e127485780630db6424c26586ad2bb657bc49184b6abdf018c36d81e111a225ec48a824d2a163dcc17490c72bdb046408755dba126127485784cb0de6407c03180391e1e0a441c6838f01063e8487688872676465aa83c1df03c2086c015849d2a0e3d0c84990af0072576c7fa826504ce3c3c86b95eb89b257a636693b8abb7424c01c82b52b1f576c86b90930d7200e424e90af04e63c3c266958eabb7276424e90af2126132c4ab8aeb118a0294a168f0f2abf015c04155078c161874297849d29160adc3598aef2abe3cd479c803f2bb63cfc36684cb2a0d576e305861d0a5e0adc577955f1e6a1454aed8f3caabf0adc01b851b0a32422caaf908f2bb71e0457d558f80ae4f6aaafc2b7093a421435986cd28c6255aa45c49d29160ae4577851b0a32422c7f2908513b209941338eff211e134c575857f15f5522e0ef81dd1e6a3ce479486b104c609941338f331dba3cfc01a84d900ae1b3437b897512f64ceca1684ad010a16640d581bd02de3c929cdcf471e861aa420d842d05c63cbc0ef842303c23cb418682ef15b60adc794821900563cd424e8f3900c6132c4c64adb83be078456d8ad900554e5e15b8f28a6fb07840ef8f350d92086c986802b093a3ce4265826528fe3b72986cf35005a01140258edd1e4a136437b897b285a4c340de82631e654c36042853100ae3c8c29d8f38a47309441f68290a3c31cbc39a86a4a29f082c1068bc09d830e4cad84ebd85460c42204c49f0a4d0b1e32386491d590b061638409058139ce1968e729d731594a454eb58c92192c6d04e9197ce07fc5ff4e8fa546453c26692b881131dec0444d39840a286a668c4c909ae44b25e7c4d709aa456a189d2ab2282136c957415b82b60c4c69c8bcf19a139ce128830e9ca3041c261854e9c431d0c3d04df588a202ec8f04d3982b634e4189955f179e4e5c28595c306f92dee31687bd10624eb45bd4d39979e056c189850b06fa4e5c31d8c3f2b02056c5e7831319a3142c1be8861179e0c4c9cd4c51811a0cac09645bf8b7e15322e0c5c10c3d2dee2c385a28a17080c1028cc086fb3a441008cd086272f3c0ad850b0bda34e418982051bea31441be8ebf16f63a2c06995b11b1302841a28d8896f71edc21c845102be4bac97380bb01b6180c3038eb50e5636944d688db0f7615cc91c8e2086fb0c4c1028d392b1e0df475f4b798fd211cc5bbc65d0fe513de0af839a86fb08146fa843918a257a405d80db1d6a13dc3958da5135a236c3dd8e2106fa227e30186070b110df61028c510176032406984f701b63ad444f92e706fa057c728489f840a314405d80db1d6a13dc39584391b4a26b446d87bb1c42105420c95e68f7710e418c95da86fb10e46d289ad11b626ac476872b16f24b9c09e815306fa00ac110808b068a3a3c73983cf261913de1028c5101b63ad406980c909ee179c75c44f78e5618c421c820518a22de45bd8b7708b6076c3de87b90f763944228815f07fa0e64973839b0692107c1ac8603044200ac027808b03aa05e40cb8ebd0c9e161c760937d134a4bc44a68903120207e42de85bb09f213dc14b80fd0dae227c3434ec18872212c240884f2b8e3b0414b87d90ec63882af4cc511d1715ccaef43139a7230fc1898e8b01b63a4caf0c57b2bbf))) (q (ReplayFast.packedGroup 6 0x23c429f8f6e91e3015c35484d30d9a53da2e2c5c5211e133447845c58d52134c36685c4a90f14e415c94872155541e1dc9064a90f1874305852f210a146c26c8c171bfa15fc6f9542589b6151c85553398c3a182c29682b900f6106c21682e32be225fe0978c168d670024060802d12fe1acca12933900ae4f6c266946189a2422a99cc61d0c1614b440882b900f6106c21682e328c204a42a39339216e1dfc41390bea8c357c460b542592fe1acca9488c5285a0024060802d0a7250949ed854500ae14fc7b354258f02106c40882b9085a0b8c99c84cd21361e04413881d0836088421483972bda205c83f533988360ae421682e30846205c40e90bf091241947d3c47d1bdd25fe00482b90182106c21682e312fe4ce4025823704fa20447d353c183ba341c0a781471bf217946504fa78c16187429781dd0c3216bc9e08dd91a0e37e43de814f1f4d4f0628d95f120c2426c7c8878106ea377a99cc07b0512204c7fd882710324012997c4ab0fba020a6edc59d1bf125fe4bf80090dba030400a8017083610b417184290c32099c9978ddb245d4cbe97e95fd111214fc2a3892d00063fa428c84d10ab5376e4bf80090dba030420d842d05c63d5c0568ddb0ed64d326edc2b9005a57f44438893018e146c7f2497f84ce09c47f048f18a364cba12fc59d06ee376a004c42d04be0ba4060841b05c60024016933912fe3b740228f35272e3ca435888f091c74d64471497f85720c6c471897f26b2521c1158eff008a3f9299cc61d0c163d1c78982b90a5e425c44ac51b0132305a004c25f05d203040168009272e225435988f1a732239eaa188c2801310b4211825f061a0c44060804b05d200b400488f1267225bc15c831b11c6239c4bf942d290e01fc7c881ab035e06f47de906126fb0ee4a0e496f9e6a13344b753398106221c442888926764e7c472831b05723cd479286b1232e12ac7a495f126fa204479f48f185d23d1c84b82b904ce436c26c93c0801300244789425010e221c444933b1126239499c8f4728c2425a99cc05300ae4ce418d82b91e6a3ce435886ef09562114af8542580a6015c0ef81ab284a4ce40d0819f2a0e0ee47ca81bd20c9541e02985c926731c5c7938fbd0572146c99c54259f4a06f4131907491e3015c004896f11e2425c85984d7161f14ec864496f9e6a3ce426b853b1e7923c615c831b11c625fc4499487018e421429d95f0912b4e5c7948ff90636238c4bf94871fc91ea60ef81ab037a06bc7f08fb10772067a12fc0c1083610b4171825f272e225458788f11dda1ea4a128fd88f53097c58788f10f523bb420d842d05c6030444a9397005a25bc9a6950704e23f84afe888911ca11ec18f55fd805a1874309860b0c3257f4041805700a64ef447c8fb0abfb4e5c016861d0c26182c30c84c72bfa14c403f8f5700ae014c9de8fb10a76268c0cc852d0006146465055fd836e3ec447c955f9fca13347f45507805a3bb41498ff107723ec40299507010613647f255078d921aa438b861d0c26182c30c8887111250b44bf88e512f61cb46e886f70a323d5c26980030a764ef24b7c6c70dde1b8c7f48ff100ae1aa426994f691e31ea420d842d05c6030412f88950e2e4e5c359822b118623c439688e51ba2521c0f0831f2be23d8c4b78573021d25be0ee8d0b03fa358a3d4cb0f083610b417180c104be22549cb860b0c26187430c896f005a3ca476e86b3273222fc97c87a91e5a01549b047a98e2e3ca4359802d27324d644ba88bf0426005400b841b0852541c79f86e304e23ccc79a84952abe25ac3d486a50d7a1c247a483972bdb0dcc6ef555f8da21b4c7a586df1e71541e36486f709b23cd2587c41b085a0b8c060825f112a4e5c5878f290d661c5c0169399118623c4472872d2be2522c6e88f22a9170784af64b0f8c161874060852f083610b4171825f112a1c5c9cb81e1161e1acc11588c311e22394a43872d2be23744af68f629ba30bc418d4b0f83c23f9428d8dd105e202640878f56912b4e5c7fc86b31e8e08ac46188c5112a4d6c587498383ba260a587cf47005a18740ee860b0a5e425c28d8dd11a0e356c25584af161e3c4c021809d1f4a05246504b0f8c3a184c3058619099a135c06390b3219203d429d8f7684bf030420d842d05c618740ee860b009614bc12f90971e8e3e9428d82b913070794683425f8c16187429780c1083610b4171804b008a00b411b8b0f0572260c77f8f9104be403ca12c2ef0daa01549cdc31b2776093212fc26304ce418484781bd0d924c3412f944ca61b108c21484c709a6136c842908b031e268c37788450b8e0f124c1c2b903ba146c35894871ba2341c6ec898305de4d6c25584af029e3e1c772826709b23e72587c717008a00b479a8edd0d622c3c79682671e7e1364364930d289a3cf44ba933b29692c3e17786d500aa262c12640c1883610b4171861d03be108c30581e12a0e030410c82212abe00ac297849d284a57f415c948b1e8e3cd479c8f2d27360c341778f3f161e09fc3888edd099a2c1aafec49d0c161874297842d03ba108c7a190e9212642bcafe830d203e0bbc58580c314c557f6369803904ca099c78790d7099a57d602b958f810651ac9805425883610b417180c103c2077c10c802b0d1e09040ee8423152a297c97681fd15cd0306a83841b085a) (q (ReplayFast.packedGroup 6 0x412403e8ddb005a3cbc30e81dd0c16157c0228043130640ec7ee8f8b208a14a491b8517123621f41169381206a074c4368147013e34da436c09f199d157e12f904900fa00b47978ef50abe21b40414ddb8d5a40ea683c6cb0df1328611e82dc90db50b44bd8887267640ec3569237208a1be436486cd20a214e481f455f83be015c02a8053207e40247db86ef108a17240d483bf2076411482b85170d964caa03ec1e103be01f4015849d207e157c12f90492076132c4c18ef500ae1b343568f2f007232842cc886d095932862af825f209240ec0f081df00fa00ac7978ca120a6127481f84cb13063bd402b86cd0072020ca16897b288901f62af903b0d0e097c8248f2f0436402468384cb207e211429c853b1f6e41447ae805f00f9341e10c821b13060a32650d04920761ab4797803903be077424e903f0996205481a89831dea265c0d581bd02de3e2a4c1c4ef02b5245e0ef81e10d4250322afc25f209207840ef855f0056086c80486cf208a3cbc81d891389aa16a22afd04504be4124797861d03ba182c81d85290a2e29dc55b9237122e24b428b84d503fe157a12fcf2f0c3a077c30581e104be244c015849d207640fc4c190450a52145c2648b7309e204bc4fb498383c2077c12f8913005600243c6849d207e40ec34e86bb085a106c211842909da201440e9057206a1cf416e82672bb640241e183a71669244e0048219083610b416e869f0d761c3c39e4891874e2c4a359cac503fa2d7a343c1df03c251422e2c77728d913ae349874284bf40ec016825f0d8e1b74370903f2bde3bd4021813e84bf40ec24a802d002a005c00484290c32097c0258fdd04261ae406090511022201440e922f20a6415c81a87150f561b443a9887d0d0d0e46029808284bf0024060813fa0a23e2c81d841b0c26108c30584290c32204440b8805103a414c2d7905d0fb2415c81a83990b3a20d41ba8e5a8183005400b84290c3202ae38c922e81371b6c26893b880fb1b540554009801240ec0048f2f209a030430e860b0d62146c297807d05763f740228ef5005a026c255891312364be4447804b1f16011477a81df010e06ac0d781bd1f6e40d4a0e81a104c60e842e49009114640fa04dc42d084610a426c84cd09ae412481f90450a721b7c47c853b04fa099c9a8905120ae0f2c7ae903520120bdc1d38e1080fb182c30e852f00123cbc826851b0182106c21682e300fa01140258ef51f16026c81a81bd194204fc11b8dd8827f3e2c0ee8d072782053c6f98df909b213342ea9049134240fa04dc09b1f160e3c6ec827d2782412426c8df281373e2c305861920a616bc6ed407d8c16187429780091e5e413428d80c1005a106c21682e31fba01f4026813f01360e4482988271036417209fcef51fba146c358842d084610a411588c505260a249ad86e30956133426b903f208a211436f9351078a4d3204dc1d10a361ac40ee81710b3212bc48d887d045501f60ee8d07008607947c540098182106c21682e30c3a182c0048f430a5e424c03e8f0f008a4e5c12f813f013608bc27790c6845f145c60b413fa15e04fc7b9822f218e145c2648df2845f10b42118119291614fc1868c15099609cc86b413fa15e01147fa86b90426010c7d08495005a0774056805d03ca2f7c06280971122225c635886b118a04fc117425f8012106c21682e30182424c03e8f0f008a010c7d093970c1618742978f4304be14e486385171305097e00480c100fa3c3c0228ff5272e424c7a190e923b2097c46188e509d6435c26a90c71ba214ec7b944eb8012030403e8f0f008a3fd420d842d05c6424c7a1939700863e848af84eb218e14ec7b985c90cf63f32275c60b0c3a14bc28b86b284bf4b7486b84eb02b501f600480c121263d0c016807d1fea012c2e290d709b24edcaf590af0a8e43a436485a904bd4ede00480c1212600b47a1807d1fea012c2e290d709b23dcc2a28887110a50b499d92f912f648dc48a90c7203e226487493b70a724ee485753b78d961b3487890af0b8e13844d145c59f42424c2e284cd09ae42bc86386e10a7214ec42290e91ee63f3405682f100a24edc44a45c5a1263e842e288872676465c4bfc81121d9171644a80831f9a015c47c90ae80fb4764462942d00fa42bc02b84cd010501f62e291d9118a4d6ca1688bf296201f42a2953104be3dca03ec4d700fa431c29c853b21d23dcc478c0ad05e203f22e2d1d9118a50b40438531099a135c2e2489580a606bc03f45c59ee642bc12fc53b218d031e05680c68013106c21682e3018200242e2825f05721874305889511e214b4783851912fd23c62e2841b085a0b8c060800904be0ae430e860b11e2146c2978d5b03ba341c20d842303fe07f46fd8de7267319c424648f1883610b417180c10012171477f889584be0ae40ee8043112a3e440f2809917bd2256305861d0a5e0ae444a46b383ba341c0218045083610a404e828719420e540a38dd884bf00b476e804500863cd49cb8f290d663cfc4088f251e523cd420d860b085218647a4839d0b5e097a359c6b112ae23149ac935b12ea52d479e85391e72132ca0845c5801217143598f39018200b429c8f3d1e6a57c435884d70dfb1bf425546b38b8a030401688f11e7e204440b8f49104e3d322e2c009018200b420d842d05c61acc99c94870b8a) (ReplayFast.packedGroup 6 0x42ac017940528ca438aa02c5392156015c017877b0e321fec86f86b50e76141c997530d883610b416e880500121dec38c861308464c3440b87f2a61b1b74133842d08461dd429f830aa5c301f406280090e32106c21682dd16623c2c7e8c71302b52cc610c841b084610a430c853916623c2c36e826704fa205c402922f1de23be41e184891e3e224c78d4b318432106c21184290c322cc426690ab0dba099c13e8817100a48bc80990650786122485f889321752cc610c841b084610a430c908f0dba099c13e8817100a48bc807906107861224851909f11270e9c23e8b30818b03144498fd1247314e482984d909a643e2829cf0309963bfa7e8c92d0189224e0628893125b24b478384d51dfd2546097810e925b136426d908a9127031403e889312a213642698f35125a425c29d8fe51ec60ad4aa588e391c637424e0cbe10ae6345a496c61d0c26182c30c93bd125a42ca4a8c89300fa3b747898eed125b1b2435794632a95224e062807d085a108c4498edd1e263bfc2658f030a763b8418882f103c2077c10c849d005607744968c291a2e08cc6e980c30ace389a496c1e103be086424e802b03ba15cc2b28be1184a08cc0618c0e912701f4216842309b2134c79a9097210a1b2429d83111ec602b40289429201e098c986455d910e01fa062d2390aba2544496802f018a2704af488929383031491c807d0aba254449681e103be0864a06849d0056012c21684230a764d444e08885285a4be4450897b09c23f447ba805112d2408c37789a3108a16c47084fd19132388c1788f629c233dd47d28fd112d204cc0d79023031a0e849a64c2380a2014c4228f52938300bc0438545010606ac029886d1ea5224e01781df2166421444c86ad12ea25ec99d942d095a021c0418599035601540298e1120263f047ca819f037a541a062d2390aba2544496802f03c2077c00486c3043250340ee8719184643e424a86ad0a7e14e47b380ad00a21514443933b112612b425585990a0e1cfc15582330462031401581751f2a050c0a789c110e1308e91c855d29ee24b679a892d18463d1a496cf35006a1ab43648899125a25cc79c939f28fd308e01a85392bd23ce24a8c55d281a01f491c8951005e414ca70841b085a0b740ee853909c2308c69d8df70186159c75b50538d9a015c9708083285a25ec9808fe492a33ca43578033125a3ce43668057280924b629c8f470d921bdca3595428abb503403e92390012075ca368f3d290e524c2588f290d5e00ccaa18887111250b499d892d12f61bdc36486cb1e8e414c2e385471e6a15742ad8129095a188c284895118c151b691c95db2bea187430595db0a520024361940d28da48e4a6395daabd721b47de55db80fa48e4a7b94e12bda000caed96011ff1576e03e8003247253dca7095eb110e4cec91b8fe4a81b01f491c8009281a576c01795f12bea57a4a70c6f30c3a184c3058619277a104c96e805500a2014c85990131ece3f04a7083b9052557fe84292e11fc957d601786f30c3a182c29484f32bea57a484255f5805e57fc85386cd2be957fe10c81df03ba078491b85170b52246c5b98d370d9a223c0158237010e012c72681471f2957c6004807d24725034aed95ed2bfe57c47fc80032c031b242d48fe4abe3503400492392bb657fca63c49d03be078410c802b0096531c84b8f912be24da2afec69b0e8557c6017897512f64ceca168087112a06ac43695f0a98f127401794c712ea25ec99d942d2bfa48dc0438895035621b47e254c79132531c86455ffa87e57aaafec1df03c20864015804b1f3248dc7c855f19f8a48dc7de55eb805e021c2a280830356014c43695eaabdb552c20992dd118a0144029942d010e06ac4368fd12bd7151c7a955dba90e524c7948033287e550e04380830356014caa15493a90e12740ef81e104321b0c0158f35005a012c7929493010e22540d5954390da3c9aa49c887285a4cec4bd919711324c047a48f470d961b3c38c8f4b1e5a1eb49e854879e721b3402b8f35006a563aa06d239281a00243bd807d0c3a184c3058619290e524ca7b93bd25ba42caa7bc02f2bd1524e79492e11e71521e004877b290e3cd47a38f39006a226402b949ea90f524c84b90b30d9a521aa49c02f0d92521c9dc9084a90f00bc356930112ea25ec99d942d095a021c04185990356015c70881b91f295036004877b0ae6308e29d84e100fa10b420d842308520c4461195fb0dde4d344d188450b8e0f1413183e705ba30fc18c8c14a47348e4a068eff1dba531c7835239a4723bfc76e861d0c16514478385290a2e04bc62b545189c2056aa06c56b02b54e5e30e86130a9548e603e8edd272e3c4c781891f1dc23bfc30e86130a9648e478953c180c6263291cc6c90de6077c0f0889912e64e7c25b93a100c216c477481a1035248e4087856d02b5247e056891ea76f0174a4953979dba3bfca638f070a723c0c9a1c53f286e017477050f98a724212829cf4b1ffe104c96e805700a243e485d85471ef5396e02b84b89c23077c0ee804b02dd37e685d90bf0fee42da667c21904360a2a2afc1dd142a286c0fe8a3284bf12f40ad407d84be412403e8f2f0abe333c77a8ddb89b240ea667c04320763e2c26584d5207e07949a18f5d013a07744368fb7035a07d4634486d83be17240d0455f84be))))) (q (q (q (ReplayFast.packedGroup 6 0x14a449c8f351e5a132436d94e71e8e52a4a408f3e92734d5c34e841b085a434c16e80090d1e187430585290e7e1c5402684232b2e24e25b7c2b51fc924e634e868f0e7e12c430e861303c2043c2a594a90ef22dbc807908f2146018c267866512712dbe28b84c916dd4d5e30e84b127a9434e026861d03be184c0f08219008a00ac24e854d0e2a07840ef861d0c1614a410c804d008a00ac0e6807d0012434c79a8f2d09924d5c052815aa80b291c54281fb15914d5e36d806303c2043c1749232a1a707840ef8219008a00ac34e849d0d86187430990d326ae043c2a587650e754d5e13d841b03ba108c243906108f62aa453780a103f6157a869c517099227dc5b7c0a516e5073624e804d083607742118f39210a145c53b8ab703ca07ec0fe8f9514722d4c0e684868e2b01340ef81e116de429c24e87151fa30864022802a8e2b3f445b790a70e2a37ce216842303c2043c2a3830c96df2dbc0268fd11be6422a7e8cf3d009a01f421681df083607740f082dd00060ad452dc0990142296c0158a9514be07ec5104a5b83ba2a4452d81fb1439393616e873e9be709fc05290c31a6f132c0ad4b6fa02e01340f08715021e0ba45b7908b0db6018c12688d104fe248c86184cb107d2dbe36d80631e7a01f4001824d11964d648ec908a8e2b405c79e804d00fa10b40ef841b084607841858f6b05da27744ed802b008a0b7400182b5181d03162589396810351bc807404d801201f4062804d0e2a020435d861d0c1614a42e293969663042409447dd8d761f724b7c083110e4ceca3d84aa8fbb1c64254c7770e79050e1339012810318740ef81dd0c16078479f8f0b218642ac01784d1092e015c5988081056a3fc410c852909e6423c69b8b6f16e602f4015804b1f3a050c443808282874cec43881430951020679f8f0b218642ac598805709a200bc30e81df03ba182c0f0896f1fe2086429484f3211e34dc6f98b730056012c11e8f9d1c9a051c0a780810fba12a24b7c05709a200bc4b74b318a2e423a4b7d47b27b51c5603e80c5009a25bc7858715211e07840ef849d043600ac0168f3f218623c47f8804b1f3a145c26b826320da06f49ab48f189ae23c24b7c715001210b420d86bb12de1c643bb826705ba1cf24b7c71504e2205c38a8fd1009a184c30e855112de182c294807d0836108c3ec848921a63c1c7898eff1df23c7c28b847d1d3e1b7c59850d38846184c3ec861d0aa21bbca0286df298e4d3408495db09ae41a4869955f21a1576e83090a3213e557e23e8835189525be4b78edcaa870b7434555078fda0f129abd357010d53de0c78271298f108c21486df11f20f12598c8351e35204e35d84290c321c643528813100e1ed24a8c083279a4d8238ac715093a013430e842d0c26108c30581e10a522cc418689510aa1266e02a899b26c1501686484d7212d2cc600486bb085a077c20d81e10e321ddc39f82dd0466086401548f1a3b24cb4a984715809a031403e8f3f1e16430c80d908f0e2a436c02a802f0a2e135c0418887110a4cec97c84ab0cea257ca02471580aa00bc9b088d1285a020c26b908e809b031403e8b310e2a3cfc86d8f0b298e0134a7b901b00aa4d84466889b11e153de24e90db03be078410d802b0096423c7f891d9117e52c4478c8f10a763dba478c05111e1013603e80c50e2a3c2ca638b310a763cfc7b780ad21b60bc40288f9d093a00bc0ef81e129ee406c10d802b009a098c07e906d113606f44448530a9ef02b402886d52851531e06287151e7e2cc486d90ab0da63c2c01795ef211d51fe0ef81dd00960e340e8816ca6a713348474715a8fe10b4598841b0e2a0b749a99486a9273cb48119013123e3d629a9c21903be078424e9352a8ff07840ef841b085a1c5416e821900121e3435d8b310846099c18695f7046600ac34e873a9f4f00bc01a8f348e2b2cc400487151f4e15843c6807d085a108ca3f830d0622099c29d82712926205ca63857902b607744b7955f056a41fca70cded1a0a07fc6ab507f88f6120483f54c78a76099c629896f2abe0ad460d54938836108c243547fa8fe106c21193e8a90f18743098554a8ff3e9cafb80090f1a01f4092946d9852312418c8c1a9f4f00243c6868a9c131b4c9dc4dcd8ada043a38acb311e263b74004878d00fa10b4211868b0e2a3bc418686d52bee4d74770471580fa2cc400486bb0f1a3b74345873d0e2a07840ef869f0d3a00ac6e682711dba01f41338eed056a202c7d34dcd9dfe3c4c21684231c1251b4770831105e23732a36c5070a763c0c36982671e2e1ad401c84951dda084ca9488bf118a25ac9ad87b9095d373678b841b0852099c1388eed1df20e5c15a83731b99382677f8f170d6a3c4c216841b0846182c21486191de20c3417795f71dc2016ca36804b04fa3b942d783991c123be2a36cef11dda54a497d93609c1316741ba8e08a8d70f941cc4fa79df2106c2118f1f09123e9a970d2fb04992cc600487190ef64b8459886bb0e795036019802f1e512cc600492e1018a01f479f8f0b211e00bc5988ff123b21ae4462942d261a4f6c2a2805728d54c36266940c96631c6459886c3261a0222a35d0ab280b151c7b74ec180963b02986c56102b54b8600480c500fa10b420d82dd25c24c3479f871916625012a06c5392155501684786c30a72) (q (ReplayFast.packedGroup 6 0x2f9a49cc15b00fa0ad44ec89390099276602681cd00fa10b4211948b0a7e14ec1868c4d04e62c2249ccf5703ba52949ca8f831f6207940fa8bdc912f077c0ee81e114b6077c0ee81e113ae2fdc5ef89d9005607ec04e8bc4818f01f4283804d039a07747f28ad9018e04642b18bf717be07fc60c40c7806e10b42118f63018e225c462954b211e09cc185900f05da24e2117c15b15b608bc0e6856701112b6e02681cd085a108c5768311061a14ec56d4aed809a073421684230a7e14e41858adb84e6298a117c009009a073403e841b0846522c791822f05e20bb47a38f2d0ef609bc530c48728d908be0ef81dd03c227745f08bf913b607ec015809d178d0226004804d039a01f4216841b03ba08bc02280430132027416e8a6101122bb4a458adb1e8e3c8c1788bc717c207ec5fc4adb83ba2c4415a8bf715b62f12588c1dd1ff23d5c7c182f103ca2f82576c15b039a002420d842d009a08bc02282dd14c2022404c807d08460c44186853b04e609bc531848715da2b6415a8c4d1613132c7f84aed83ba304c5fb81fd17bd29860e6800914c21dec3c7842908360134117804500861b041ce842d05ba027404c807d08462c242468b110a764d445768f291e4a3d247a38f2306ee0bc460f4aed95da0ad48028ff91eae12041788c209623106c21181dd0132123430e842d0c261554a45830d04de41fc585ce91188d2c262b781cc95db0774a828bf715b707ec5ef4a639e6a3cfc2658f3894c3002420d842d009a08bc0229542845f077c0f0822f0e7f1a3c348802a845f002402681cd085a077c20d81e114c200ac34e822f0f1a09fc726422f95da07840ef8a6100561a7424e8009009a073403e841b084608bc044873f0f1e298c137826509122b6c56c8c4d056a3fc47f0900509962c1623e8b4a95b741fc5734a63885a0774211830d291657ec5318adb01862c2a117caed03c2077c530802b093a002402681cd00fa1874216841b0c26108c15582dd04ca2c245829085201e1b34031822f201e14fca798f629613127480d90ab0db6018c584853f29e63dba584c49d0c3a10b43098423045d2c1624e842d08462c14186948b2bf62c1c26590131ece42cc48a93bb1ba12c1624e877b0a7e2dfc26590131ece1b3c9ae4aed83c2077c530802b0d3a1274004804d039a10b420d8f351e722c1416e827f15d92c1679a873f0f1a2bb669b8f3e94c3002402681cd00fa10b420d81dd0c26108c10c821b0d3e0b7439f80890f1a1e3c3ec830d291657ec56d8b05162229845848ad901863cfc7a38f4d099620d479c94cb1e9508be186948b0aa9073602681cd045e2bb413990c295db01340e6821b045e422c3568f3d00fa10b40ef841b03c209bc13282dd15da000ca94935912ea2dec015849d214e2fa626586cd26012dee0019069083610a402180991f320e541b88c10845f1874305804d039a086c294807d085a077c20d81dd085207845bd827304de099416e92dd093a00ac0218099013e02741ca8be9045e135456c8f9117be2f140a38c10845f423c7f882b5045d4b7696e908f1fe242ac28b8039056a1ae49cc84c9265a12aa96ec61d0c26182c30c90d325ba48dc2d4891b0d9a21f4aa593bca5bb42147f286cd2a02552a869c4cf09aa42125bdc04d039a086c79a827304de099479f8f331e5213545bd809f02b52dee01f86ad09aa077c0ee81e10056127479c86cd2a1625d499d9359095a08b49c0859906ca05d47924b6f893a152a576cf3d056a000a56ccb6f1e6906661f881992a0d1c560a58b7a839b0134216842303c207345768715061a4e5c087849d03be07740f0809900562a5c53080a103f6288a49cd49115b51c560e6807d0e2a434c49c935715b1313630e86130c16186479c82b527792bb60e6893921a61c5403e92dd26ae073403e804d0e2a434c20d842d05ba0784174810f189a187430592df05de3f6415a852915da403a96fc61d0c163fe415a8529212e2bb628b809915d94b7656c8c4d25ba3f641778ff8a5bb4b7c80d900f2046135496e52df85de425c86d84d50d9e16a2626cf2d05de3d1a56cc61d0c26182c30c85471e724ef4855954b118a4d6c91b9084839b106c21690d305ba1c5403e800925be0734afd87dd09522274aa588c526b648dcafc489d9ede0bb480d44a99fb20bb47ab41cd80fa4b7c211842d0616106c86982dd001218740ee8613039a1a4434f8ad914c20ad405e8fd91eae016c2a880fd113a23442548fd9122a3fc20e6c71500fa4b7c211842d061624e420d90d305ba0134004861d03be182c0f08529189a0734015947b29220ad47f284d51fe1524604c8c0ea8f71874309947a989b1c5496f842d1272106c86982dd009a18740ef81dd0c16078429481cd189a00aaa3dd4a90aa14b7e216841b21a60b7438a807d00121874309860b1e5a3c8c2a885291e6a4b7ca5493411e7d4b7e30e860b0a523cd4a5484d51e7d24e630e86130962153449c84b1083610b486982dd0e2a0134004861d0c164b7c9cb93570a5251ec26794818992423aa3dc1dd28f6313604f8c1581322fa66268be901863052a3dc1df03c200ac0ad81e1014a043c3b28a08a6af002438c841b085a434c16e86bb09514b7e258861d0c263cb479492df1e7e1f742a552df899e524496f4939883610b486982dd0e2a01f4004861d0c16) (ReplayFast.packedGroup 6 0x424c7d084d70372056c043942d12f6139c86b8547113243a204dc07d1fea06047a18557085a106c18b82df04d20444787825f03be078485784d102b6026c80f821b00de00ac023909309e63e8435c818904e241c204dc1811e86155c216807d08360c5c16f809b04d318740ee860b0a4e03b204dc07d1fea06047a181111e1e00cc04d425f83ba182c0f08017081203ba03ec1811e86155c30e81df0c16078410c804904be407c134807d0056424c293849d27ce42bc20981111e1e1a0601a946e882706047a181e10092155c30e81df00fa0864015849d27a901f6209804f04d2097c0c08f430092155c30e81dd0c16078429393e701de0b448268681011a3c3c03e815b04fa13ca340c413215e09a412f901f00da48d47b94413809e09a412f901f03023d0c02485570c3a077430581e100d601c403a8f0f1ee63f348498527006a03bc168904d05da4d0404190d7110a4be412682490db20e94878880720e109a6209826900d642bc267827f21ad09a60c08f43009208640ef81e10d0200aa12fc26904be3c3c03482e50d03127484984c9215d097e12f82698aae1874309938d04d10bf60db808684d306047a180490432155c30e81df0c260784015849d0a9a06047a181e10092155c305861d03be149c10c802b093a4f9c088815b04ce13ca0c0c0bb03023dcc134868105fa407c037826100111a06340841384be3c3a17ec2690d023c3c0c08f730aae02ec17e90d7082609e4004441380aa090c038806d04fa01f217ec6811e1e00bc02a88f1010509a63408f0f005e06040eb8ff5114a435c26d86af04d2407c02a953d0106104c17e42698d023c3c45290d709b606047b980bb00de00241349071037e021c478c887267648dc84948a59fea424c3408f0f005e135c4789531209a246c136888f203e21ae02a80828d0306047b980bb00ca296c0048307060243a480f9093114a1b5448942e583be07847e8418183023c3c07985570c3a182c05d852d085a077c20d861303c2153424e806b0012424c28b8aed0d0221ac015804505c92bb62ab861d03023c3c30980f309d21532435c5570c3a182c05d852d03023c3c30980f30a9a424c28b806b001212740ef81dd03c21a04015886b114b0a1486b486b89aa3052340cb71050a135486b418181e6155c30e80bb0c260604340938700991a060c0802f04be09842a28ff5110e4cec340418184be15149e6818084bf135c8494181815a014480f81811f9a00bc2a28887110a50b499d80f912f60bb4826825f114a435c34082791fe91a06a98909284bf0e9412383ad20e203fc40390d704ea53c47fa4181a03e00bc028825f0a8a221c442933b0d024be4a6283a103011a0633a936f2125097e26884db215e23e486b4181910a4e7c0ef883f215e01d412f81a881270bdc36a809281f30854a5892f9049a092407c8681030221aa56dc4db0d9e550256cc2ed1849296e0f08065298200224ecc4d1284924e60ff8d96922f24b4ac7908a8457077411581dd1615239e60481fb17e1225e31a8447105d1cce0d9899a8b5301ac7b184cb1ecd0c6e51781fb154908ae1158bdd040a2fc2115c20b03fa30220e6c61d0c261542055c8e72a9501f680f8fcd215e41c486386db09a24f3a01bc07d0e1e013401b8ee100de3bc40368ee900fa073413e8ef9074a3b7477a80ab1e1e0ae420d842d05c610a421183c11bc5073602680371dc201bc03e80ab1e1e3b740388f031de201b47748eed051208ac45f92f911460eb44038f1a815701f402680371dc201c4781806f1de21b6c0368ee91dba3bd402784230852073415a8eed04fa3be41e083a5015608be7788ef5085a108c789830d05de5234709847d0f163c7a113c78d0a95073602680371dc201bc7788ef5009e027c78980ab80fa0224026409f85de52bc9b04089803a007c21486190dba02aa03ec04d006e3b840388f0300de3bc436d8edd1e1601f478384cf0b523bfa03ec04d006e3b840378ef11dea3b7403e82ef0a7e3c4a03ecee100de3bd47858291020e3b840378ef1009e01c478186db049a2334472807d1e1e232c9ac954b1dda1b0c0368ee9001e077404482ab04820fe41c68ee503ca06b45e040899dc201bc778804f00e23c0c36d939a806f013401b8f0300ea3ba477a80771de20bb421180f3085a0c2c044407d85720c6a01bc0f30c3a184c258854d00fa3bd404f82f11e2612c424b8edd015a00dc1338f0b09623bfc8299342806f01340398ee91dba3bd4027800f0c3a10b420d860b08520b7477682b5006e073477282271df20a4c77f88110fba3c5c1cb8f0f0a5e0dcc28d8dd8844f077c0ee81d104e205bc785859920a6542477f41cd806e0ad4109813310d622fcaa582271e1609c477c409f809a01f4129804d00fa01cc774808981e604940fa8bf880fb3bc40268ef50db63b74056804f28510136026807d014e029404f81df03ba0784044802b13a2272c0fd89c48113013403e80a7014a07744e489cf03f6275203ec009009a0734216841b0846022403e82dd046a08cc399821904f61a1c48b86a5090e08ba03ec089001201340e681df03c201f410c86c3008a0904015842325da08be2b380c783ba273c4ea81fd13d501f6044804d039a01f420d81dd084608bc0638897056a159c49c8043013a3e0c0f28bdd1782080c1008bf12672))) (q (ReplayFast.packedGroup 6 0x184c0bc895b00f2438c37493d115da0ba43f787f18ef615323f7c7190c3a184c3ba873b0a9a15843f887ef0ace30dc07d4b0b8ef21dd2576c91d009e00bc04188852962510252dc0f9009a013ca0689db0106221c9ac8a5b15d92c26129830a95db42ac81f8c4d12ae3fa252dd40d01f2276caf4804d009e503407c89db0106221c9ac90491fe23cfc8ec908e93b72474855897f89b2421248ec4d326a523c67ab88a91ff103e6026807b00ee03e414648bd9bb641220f2c6d526c2093417b8f5c81f30134038807700ea013c03d829103ca14e407c9051207640247ae90491e5e1364a7c40f981f222f47ba8f6f1eb250cc7b148bd8cf62214a1692f912f622744b4953321b5227680d90231132403a07ccfa7113a03e426c900f1f7a51fc4b48f9111a250b444a40f981f222767b784d91ec5079603d804d00ee0a440388075009e22f40f2889d1ede136c7b5489d80f624b407ccf3f1f92406c44e802f015a03e4442947f112a3e720f2c07100ea01dc02788f11e7e3f247b7901b113a0792478c04f00ee01d403880930c3a184c478855081273dac7e28f3d202e19ec01780ad05da024a478c01d00121c64361801f0dce1a94038807500ee013c4788f591ea63c8c367802f01062214a1692f912f650f437b8f7b0d561eb47bc48f180ea01dc33d8887110a4cec97c89151e5a48dc807467b810e151433d48bd809a01c47ae90491e5e411426d8545110e4cec91b903a914b405c1768f6a91131cec2b0854c900f524c804473f808e049a2e6c5cd296d19ee0d98f268b3707d47e44315862a430a298c53103fa0814542453194de07fc5b14513840608045b1450986d61532276caa914b2082c56444138a4a4f9a1b5c111022e013218ad48121550c1e9c98bc0850707749f1426982de0e72108c1df03c21cfa0fbc1df03c21a7434f802a80fb1874309939100990026004807d218e07dc27690d683ef002403e90c703ee13bc78741f7801201f486381f709c242ba0fbc6cd2126002426394b28013002484941e5805e1514056809381f22212004c15b0012003c00f80931e1e1364266803521ae42bc04d8075203e3f340f28ff5103a204483890ed036e0e9487941e5801201d47e6801f001e026c80f80711ee6013c13c904d0162207483840b185da06dc1d28531279a0922049c009001e019403580671ee642bc26590d704fe3f3403e90c7085a106c0ee81e101263d0c08f80e7050a0b7a049cff503be106c0ee842901263e840e7816f02da16b440e8396812707d403e90c703ba19ec0f2904d02462f72004c41b03ba10a404990d701623d0c00481f7212608440ad84d91e1e010c02282811f423fd4838839503ca0dc45f14211a12607dc05880090126435c03e90c703c209a429d810f215e0c0436684cb203e018c1084269a12607dc04990d700fa431c0ef81e102b6132c857849d0a7200ac7b9821b203e10b421190e9062a0bdc4ed421183c2043c1748301096e247480f41f78162002404990d700fa431c09181f68163024c86b807d218e02c408f81f79e1e056c26c90928163024c86b909301620104787818189b2056a058c09321ae01f486380b1215e14e487486c9093a424c35681df03ba0784073809b005614ec155901f04323dcc7fa805b05ee00fc18340b18126435c0ad84cb2125024e03e90c7030201f48638093212600d40588fa103ee3fd435c8211203e09c483881bd2a4e22fc462939f285a14c47b9853b0a7e42bc87480570da609a2108c09301623e840fb8ff5212608448498035050642bc266946e850723e444a8fcc84d3133425b42118d7200d44439359045a0ddc4bf41f7a12600d40ef81e104320124133827d0056407c838849d00aa06f410840b1816201f48639093006a10b40ef841b03ba078402381f705be086413382310056407c0b6849d00aa06ac108d0af099a51620fbc1dd03c2039c2b380ee816301f48639093006a048413682790506407c7fa907100aa02c445f88c525f250b49ad93e121e2084419a81f71f42011c9f38563045507de01a81bd03ee0212108d093006a077407685072a6a07de26686df215d02c635c81dd03c24e64a9382ab1f42011c073409380fa431c7a1800903ee42bc29d85391ee643a405680b11e1e01441368093203d07de0ad81f71e1e133484941f780fa02c486341819e1e02c6216841b03ba078413f8285009a0b7c08f804101cd026e0ef81e1043601dc015407d80fa3fd484986b9007e12542ab860b0c3a149c04d8f73042606047a181d703ba078413484131e1e135c028808304be221c44482ab26764d6445e80ef2a6a12b411680470a26142421e8fa10b360dac0a5814f028a21c4058812d062e0f7416181f711aa08443308902882710b420d81dd03c2010408e82df01dd09a62ab860b0c3a149c849809b1ee601f47fa81811e8609a49f382ab00823c3c26b805104bf1ae401f93c52731026e12f809a860f4b849cc409b83023d0c04d904d0226155c183806f203e42bc2ab809b209a06047a18113060e019478784d100fa3fd4019946e860f187430981e1021e0c1c2a5425f83023d0c2ab809b209a044c13481e100e20c84087409b80fa06047a185570c3a10b420d81dd0c16078418b82df0136149c077409b813601f40c08f430aae10b420d831705be09a40888f0f008e) (q (ReplayFast.packedGroup 6 0x3e607d80f920360bcc855828d0db603f2146c0fb01f2406c02a8079211e00d403d8009051a020c7f888870d860b6c120933b05220e341c78f9d232e437a179c0fb01f2406c02a80792092423c01a800903ba0784179800f00e20a347b780831fe2221c44282db26764be4077838b0a0e4f1a179c49d01f601e40ef81e105e63fc41dcc219009200aa179c07901f203ec80d904900aa423c01a8083110a4be49b090db0a72221c99d807b03ba097ca9a82ab0a0e4f0c07640f981f601e484780f9093a026c02380491f3a3fc435c818905e641b40298fc903964df2179c0fb00f2423c07c849d013601247f886b9008e0bcc7ce40f980f600240ee81e121560ee47f882db009203bc29280f88773015c847828d008e3e7435c805705e700d40418189110e41b499d9197102a437a146d08f03af1ae401a81dd03c2020c12f888705564cec65d80ee81f701e403d800901f612743fe87f101f60a340eb84b121f2422a0ebc07901f60a3424e81d70136011c02489da83af01e407d87f1051a075c807891700aa020c81d95fb1139075e00487ef0176075c0ee81e1001e013c03b807101de0b6c7f28083201e0bcc7b1428d8fe203ec03c800903ba07841dc828d001e013c038891b0a4a14e407782ab05b6020c12f8fdd0952227248dd0451236405a146c3b90fe203ec1468539202e01543d485390a8e246e7b58aef12d10a361dc86ad0fe203ec24e807900f6246c804904500aa247c024828c923f002429281df03ba078401580ef04320aac12f8fdc9237245cafd891b00a2020c44ec885285a4be44bd931d1139246e7ac891b00aa263248bc07b01e637cc48d81150d92405c02a8916877301e407d849d0136012402386ad0fe2296c1dc8f99113214e47d243b981f6127404d8079008e01243568a5b0fe201ec00481dd15b6221c442933b26b24be44508925095a0ee42a385390006255c155954c8f5314e482243b980ee127404d80490d5a1ea4023807b085a077421189d90622063c14983ed0772247c7ee9045045a13840a78c74923f1bbc48f80771132432470884e10b62268a4ecc0f313b12b6e24e809b008e01243568a5b0dde020c028891f0a8e276644c891a923f01446118f6a92371874309860b0c322c3c7bb47f181f601e448f87f1008e01244ec891b0a8e276c35686fb14b7003c4ba897b26764d64a1684ad0106021c02981ab0f5221b47c047a995b61ea24edcfe51f221abc84b86c90dee25d44bd9359285a4e04043889520c206ac9be8fbc92370124023849d0012246c7f28f911ec61abc0288083110e50b49ac897b045a1bdc1bb86cb0d92426c84f89db212d246e02480470aae127403d800903ba246c9c28507025a03b41558aed110e50b49ac897b12ae22649808f830d96465c52d4aed8106021c02881b91ea1246e48d933b111e25d404180872602014402981ab0d963d4c7bd83bf28392b6e0a5822c94b73fe47ff8ffb13b71c643d686c127a127663f8800f123e03ec4ec8083010e015402981ab10da3eca4ecc0790fe201240238015123e03eca16897b13b2276c02a8ada93b750b44bd888726761274004900f113a3e1c38c86e7232e4c0481386cb0d8240ac3d686a493b33f94a778fd88fe3247c07d849d00f200240ef81e10136276428389db14b6020c443888526764be43f893851fca403c10c8969005601c47b14a5b83be07840278055005608647ec49db81f6127404d807b04420a324ecc0fb093a026c03c807b001207740f0897f81de254616d828c923f03ec24e807900f600243fec02d006a00cc018809b1fca3e4436182db04820e3414840fb80f201ec07d802d006a00cc3fe855701f11ff600481dd03c21fbc07782db1fc903ee07d87fd2bd2247a492c507123a1fba48fc00903ba07848538525082604540778f6705560b6c0288fe9010623044ab40fb8aae03ea3fec049008e1ff44438083010e015c02a8053035642147ca8fe920263f04356818926fa41923fed5ff26761ab4af48f951fd206248cb9065102a42da3f8c5070a4a41149c2903a8fdf1494845467b806a40ea2a2c2db01dd03f601693b881f701ec07cc4f302b501e602680f900f201bc07d89db01fa3cb4809952d204503f6026807900de03ec07c89db0a8a01b402786cf0cf600bc7978f391e4e03f47a393c1279e1aac79987fd1e9119ee367804d009e020c44292f9263a19ec17793b9207d19ee36793b921651516026804f20923cfc80d90db005e254207dc0790a7e013403c806f01f2151407d90ab1e7e406c017946e81f703e403c854501f61b347d393b881f703e4026804f01f515164ec90c309a6429a07ecf3f1e4e3cb47a584d312b903ee8558f39214e00bc26d954680f303e4026804f003e002430e861314b61b0c03c90ab207e3d9c79c80ad12fe151444292f92962245480980731f8203ec07e82e905e242cc38c86e927a2095c3f88719009e187430986190a9a1fbc39d85d10ace158461b4079809a013c03c84d30d9a247c039952b0d9a134c79193d90cf5247e269804d009e247c0178f2f1e462494796491f8d9a553a48ec6ad095501e6026804f20923cfc7b7802f123a020c44292f900f23f24039901b0db6257a03cc00920923dbc79f804d123a247c86d8719009e00bc041888529624e7c0568a5b0d8603e400f807b0c3a) (ReplayFast.packedGroup 6 0x26c03c807b03be078404080710056086407e408180121274071809b00f21b84216861308460c2c04087190eee024c3ba88170dbe1fca040c61d0c261544004849d01c6026c03c807b03ba078433d4051a01e425c3998fbc805f03e4071800900f210b4211802f0f1a014424e809b09c614ec18585392bf6388a028c00901c600bc062808101f24214028804d009e020c44292f9016201bc80993610a7e42ca058c6130102182c30e8619001201e4071802f210a014479c80f9018a01340278083110e4d648ec93bd110a4be405890b303ca050a028c00903ba07842928413022a03bc7b382db00a2075c7f4402f831a020403c802f039a099c7f480f901c6421410d81df0836108c0f086b903ae013c029802b1f8209c4243906508f606fc0c48a33038e3e520e6c0f90102063401780e3001201e435d841b03ba108c0f0901300aa073410c82db210a09f4077803520ca141c0418887110a4cec97c84ab26c24f8435a90b3217642dc6fc87190eee1b743d687f708fa1a942448b68839b0634040901300aa00bc0718fe903ae4212049c01d0dc2127435d825e805f024c07c8081009a4e74027800900f21aec79c802f0106221497c94d900de404c9b085c5216502c63d4804c8127038c07c8081009a024c9ce804f003e01e403d842d08461b8404d807500e20c2c0948fa70106221c0e682f51e5a3c9c79180b11e650bd62148423078215148078fb31eb2125428b80ad13e6300c17a8c388a8b1fbc2a28fbd0abe3d4a0e6c04d003a007c004881303991fbe8308f5f0abf145c56c4545884610a41e683a501620f047b185171871024e027801f214e026c03a80710125097e38c87770eea1fbc352408181023e9c0408033006a3f94004807901c60204018803500ae03e435d81df0846078410c82db0482099c13e8f91201e418436d9235279e3d8c7de806d25da00ac0df81c70abd0316019803503ba07847d38fe50a4a1512040c05701c600240ee81e10ffa020406285250826045407782ab05b6020c442939f11e2097c7b188a9212d031606280818ffa12c400480790d76184c38c87770e761cf4283852505560b6c06e88190e8a222402b825f010122260f0830900de043a40cc05712de3f92403c01f27ad1ff600480790962056c3fe88070d761c643bb873b0a7e4e72403c6bb0e321ddc30e861311111ff602b8083110a4e7c97c80f900f21ff440393b90cea1b4c7a393db04ce23c23fec04d00de1ff2403c4b1100e57eca1a47fda8de22523d4c01d003e1aec21684230e321ddc36e86a50fde1dd43d4853f16111fbe3098423085218643ef87f310161ed23d4c61d0c261ea43ba413189564cb49cc40f980f2201407c903f026240ec01a946520ad1ea6086854c8263133481d40f9826203e40388f5d093a038c04d900900aa01e4004808920a2079417b88cd11361ea4a208f2e8f53127404d807b03ba078481d84d7208a19ee29280ef027f207416d8288826303e4038849d01c6026c804805500f20024044905103ca234433d948881f31274071809b00f200240ef81e1009a00ac0fb903b01f2402421184290dbe23e4273905707963edc1d68b3281f31aec26b90450f1a149439d40e380f2003c026804701f240ec07184cd09ae40fc3d4813e81c703e4071818d207d038e007804d008e03e47c580491fba40ec016800900f2015c462903504e2038c09845ab85d21fc2098d0090962414414689711eb903e6007804d0092011c0168079001203e43f787fd0b56206413888c100ae245c48d81bd026202144628885273e23c2098d09702623d8a48dc00f009a011c0168e091f49245e7049074918b06bc0de942f118923068428f951fd2419435c81889033003c02680f90ffa002403c87ef0b56230430e86130a96106c211815b0ad208ac2468819090d230630e8613022a152a45ec20b040a31a244ec1ff18e516ae007804d008e01ec30e841b0c26108c0f084c705e61e34292881d102e122434580d50b0615542eb85ed021e41fc2d5938b17991ff600487fd00f1225670490228ffb003c071804c8fdf1fbc03c47f18db648ca3f7c00f009a012403d80fc89530a342aa42f385e6133426b90a685e75184842428d885a108c186804d03c24e5c08a810e81c71aec38c87770e76038c39e41af8d72549a07cc0f9031b01e4273815a81f7003c026804901f903e603c800f009a012403d80f901f603f640e828881f701e4007804d0092011c016842d084603ec9a894f681f7135c7cc800311f2207435c8fc520d22254460952681f3003c02680471f2206bc007804d00923f940238f9100f200b447c8fbd00a65484408909a80f301ec004842d03ba108c03c80f9098e22f407d84d309b6136449687ef210a03f4007802d008e012491c8f911fca425c29d83110d5e3d8c02882f1138206bc03f899b110e2214807935911421bbc4d1818f045a21142d883a1028206347de41af835606bcaf540fd893a00240ee81e10136104c077900f022a0aac16d86cf1ec63f944af803325f6255a07dc0f900f2002445e807b03ba078484784cd09ae42ac861849d0a4a03ec04d897e81f7135c86184cd215600d4263842d0846003c023930d1f3a436c29d8f6f0622014407d807f1336221480d88a10dde268c0c788450b620e84a428fc881f706ac0d7886d1f91)))) (q (q (ReplayFast.packedGroup 6 0x7743058a550142285c1048207158a2a94ac08cd3161501e602680b1085a108c379803702220c2c03e903b1ec6403c7de82ed00f101f603e808989aa056a03ec423085a0c2c0498fc51ed601e60fa8a96806f4ddc054402f80a21274017800903ba00dc03c84c709c2139c7838f0b1dfe1ab403e809b005a011c0248ee51dda025478b86c1011203044ba88990dee3c4c365871927a21eb478d40c1a6764d649c280c50a0e0aac0764089805e01e426380511dfe139c78586ad093a01f404d802d006e011c77280491dda025478b80891e2622644ba93592702205477c408980a201e427093c280fb3bfc2738f0b0d5a3bd42638ef10d9e4d049808ee112e64be42a380711de21b3c2638ef503be3c4c4c682ef00be092c25e8ee9074206a203cc02f006e014424e800903be108c21481e100fa3c2c47c8ee900f23bb410c804904ce0b6c13e802b1de21f7477c83c1009e3c4c1d286d5045d01e6028802f00fa3c2c47c80791dea108c214808900e2151c36f8f130212030440e80d5878a063a060cf1b0da23ba40ee842308523bc41e5805f05de0eb4a468d6903fa3432044c02f0012014403c807d1e16030477a80370c3a184c77080890fba1542044c8f91dd201640048eff007e1ae424e82ab01aa4e6404d88bf1de24be41c593610db23c4c78d80890dbd030647c8ee91dea00dc20d842308521e3429d852510223b8440b881d0d1653a478b81f5091a3be483f83731af901f603c815b005e00dc0048eff1dea014424e81dd03c224b429281151dc201f404d80ef1de20aac16d89151dda232c01f935912ad01f60178079006e00240ad892d022a3b8477f86ad1dea014421681dd0846003c0168047009214e47728eed1e260c4417889c100fa08b40a381410182543c18e8ef111c21bbc4d188a1108a16c40c58ee8818312040fe8f1f0f1e35da03ec8bf11864be44728915063a3bc423d820703fa063c77c83ed190901e60ad802f006e002477a805103ba01e4785892d0a4a104c076802d00920aac29c853b1dda255c78988e31dc101e601b849d00f2026c07d80fc80f300dc007804700921b7c78d8eed1dca23e4774841b0852207477c94c7072a0ea41b88c2a80a300bc028807d00f2414c0ad407980fa014403c815b0103434c85384cb211501e6058807d00a201e400480e3009a04c4040903f2076132c4c1408180ce01a406090131e723f043678080826301942d4815a8183019c03486cd02b6132c531900f01023ef203ec079005e00248248f0b215602c403e80e3009a3cfc034806500ce406c7b78fc90db6020605681f5133901f603c8051062a056a028c0790c3a184c2638051010213bc058807d209242ac06081312036153430e861306d622242a541318182078403192351ede0dac2d5810e818301a4032901b246a3dba058c00f0082013203ec0c1016201f207dc1dd03c203ea058c08f0162013203ec00903ba078403e80fb85b6039a060c07d098e187430980b1276207740f080e90a0e039c15581df0182282c01540c1843653649fc82e901f61abc060908501f2403a07dc61d0c26182c30c93bd1fb203e603187f0818300fc09840b18c3a184c058408180f200bc7818f0b09e61b340178037098e3bfc2b68080812b465c1bb951881031ab4004852503ba104c076804905563bb44c780c480a3131c03c802f001202040288ef51e063c2c7788063012a1dec77f94331e250256028807909e501462778051012a0132028c0090c3a184c0208051016304442a64093914a4112040c0090c3a184c040806909de0134020850900a102062638079005e00240ee80371e063c2c36684f30afe14940288eff01da012498082ab1dda25d49ac80c480f31c4c017841b084610a4040807904ce20441398271102e0e5c77a8f171dda3c7c77c848906e611f472440798102002435d841b0c26108c30580790e321b7406087a90fba204402682db100a205c40e873b0fe61224144852501ba1dd4054939505d219cc0d5809301623fbc82e40b1a0fe3122049d017000643448348fc5214e433436b937e80f30204017842d08460c340588093001e013c03c80652bf603e407d808d085a106c607827f05b903ee20d8423055602341438a6081f30024049800f005e02c40278079272e038e08f841280f300bc00481dd03c200dc7898ef126c23bfc03c88cb0a4a4d6407782ab05b63bb4062c03f0d724e62049c04d0126010407d40938012013404086bb005e07dc40b873b0a4a024a058c61d0c263bd4254861d0c2601942aa4093851a024c81f904520a2402481d8f5d00c613244b84093851a10b4211830d009a077c20d81e100f257ec020848d050e41fc5808b030055020600487770c3a184c11340799e063c1c7898eff1de21324a73405183ba0784073873901d100be004861d0c2601e401780810162089c00480e3005e020403c805101621aec30e8613012601bc2aa4093809a07dc04940b18d761c643bb87a9009a024e39d852505e501460048079010201ec02887a90fba04fc026405181024e5c00480e3005e020404980f900f2031402884cd2026266c0df881d20c90146a43828d00da0142049d0b3099a425a040c07901f21274071809b010201340388009084610b418580932bf601ec20d8423102e2074244812520fe3082040c49d01c6) (q (ReplayFast.packedGroup 6 0xd2c1bc4f678c065342272c4e5015116562ca87b49ec7200440687b49ebf525c1444f5d8f7a18b40a5953a9eb311acaa94edd8c9a3b727abd321082508ce119809d05253c8e2f782f4881f103c1a48f229ea71a243ba4f5182fe3c6a7a6c35d07893b5e3278ed69e9711b48b74f49882a1f627a3c46b07ce1222370c6e10d493d0e2c385a09e7f0d0c79ec84b27dd3ce638982909e6b21643f94f3386863cbe43193ee9e5b090c079830a96ef11cc3f4885916ed3ca63b28e729e4f0f9c8b54f2586ba0a32791c3c304860bea15ec40f06ce0af278dc4630fa64fb4143458d86be1f042c64f17866211b424447c58f8a1a92023c049008e0e523fec4c10de11da63b487fc9e271abc1164f0f801e05ba785c39900960e5a783c019001e03aa530c025002e039a380c23714c112fe2b58701097e13ca781c32d10d13bfe78c88271e213be63958ec89deb05fc0bd8dc097772d8c4278bba9de30a8cae44eed843a086c1864e8d93063a32415d41310553ba692c9225057645b2772d41305893b86361873c9dbb1f4c41d4eb986ae1f1c3e187328ee32094a34476b8ed61dc43524e8d861e3af412d802a9113208c4444e81808e01241cd4e4d909e3722711c5930c3d2b6e228816715b5384e2a8854f0a0656425c4cb89171a00aa708c64d0fa60a1c2c3817f2ab938260ee930f0c822e32496c7c9125937e623995729be701d40d245ff9262223428f85ff0b3d1c5622282c3282620c20b5c16b125a0e6c1ad87149bb70d5420f95ce9ba30a2c149806926991fc642587f0848f08e41cb4245848e0914adb4c4d88de31326d2c2970579341e31e852699771f1c3e1867a88bf117c2338e8698eb1c3c3d34c5190c6122a626c85d0fb130de0ea85dd03510c8614e832105bd30960ca95b8870f109c1c382de9847201c9a64c1f8aca1e8a3f0c5910fc230563e188e28e43567439086a49823132c8a14c0f889e059c06f81ea97c726945f0c9b3050d2f7e30186070aa92ede38186a4976712f432c854a96f701040544b7186ae1fa41e14b6f80ce06923b7c4750edd18663b08618903318fc40c4b338ec2263a1e5c17907952c463188519105d2c3e32094c2961721543ec4b09887620b2577c761109122960798243061d1dbe3b7876911492bb63e3823907352b6e11b839495b31f3443b47d98ec21f62531c65d1d7129860b1839494b719743b0818a93e712f42a749db8eca15943d249d9843e230a4e0c25d2645268e28d927a933b057cad7423f889e08fc3e383969143212c3f48b7681cb0394450499b847e1f1c1cd498f90aa4db24c6c70f067208c414547d98cba1f624c1c10d288d25fe0ef8359261125c611e8163073525be4258da292d308841ca495fa7f2003c9fa472da66e1cb24adc15902ce00aa4abc47306ae1c3442a88cd26da1fa446083bd0eaa1d6c1e183c50bde201c9e88029034124b622893fc924b167499f491f88b2116c6ba4385889e109c1c282dc923708c41cd42a5884e106421682a4922f33840c38c9491e3127cb0148e9997a3a040be8d8e91c70d6c3da45cd8b9a0ee2470cbb3176e1a92466c35b0f864dd2462c7e726e11c86281872091870d6401548c18f8e207a452c44f26124c5c1ad86a4914319040f94899a5ce22640f842a5a62e0a94219489b82fe16f244cc04701d5225638688550f4922261ad843290db127c5b740b7816e0aa21c0c381086520660b581f290270e3417047fd8ede1a923f8c7e910ed1fbe42a81a68fbb1fa42a947ad88a6039417147a98ec60c9c3cf478d91b61eea1c5c45107151db611c82928ebf0d5c3acc25107851cce352868704ba0f0a38ac2390d491b7e3dc896c8d0f1f8c3f586a48cf71d5c3ae86a48c3b114497346198ad61e92309c231052517de32c85508b8b1d643af86a486fb142c1be45ab8bee3a32156c43d055916a635c93f68b3713549a0458b899650da179c7c905e5157e323930a862b1aac68340958d6e0252040c0810629151622087148a4b0414628435588a255fa10bc21706a913ee24c84fa8a131264474425586420952172c65105c90a1e2318286845f195411741d78cba075a0e6c639039908ae32f822a89c700fca9a40fb809203ea270c063286912a603a886c882718b4ada43b9807a465a1dac06722f90ece2228da48757114c949438b8c7e54e21b5c06112b50c7622681ee827f1b0c09f42f580ee268a12ac4750ede095499142f386ae05aca3542e588d220da146c251281d0a1e32693be84e31f8c3f591e084bf195c23987f2845f13f42b18550844f0364975421181b638fa0a0c33f0e1e05020fbc7e9078907961d5890083c311c491d41d78eda1f9442041cd89fa158c296418b831615420c6c64103e1062e9fc80710a95062623a87631085050e3f2947c82830364229823107f64c441498427011a02641ca815927c904fe02482db048104c61da840d076503f601986af132d038e31e84fd0b150306033813503860692058c1df03c20ee204dc1fb04062fc204ac377045901f635786f480f3518c1164051874a093a017c051005e02c403584e90d0e131403c85dd015101e6017805100d613a424e80b1013607840ef802b05ca013400480e30d0e13142e4842300f207dc108861d085a184c088830b0aa202547b7859b00f902563bb87dd0127037439d407d8012) (ReplayFast.packedGroup 6 0xf944ab498d87f626323e2c4610f890fb61f68f2485e711441794095807602522cac10b1de10d861b08594885b10b4017872308360b8a464c063119116fe32c85be937f118c4df43598e0a48ba05bc3fb06b202dc19f89f68f171e2c52c820914351e2e0ff820314291db66808209193102de1ac878b0f0e15cc096877f0a8e04bc05b906901a6036c08381030a92218c42a876d09e6056c1dd829125fa32ec250845103ba1d944258c2303d24c3c84b90451d6a2d4c8288ae6a0d30e2492990c299770d5c3ab8cbb0d0e19ec2ca802aa093119c54c4c238f0e1dfc3bc880d10020e6447183571845403e2e490e28f170d641a2878a9d03080c5544cf58d1e1a743a14c159912082467848bd888a20b23c5c3590ae633d40838103182a1e2c1dd8291052608dc740849d0dde2764015880d1002165483a91e111793a0632f8359016e3054431878b0eda15cc74084f30be21964971854b09fa1d0a740c38b071130561ac8573102e1e8245ac20d142d17de1029048816f02dc3c387570efe1de41ac85730bee040c1fc82910c261db414992fd046e0d5caa2880d10020d5409780ef1ab218143da93d10e5f197c740460d882a0f122fbc0b70f0e33d205bc359068a0ff41ac857320d213f4832870f07763dbc3d0872f0bee03cc0848107020602dc2b9870f0f421c8c0178d89046e13f443188551096197c2f785dd05ea4fc485b854b2606183431388b5201e3a0460a48b588ee4d3434b88c3086a22d47fc90f3041633ec87cccf1050e3402879cd9b1e47361c1438da0916b08140ff8d351a5e348c4178469116a1f122fbc54f0bee3c8a832c57301ba1ce42955061a0c2419267accf506b141a61fe89f720d143c6436802aa0d30ff41ac85730e1e3dbc6c487a1046e13ac834807721d317bc2ee84c4a0d315cc3d0876d0e861a741dd854f25c6042408381030c1a41a401589d902aa064409d509b8032003c077459382aa164a740c5311552082c52c4dc58c92192c3238dc486b3218c81383590f0e3a043cd88631ece4c0c7484359a1360d643c2877f0ef243a4228815f101a206c1cc835706b63dbc3b68c2286b3218c81385dd103620344318e8106b20d5c1aa8e9086b33a44981815f06aa2f7c0ea835900ea06a2876c6110c36154260ad1e104e23052874c8631d21438e03a84c4a1bf006400780e6a1b71bbc35250d78bee1312869c7e10be126164c286f4a1a344ac265912ca19b4994266926c8e4349f4266928885431a941508720a19344a489284cb224d308e3d094cd0eba1d5c61150c78042004c07550ab843242aa861d2fd052142ee24e90b78c22186c2a550af88924f7a834c29100de41a240cc4511031026e32f809a9d033a0419c90aea1670b4429550af9d020fec4fbc70f0c2525c64fb855913e10e1e4ad92e6847b113c11e8971070e0e52855c21d05bd425e8208ef72096425c81e4e81a136218c74090a7a9fe3a4284fc18f05213a0684d83fd10c6203474092eb1d21426e4319026a12f015c2c54e819d024fd2834c2910f4213ac9a645938b2641a2849cda317ed423e35e86bf072d23d623188f5076d026e04d8bc304122f7204dc09b03fe2f02845cc0d04062f6a1c3c44f070d42163128623170941fe34695fca0eb11444ec8399072e08644ad5071868a04b21ddc219077524e610c8938a0db357c3958db081af035c015506986b25472275c68909d5419655281ff14d54186102820b14a9268e4d1928ca0bb0294096493984360a2245ec0ef025d227644e89391a552276102820b19ed0e2644e8389113a322c1048cf2913b083445e4389840622721c0c3890701415e4108357294d414e8a78be704122f322cbc4c50d2a165a748ce91041608145ee50518ab25772826c45103ba230e98b88c30865063606d818ca093080c5175045841a08146418319190940fe5fb831917f140ee22881dd0d3602dc4445035956e368c54a502b8ae603640975027a04e080c1068bfea04f2f0c1028bcca047191caee501f8c8e16e280dcc9f1b46330a80bc63f0755404e19b80a1024a14fc097500f87e202843828916a01318143da47c58c9e061c0fc47c18f821f12802c45d08b637227ffc4150fe53fd62008ff5091d3fee1288e4e9ff34c7c4174ff58682318a7f8c34b1f0d3fbe0ca825b078d245e12c829091d3245c4744fe98c7e07c27f2c6a5002e09027f0c3ef04a200440f04fdd8d86090277ac0732699245e77a891695db0fec5764fd981be05740f54fd18042006c087436386c610ca7e6c65b1d7502761fc8237013a0a227e4c17903f10436086830e887f10fc31792da9f8b1b043e54fc18bde056a7dec1eb0f7a04f4a9d4fa18c8205747d04f2583223c927dbd2f7050d3ece21d83cf08263ec698393a49f4f1f24abc4f1b830e3c6a072c45301c93b762318edc855f10f4157837306ce55227d2c43706f53e8607081ec92430854490824a9f3b10ec41745918b22187a7cccf0716f53e562e587f49f231bac9d44f8b8b0e128c2cf4e8788c211a47434f87852e10f443a47ad8e721eb27c1c34327dd3e0627794a49ef711044184f798d121b0c6e8436d91ae21d41b682be9eef10042454ef99df2380a7bac3ef07853dce11a82e0976f1c245db4f6f880a1c3c1484f6b8fd22122450c47311410ec61e883b0866b112c19a956886f3))) (q (ReplayFast.packedGroup 6 0x30412484c704ee09fc022842f0c36107430b82190142046408f8487017200ac09d87fd0a7d20fe1c489b5107e08040fd8d30907f36741038cfc8ffb107413b842504f6121c132827f104a208c41082190ffa15c42b986a510d21b1440f453f904215c42b985f110d216b440f40c18492131c13d8265084a10ac06084b3216d0c7e29c908c818309dc132827b049200e40608067083a109421581c90b960f0c243934b0a7e132c8339041202a42f418f8f968a7f1074212848708560f0c850901120c640f47c9831f874e48ca060c425085603041e191d886170c2c26784d5210d0c2e85484cb211903062638045272a03048339041202a421c40084d5218242a423e81192a1e3da2060d14f1046208426580c10fea40441d087fb114644b4a1d40c18fd61b943448045083a10ac06087fb07320904155912d207a453c37a897711ca0c7c23d900d20ee498404f4039849209ec13b826504fe10bc20e8425085641bc80e904b061642b403186db0a7e00e41d083a721ca20fc372830d21ba0bbc9b088d1124653b40608f9f10021fec24490e721c20e6423e83751c0d20fe41188211f2900e680e90ad1146232c0338063092e085483784c7008a1094215883f07861fb484884c9218a07249ca8119023e3dc47a081a1015a00e4915483fa03a42b445188cf26be412c23d83db07ae06ac0dd83651f3e030409a85d302e514fe13f8265203a0c2c856827704f641bc7e58959074a233c9af904b20de11ec0da83da861709dc13f904b04ca407413d883f0a7e40748378fcb074a10ac21283c1085e0c2c2a3830d12390c2e80e906f1f960e942158425078210bc185483f84fe099480e827b20de09242638277085e109421584b321ca0f0c1d3883f12420c2e185891da09641bc20e84251239248641f827f04ca407413d906f0492131c25990e5074e10ac21283c304ee412c217841d0a8e0c3448ec48708f6383241fc27704fe412c132901d0a7f0bbc41f424984f609dc132827f084a10ac49092f90a7e41bc80e904b04923f2c48e90ad299613a487283c31c1e403a48ec53f04fe2484132948f2039092602f8959074a4d848568249107f465c86e453f92424e7c97c827b04ee0994805853f123a24543678e151f763d5441f8fd5074e228c1258fc305de151c7e9483fa99620fc7e14e158d9e53aca1e907b299620fc833491d84ca14fc490939f1f6a24748a7901500c212da48ec4e902b514fe13286fb12ea4cec29f86c70d9e24748a7453f84ca09dc13d892120164be441188210a7e385448a94c507423d6c7b08f7d8dd6173c3fa4f61a73e4be49b094c50742208c41085cb0fea1b9441f90b49eb7248497c936104f63d6c7b090770a8e523c8334f5b92424be49b0939f27c23df487d8547107e42f270ac53f04ca24849cf8e15096e405270ac26504f6109421594cb216d2476215842504ca09eca6583c3093a209441182190d4a4044362902907723e242e480c08a7f48e4a6592390002099413b827b1242402c37d897526764be47ad806324da3f4470a82ef216a421c29f891d2476141ca5a923721623cec16d942a9c2b018c930841d084a092c1d0848708f638540dd8f970b9603027e8c42f1046109441082e9061a092c372917c9eb7099413d926104ee248480586fb12ee23949cf8f5b05d251527add01502b6499402e8f5b00ce02947e8929303414996053815a9c2b38540538caaa473099413b827b1242402c37d897926be4e7c91c9264a4db24540318f68a4cb4984215842507861074410848708f649b480a902d24ca4b6c0ad80a7199a1f4c2ec8cc6a5b706ec7c480c1252716c49d052659cc60f6c0dd92651f1149b603190bd074e398c1ed81bb1f2e49962ec80c0a4c3419c031900ca477406403190a8a47310ac212826504f642de1e19234a0174be4212842b201640dca518fb9216e0f0c82c83a71146410491ac5c923b307240d150b7a73e532c41f9040924309dc13f897312421bec825492192e609ec13b826504fe109421586fb20de407449090ad00c647643e6895d074e4f841e18fcb11a2072449190b70b6203047cf906f083a1094243923388f606ec65c522f904a208c10c86a521221b141dc90e0a3b309fc13289730df6248485691d901f240728ecc27f21ca24848568265203a09ec837882310420bbc86e86e5189e515c7e5917d87423e52490c27f1242532c872492184fe099413b827b2122125424e901d20de20944118425085608643e686d9074e0f0c70786a50d4e1b0c36290d921c21eac49090dd22fa465e17685471ee145f680e83a70db201ac12588cf12761f6c2d884e925fd248617787171241383e80e83a7085e1094373830d21ba0bbc2748e0ea2df5134a2290eea29f1b343679014a28742b484884cd1e1944b635686ab2139031697d80c4a2532144a6f4f1790c60fdc78b51278e56315a892c44d03d512ee03085b7097517361ba85cc8e7f010c39f50f38c72506286bc44b067a1232838c0a120e11dbe410876e9e6b11bc79a50cd806a1ac42564e378b3a38da861c065015142de36d93d2a12f128c2d04fe9889a3fa2834cdff0e563b12822cc530ab2315a787c01b1e1d3d461a58f509e4b0f3c2414ef188261ef4add4ddb88d207e265dd0d70a9d308e86684d909a649825b8c3e516e127de1fa8dda92af) (q (ReplayFast.packedGroup 6 0x46684388231042428408c85cf0dd612cc35387f5098e0e84127431f89b251e400280f909721b7426c86ad28e6166418f942d12f61be448c867f205224842e68f88863f001407c84b90dba13644ac831f12ee40a41dc8f8892ef1364356882310420154127839f074206f47be8f9692b31ab426c94730b32001407c84b90dba248402a81bf073d248609a804b104a186c21886110c12086480a902d093a12cc7c885ef047205ca36ec4d90d5a109421587cd0d960f0c37c897512e64cec97c9475202a40a403a83b91f12172409a81c7034912e626c86ad10461b1425c86cb0df225d44b9897b26764be4a16947328ea16643e583931f1206f404344b98d8a136435688250c36208c21886110c12086425c849d0d4a3e4436386f912ea25ec99d942d28e60c7c2cc83930f9512e63fd90bc863f40b47d58055037a0e7a08cc8250c3610c430886092142421c24e8f9081f3418c806811920ce03e483780391df601542c540f980723bec08c9067099a403413c903701f21b7418f40f9a06e403407c831fa9ce41da07cc70f104a20843ba82e901f1046641288230432127408c906f0d7e1b8208cd00d0432001401c8efb00aa046483d86d909b24c0426c803500aa527a08cc49d104a186c41184310c22182441084b30b9e1bac7c884c70fea1a9c38583a1049e41ba002c03910461094410842b0782046413c80051df640348378fbb0d9e0c7c83d895920c64c0425c802d20cd12e6367805512e625ec97c939f285a228c25c817f073d0c7e01c80051df6403402a8fbb023209e4837943d11a24be4a168973063e24844acc4d920c5248618a90791d823e3c018950c863f046413c800520de40347dd943d25f225cc36782d3224241ca002c11904f20014490831f203a3f2c02a9475036e2344a169091006a01fa354c53921b90c7e08c8005124210ac21283c1063e2564028899f20421aa44bb84d92021267e4ac80510d96248402a947511a24be4a16897322423f3c0db839f21292566365892112b21bec37a84db09b219e480883a728ea233c49d87d7106a42343cd90a492b325cc4bd92f9285a51d47da8053036e0e7c808431f800a1b2c08c89210f9a09e4215842507820c7c19c89591f6a409402981b70f121e1c3be90192042136c35486f7103e25ec760942d1f1200c40424959863e1b2c02a947513324be426d84d909a625cc37a86a712b20d9407881b71fa61e247e34959904a208c10c90871fca1b9c84c431f80a20c7c3548fcf12b2408218fc6cb0dea25cc97c897709b651d418f902492ef25dc02a897c92ef3ed41d481b71cea17bc65f431f89b2134c18f901480a32094028495980aa4f84468942d036e021c0db805527c22344a16839f09b6134c843831f2131248613c80391e1a3bcc775943d25f225cc36780390dea1ab4780405185a63b82002c11904f210ac21283c10072208c410800500a200b478e405190462084028902d005b1bac016405180aa014437590e51faa528c0db88d1285a42841cfc4d92a7d014602a849d104a208c41082190d4a1a9c1cf8921005a01447ea492190462084490439f904620841cf8921805a43921cfc82310421364850802d8b8e1fd2002c11904f210ac21283c1007200b40029143073e1bc626983d8873f00e44bb8f04800b444c1cf80051e1a3bcca2d8f00800b0e7c00286f0873f208c4108fcb1faa3f0c7df914f0fea16c425c944917d100161d281b7000a2564a5190ac800b208c41088cf11a20e7ca168005010a16c401a87f521411bc680e8fb5202a40440db86ad133d00b601c811904f21b1c016901d1de63ed480a902d09a61bc4a16897b288a1fec81446f1836e134c043402d8072046413c802d0dca439478e8fd5217a134ca5181b7293500b601c9113023209e4215842507821bc401683a51dd63f2c7e184d3280624824dad39f297d25de01c89679e1a224e2658f00805b1b1ca6292f912e609e40168039215a42d49b48f0507b31364843402d8d8e531497c897311a250b4467935f0d1209e401c892111260ce401683d91e1a2fa478043d98072134c8a1402d80721bec78681b707b202141b2802d048124867758fcb1fa6134c9b448939126131c627489390423a2420e84251cea2004449884f091639b2449d0e709a63c8208cc03905221c1408c4249a14a13347904119843210ac21283c100720a4435f8805104a208c20e86110c2e1a9424e85d11022205c389848902320924490896720ce410444990c092cf25dc2668fbf20c642742db896692ef3bec77583a70b6e2cf2490cf1d217a133485047fd874e0eb47dd42499de6405426690108233184430b849d0ba210ac21283c110422cd45ba8b810fa641ec81680c1874a3f5201cc26504f6092401c80c10232532c8a787fd09963efc808906329464be44b987fb11cb44b437a47fda29e1ff208cc0c10072092413d827704ca04648a788e50ffb419c80a8fc3210e1ff4a51491d890e21a2472c4cb11c914fe85e84cb214104660608039049209ec13b8265023214fc26a88e48a7f3f1c82390190a7e41aa472cfbf2022418c81e853fa9460e940da9470823301ac12484c704f609dc02281190a7e02a23fed2f90d5a4b9229fc42500d610742438609098e529497385ed02773a446048c4703fa2fc208cc06b0a721274215842504f6) (ReplayFast.packedGroup 6 0x428437d897b285a0bf47df85cf00a1015633a80350a2a1bf2003c00b000a09841338039104a186c411860904323c34782849d0dde1a9478086a70d861b1411a8239092a3c4478c86fb12ea25cc99d887b00aa3c5429c8f090a4e52d428a8007094e015c36f8eff0d963c844008f1c80af1ef43938dd880ab3bdc7868f111e02186c30487470d921c5c02a8f090f42149c28a8e570f7a129a02ac53b0e9e3b8a005c057000a099c01c80551e1a1b3478086ad289600141318261083a10942438219104620940788039000a0984131805504ce3c3402b8f0100c23bac07c8f1d0d5a046400586a517d225e49af8ef71df6208423d8b5d16962db42f485e30bde16cc3e98b6316b228cc1eb8627109a092a005cf0117d225e49af86cd1dee3bec20e842510421ba478a848708f652fc9d0800b265616cc31581c5106a1f4c1ed83d7049706ec77841c59d2a12fc75941198b621a1207cc5cb00a1018602b800504ce00e402a8f0d00c252fa078c00504ce00e402a8f0d1e02015c36686c30d8a08ec11c8f1922de25d499d83b91dce03e4366806100163bac2cc81c727fd015e00282670072259c02ac4b1000a099c01c824f228600141308267049e412c131906f00ae12c4848803500aa221c442888b26764e7c9af811921ba22a40788f708233015c41188210dd212dc25a86d70b62439402887f510023f2c1d090e7036e48c2078c035209641bc0788fcb036e0dac87287fb1002438487386b508fa500425640f1a09641bc20e8425104206fc243847b07b60e8497e90dd0da6396c2d8805121ca056c3e985ef1999015600282670971014641188210dda0efc3fa40058072001402880551de6404426c8035102a40a4404902d062a25d44bd933b285a027c1dc85991f12012c1c681d102e604d41c88fb480ab015401c805101e23c1403180f98072162c78040f18232015401c800504ea3bdc02880f112e64be448a8ee300e21b3c07c83a112ea4cec40a88091e323c74a1e8eeb0b92071477383b91e01046602a8039000a09d477b805101e225cc97c89151dc621ec26385471e2a0bbc9b0805f1dd612cc78e881b1e4220d433e40f98496228c17786dd1e0903c602a8039000a014436786f50d56205478c409f8d5a1364a39408589b2423202ac005102a015497c897300a21b3c472408385b61d0a02ac05500a2001413a808309b61364269903d122a4d8404290870a724262042d0cb2152151c7b6408380a2001404f8083010a2622041c0350105027e028809f12f650b4042803510d5021602a800504ea0144042897326c2245484c8f650a8e523c843409fa25a2462042c6cf00aa40f401a86ad0106415437c86ad12ea25ec99d942d28e60ee41cf85991f1a06ac025838d02e604d40d98fb881071ab4411838f0d8a1f2c2cc84ad264e2462028c00504fa407401c80511f96020c8488f0d00aa135c8a190c51036202440a90e721ca43841d686d90f565314467893b0fae20d4354408384fa00e4786805504ea412c41288230432424401a8083110e221499d92f926c2437404290ad093a1b9c35286a70d8612ac86c85150a724312042c95d10124392028c00507de0fec202827d203a00e478682752096424401a808500a2027c435849d00723c3402a882510460864443888526764be49b090dd0dce1a9491786a704763e7ca3981352a29027e26b90c50b9221146f9868900260902028c039000a09d413e8f0d010a127480e8055209620944118219055608d402886a4810b3c34848901d215a450c34040518dce027c86e400580721094215800501f20464375831f0522407402883c3010a42b402890e5074e186c304909101e20ce416982d121b214bc7a0851b1cf103c603a90e5104617347cf896101e24384009823704761f2c2f385d30349173609a85c9038e37ca078c1bd12c203c487083652b61021607c8119063e4074375800500720a4402890e528ea2344a168055096242448a18035010902ce0de8f9e80a342443fd80390dc200d42e688250c36107430886090856086433f90d905a601443be87430f26437429494fb009204fc7b8839900da02cc09a90f08dc3131c25991428cff4384400882721cd02160df80848b9b015401c882310421a2436186c5047608e486c90e12122173485691430db61b848be94c48b9b424487080551046208425985cf098e1fd41d086e1298a19fc2e68f9f026a17bc2f181728dc300d446588d1267650b41dc90cd010a3e7c2cc86bf83564ffa25cc0392286020a18fc70504321afc18f86eb01f22094411842508561a943709015100a0f0c85e83a709711c4e2448b0521811b8637084cd0e1e1c4c5bf46e18dc2201485046e18dc24042375c11901f200e410c8f0d0d7e1c1441288230d4a1bac4028f1c8dd73bcc370c42508561f341d383c309731c3c5a2431f904a208c24e86e0823303e400280390de60a4408c8ef31e021b3c35694831e0a0c7c000805b1dc612e437a46dd8a8e3c5225cc6cf12ea4cec01c84b90a763c2225cc03912264e1476f850700920b4408993f4863f00e4a418f050d9e208c410831f12e64be49f094c51e3a0e847be431f8d5a1b3c37a41198232093e26986fb09a6015ca01411980721bcc14880f9000a086418f901100aa1b3c08c947525f225cc4cc84db211a448484a879300a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac89d859d22b91b8609e81cb148e1b7c5ce814b1656187430486031c12190422881eb037606e434e868f01b21d0c2f583d9102a44ca1ecc13d0396291c36f8b9d02962cac30e845103d6127408f83d88dbf04f40e58a470c7e4b9c226851315911b761a0956a8d0b112434246a9814613ca0e5ca070d522d8c09e868f0d4217742f785e7174e2df45ce858703960fc436e86b5171a18b425186df16561f2c3de92830b3e11fc4a289ab16111b7e2f38b9d0bde2df435a8b8d09460fc434e868f06ae187411383550c0617ac3a1880d1bf22eec95946dd8d5203fa0e5c5e7173a17bc5be85dd174e281c3548b63027a1a3c3508b410dba2cac0a78a850f96072c2518b8d0d6b190469441cb8f7a179c24e86b5253a072c40491ff0b6e4ad236ec5dd0052007c0d483fd140e04f436cc0a103a907de1ab847303ed1b1686884d309b249e235fc70f11c11ad634786a106ca0f3c3de87cb25051aa69f982fc8d4f110498984128d0b0d5c1ef83988bd71cac57a44298b9a2aa41038a1a82eb0fec48d40b381664c3c0ba81dd096e177c85181dd0052005c0b78fad0b3a2af453e81fb147905d6059930f2146127485f841b03ba108c0ba8429039e074478f848b099a03fc2f5815a8853428c20d81dd085212841cc8fad0b5e0fd42ce8a7d16b207f455e417581664c3c85181dd094205d47d685af0b3a29f455e81ff0bda2e720bad0a3093a42fc0ee8029002e073c0ba8f1f0bca10c6266815a81671274215841d000a4304059839d0862073c1248fc08863001480390a509423ebc2d78430873b0e740e8839681674294002841d085600a400b80b30b3216747d793fb02e51a0651a8a7304122df2059c005200e2084014801709421a042d785e30ba61a140b680b3146a2e045ba8b1d06e642047a883ef166902ce24e90c1214a107400f80170992092486a80b301511a16002841d08564fea340c005083a10ac34093fb16491a0600290070052005c1b2837702e63eba33fc49f094243fc880861e8cfb11cc5b846758c9244a22e7d3730ccd17362e68a3303f629ba2e6c20103fa28522c5c9b3134e162cae690348b67007c00b93e7009909d60ee863b04e9162e5cb8da315fd156e5c9872b15f514c696380a88a37218c4704511868e123a25fc47f097d13b64e781fd13a912fe240925489732d4c2518b58896f1e2ca0244b58d924482062c2b701890f5e3a988fb07ad12be2258510895b2da44288bbe89571a7434b868f0d42238423ec84d177d10c62ce837716490c7e2bf831e87b304449b143bf8c7210221dcc7170e590e7e32a886c8723195430f438f89b230421c6c4491e2d0dae19b823105c10c7e24e95f2862b19bc335930e85fb1a7434b868f0d422382168c7610a9509d64108657261d098e2ce84ae849f080c125c1ff18fd08ee23d950e838f11346d441c59846432208cc559113903fe29884ec81f31c647a9873a81e320043d340d58e4a4ba2059c11f03e1027e031897c810f00d40df899681071bc44498f0480c3026c4738bd680af1e3c2464055a04e2f5c62382011811014e8298bd7188e081c5f84051a76a3c2426990a8805b0c2c0164039a15a00b684884c92189002e0fa8c0a800f208c410802c800b10bc212842b00720014133826104c6001c263800b0dde0bd402980551e1a135c02890c480ab131c17a86ef085e109421584d909aa01447844053898e0bd4377842f084a10ac780909109b64234028d351201e171c06a400b800e002c002826700723c141ec90ac800f002c002826304ce001c028906700c242b2028c00504ce098c00380510432015c36280530dde01dc02a94510105018603086fa810743148358fc7287e0bf202ac845218a433c0788f9b0df64c9c1dc405380a2001c005800504c6099c843908d20c6424437786fb12f650b417e88451f7d01460058005043201443628057210e086400280510d8a015c00580532162099c8568007104a015428385170e860b6c79d40558d5a00d4a3c84aa80a70014133800b04320144362805704c2155c01c88250c36208c30487230a4e13cc843851516e63adc9e887a080a3001c002826304ce08640288055013e015c353808700a61bdc4ba897b267650b4041906305fa3efa029d0911f9600d428a8053265d021e02b86a700ee03c4043906f20c641e44928f8e810f021c2ad80f90a2a50b4a299090810f24fc49e888f12f6021ca2680b281f3156c0438515037a3e4a078c5c9038e502a04fc0550e460144003800b000a098c1339067215a01848b74083806a52d2030c97b285a06fc043405580aa0144003800504c60184361823b047241cc84a90ef22de25d44bd933b285a027c1dc82fd010e16647d186bf1f9d018602a8051000e002c00288250432015c85c9087288a00d448989751e764cec9c28507010642c202bc8251046127486d40558016001413388251046086485690d9093a1bbc02b4051800e002c002826304ce209441182190d8e014402a90ad21b2127402bc6c30d490156002826704c2098c00580070d8e00e410c80510aae2094411841d084a1b2c364805500ae1b0c352849d20ce13cc85a8b7f0ef21c4a02bd07301fe1bec4bd942d05fa03e47e740558016001413088250c3610c430886090432410482c904f093a1b0c7c8405180aa418c84890870d96) (q (ReplayFast.packedGroup 6 0x7a40ff8ad70176197c3a3849d0b164d8c3978abd153204442338839136e22b421f8a9f016e4b522c5c0ff1b4e2af454f8f57087d15360f4884d10a62db41a38c7489271994249802d0e721c8c0f487470a9a1bdc3208a0f0b1626dc4d38627105e11042228add152a4c0c409458b8c9200b43a395cd1072119c3b28a988a9b2a3c52f8a590c4e111429ecff92b9913c6426885316d912ee41c845d08ce1d945814493805a1df43bc81e30cbe1cbcac284b68147127c378402d805a028c13a85ed08532a2c56881fb14990f6e42b86728613189c3338965134e1cb481a95dd040a2b9a174c4cb22b509362f680c78b9a10a452c40c5841627aa051c1cb055200b634e80c7005a1a3c24e849f014603149b180d58e7a149a062c02d018e1a5c34e87750d1e127c084886d10d5028e34b869d0eea031c01680a3093a127c9b1852901ba282a016c6970d3a1dd4063849d093e00b432a854d01470424505402d818e1a5c34e8775005a028c0e580c51f822112062c1cb0212056c278812d065e17bc1b140a3805a072c34b869d0eea031c5058109018a0354236832f267a056c3c580a3025903560e5849d02b61aa41b140c58d3a1a5c3ba802d039621a440d846d065e056c35080818bde1e2a016c4ab03961a74347873b018e12b406284ed10d2031c400880d103600b495392a325521eac355849d252e1b3434e868f0e764a942498080805b11e4063869d0d1e1cec24e8493005a4afc95c92bb257a1ab436587ab0103270c5c980d50de900b624e80c7010200b426592cf25164b343d5869d018e1a5c3ba82e9093a00a400f849f049a492c184825126c616fc5d681a90b6e482a126c6d70052007c031824d074e233c468935f1276248c1ed87db097606ac2d881a1241513b624e92ab2582132c96840c5818e1a5c34e877505d21274402881725564b0496c92d7099a1b5c8ab8273050a09fc92892730006018c062824c895b15645c94321979e0c4a063c6970d3a1dd429e84ad0b1615a42b1866d0ce21a74347849d004a1cec5bf80c7261e109420e80050e4a020c40e85ed09160c8444c84ed085229ba392c01f002e17b405440c78d3a1a3c39d8009018e4e242ad458b839612b434b869d0eea162c36f887b1089020e04191428b17072c17e84ad8d3a155c3478571039615b42b3858b095a21a439d815b0e5e1cb41b187250ab64d1c3a78ad08b171a7434b87750b16106c441458b8d2e1a743ba87470a7a159c2b885570396189c23e8883083a112c226930f0b16190c333878b0baa3712441d517103657122c5c9630b16259243dc44d26350bf617e89ea90db1cf4a97486b8d3a1a3c530873d0a551bc632086f08dbf273c0ff89d48d43113424342a98dbe0aa41b1c3631a7228ca1b1c20d1d010aa636f802910b211bc5bb886b10421a743508025034e1e2c0ee844d267a122c19d83f705520d8a435c6df108b2754409c20313911b7e0f486df0d7e2b441028b688e9f189432582050cce57745ac896515ce269c113841316351cb65a98205156d1c9624e92b32592133405091608d7f11bc35f46df8dbe179c410865f01fe11bc42c84030916106c321945c8e0b2b440ff8a8a8dbf07a4382865f0dbe03fc390c85925a91c160f48a0a8bd712742f58e8f09961bf626991368d7f2164ae841e990aa07a22f5c49d252e0e3c95c459d893e1e043bb952e83d319740f4451390a62c2217ec20513a90b4623a859c83d3575424e801f093e00943b08555021e15cc24e849f0cba0b420e5c1cb05fa2d8a0e5c6bf0e0a2cac23c81cb0d3a1a3c014801f002e009407f8ac9140e1144289818d148e2e24975930302be089c1fe85eb0e86475c8dd847f08f6476c40581e88d7f1c14595847903961a7434b868f0d421afc23f882711c2281c07f8ac90dee144c52383fd02be46ec11387428d7f1afc37e46fb81b204aa35fc6bf08f61c145958029003e005c01286fb0e422e242f781cb16fa1c941fe881723791c960b281d1173a128c40b92848df711ec3828b2b039612742f78b7d0e4a1bec0e886c48df7072c39283fd093a1bea392c49d03a6073c8d991b9099646d235fc6fd0bde1bf435f872117191afe35f86fd0e4a2bd45be86311b4626ac4a281cb0bce17745ce8ba709463d0a392ca07066e2df424e80a103891bf637e8a4683d3005c0148025003e2e240e5869d0d1e12740f480d90e8617ac8ea91cd23624714265811d024213cc5be47218e0a2cac23c94ff01fd1c4e251926a8d7f1a8434786970d3a1afa382c70508f203fa382c36503961a743478029003e005c3508025140e1c145ce87cb0f7a1c4c0b986eb0d6a1d0c5c485eb23ad1c4e3828b9d0f7a18b4503843703961a7434b868f0052007c00b86a1004a17745d385871de2168c23f894b128a238444189ab0dee0dfc7bd8b8904421c8c2f580d9067e0b82382c6fd0bce291a37ec20115911b16362872122611bee36291b88dd700a400b84530dd51bde24f86410af61bc606d85288dd7036480b817303d51ba61a38aaa8dc3204ca8146df8d3a1a3c24f864101b614bc1d5873c87b31c8c29742fd88020f648b582fc87b31a7434b868f0d420f622cec76306210f661a188e08397072c25b81cb148e04f434e868f03721b7c5ce814b1656114430e81eb0c0618243208e09140e03641ec86e10e86) (ReplayFast.packedGroup 6 0x2cc142926f26c2232c9ac952900ae45ea059c087010233d4952849d257600f41449151068213344f840878002020467a92d3093a4aec9528037007a1a3c00b8279048209f4133827f24de1124926915105de133458395c513e100de34e868f0e86020401e849d25764a9496584cb13e20d0401b8b7e81031c8c00080810ab6218c3d140818686156a02bd42b0a9d00f6000849d27e2153c01e8981285613cc02b870d15a1015e24e80010a9e4fc401e8981285613cc386802d0396080c2f78a4c807b00b404081ca806f000434e868f1c4100d63088609104200b413a8035102e12342558811016500d613a841d084a1a743478087006a015c39e4035810e10a428383bf04ea001420e84250c12127400f8017093e14bc08a811b006a131c01b40358a0e001401a903d1fce0adc57d857515d500d60028001093a00f401a90b51fd61b242e6403d8d62001486e8ff32096138c15b83b8806b007c36686b10b9a4ca40028035007a3bbc7c08f8482370014000849d216243ac7fb909521b21b4c01f86b909964ca2043c429077e09d4304849f0236021c25c869d0d1e1e4c39e4087897609d42148005104200b434e868f093a15d4277873d09563c448588ff7212a436487b86b91036021c83944bb84ea10a42b083bf04ea046c24f84290c121c8c25cc52f14c2107400f84b9294a4b9a25cc42904ea1274041856516fd10a60168429068600b413a842900021a743478743091a218c3cf448d883a10943ca87990919129e00b8025022a03aa214c69d0d1e1d0c0028821093a12ac2ad90b11fee425487b88171036203486c907321de0dcc2d443bf8c2200044784037810600dc137848684eb000485d402d8002127424f802d0cd619c42a5402d8002127424f827500590e7e1a387a284eb19b4a71424d899e136c89a402d805a15bc126402d8bda00b4214424d80020e7a016c44d1e965604000849d003e127c0128655021e1552000c02d0002072c126863b2ac600040e5824d0c76149c2538275109619ca13ac4a70002072c12682750a9a2db431d81dd0a4e4c3c002842f083a00b43a384b90f0e1de416f83bf15522b9c5a995cd263e368a25cc4a70a9a00040e5824d0c760774293930f093a429486090d5099212ea253c54d0002072c126863b03ba149c98784a7005a15f425c8b4a8a9b153400081cb049a18ec293802d040227542c088610ce5153625380010396093413a874714a6286c42795cd136e269c4e484a7049a00040e5802d0b02556c0518a211b4628e2293c0010caa072a276c62d0b0e052c77844b98002072c016849d003e005c3c085810152020a059c0b30cfd093600081cb049a18e40168577077e1de4a0c424d849a12e401680010396219c2c0866d0cd21e242d9930f084a107424644b9805a00040e5824d10ce1a5c00f80250a4e0cf49c490d708d64d3425c810f0a9a044427689510f4d13b61268001039613b4016454d803e009401680010396219c9c490d7067a12e40878421091e112c9e44527805a093434e868f0e860d0c01680010396219c3d384ed8f06207491344bb8bd22d2a25cc49d093e4f2a126c001049a072a253c00103d317b40e54001805a1d940f4884d0c4e000218fc863038d000600081e90c921d1c2e795cd209220e2062c4b916950006062802d0002156418f815a881315647e04001818a10240f48001005a1d1c55b872d2b9a07fc10189b714ee28e44d3844d03de2e142098b210927218c27640c5881207a432480c5000200b43a3849d003e00944b8876513ba119c41c89b7134e2754087936310261b7c98185e5094d102642681e9818a00b4204849303d212ea276c3f50a2112ee425854c83d3102401681e909e200b4204877d1e791026204802d063e124e01681e9141d1026204802d03d200045cb80c51702156425d84930f0e1e0c27644bb805a12742f5877f25564b042669156892700b40f48b6d0926294c1018ad6892700b40e9916a881300b40f4820515ad031601681e90a4e19242048627018a155c333802d0e8e258c4d984ba8813124c01687890f0a10241fa848e8927031401687890f0a1024249958503d22db43248b1b0aae189c2f38b590b1755842094493805a124c0f485278ae6283a249c627018a155c3a38492894f278c20989fc8927192422e85cf1071102601685731089031601681e909e200b43c4878527dd000601681e900023cfc27840018926141c016849d093e03142ce85bf2a5e1de400042e9a2820ba48a640c5805a149c10484090af61e143c480c52b0a2722204c02d09261aac3bf84090bd6197c36f80a1096d102624985270d5214ac20484a70dbe07fc01681e90cbe2b5c18f86490b161a02355c02d09261aa4283849d25564b5c96086b10d561e0c96884ed0d9a4ca401a803f22ae09dc00146ab892600b463a86a98a0e00b424e87790ef61ddc000d2ab25824b4427686ad0d9a4c049948973000226d22e6c6ad007e4ca2253c4930a0e00b424e85990b9a1de43bd877725564b0496884ed0d5a1b349b584a68b9b00b424f8d070af61b7a293c627005a07a45478649092616fc29387230e72297c2229561105d16fe2b2802c8a4f127c293852b0b7e03744e745bf8b7e2982249c49f0aae124c293952f0a561b7c2dfc02d0cbe12749b1872f096e044cac3458b805a))) (q (ReplayFast.packedGroup 6 0x1b8c35286bd0d76423c1369101049243dc82f82df06e60adc6eb41a5834a08b203fc005200e01e47909081037e03f2039c3a12102001480380791e4200cc212842b20620f0c1e084b303d1013e8408005200e01e47908033084a10ac02783a100e601fc81883c100ea07a686088a311964d643a991010ff2069478990e680ff095c0274073884a10ac1e180730789013e84080791e42184430b804f00ee01cc8608fd7036e01fc88185d1075216dc1248e7080ff01dc8608f21000a401c41288230dda201c38580fd21cd013e027910300fe027e00390c080ff40c436d804f22064204002900700f23c84019882310421fec8808753117e4be427094eb1fae01b42e58f7f0fea0bdc37290fc809f40c48408079074e013c03a90c10492515a027d081000a401c03c8f21006640c402793e111a250b47eb81b700fd01e68408425085601e40f4809f100a09cc1e141e9800a401c1b988112201027e03c8005210210742158811072e00044029103104a10ac30b827306b222448184079800a401c84090e700f2532c860809f034b001480383730ff6440204fc5a9214901e68738005200e420404f841d084a12242159103103e42940d28079078a07a42d490c105131bbc80741e983920014803836506e23ebc02185ad27fd01e685286cb000a401c82f842f104610740f48faf0086073c2d6807906ca1f2c0b986c1026a43dc16f8fd7056e0ea46f083d5193901e60029007007e1abc03c41e9800a526480341a5800a0a2c04fc289050a439c135903103d2027c0919081000a401c212842b294a3ebc9c088bf25f2528c7eb81c9272a004c85284cb2182532c2e483c303490a2614290e703d201ac13ed0c1099642920f4c27d013e048c0f4828521cd07a68408005200e1abc36786f912ea25cc9ac92f92702528c7d78fd7021f010c03381c30151027e8408005200e1094215810f050a439c35781e922061b2c37c897325f209ac81883c3013e50f486092351fad07a60f4827d84d640c20f4c005200e1abc36786f912ea25cc9ac92f92702528c7d78fd7026a019c25981c3119243020e5c8052205043e86a828521ce135485240ff884e10641ca40ab856a02aa06bc01729c234240fe8d60818f000406680d6818b000406992288163466488481ad2229028e000873f005603240b6404d800202c402640298026506a00bc01703fe0814682401799d6082c6ab4001818e072c01482050002043c56140018052072c10280ff03d22af400b80c501464214000864705522b5c428827d0cce0c244b28227134e104c54f427d800203fc00b80c50146102439640c580020bf2014c0170bde00045a580c50052005c2f685e7039603fc55480a316a615643a740ff8002005c2f680fe84f3251449941e98bce005a087c5dd002d031e2f68016818b005c00080c516da0aa40f440c5800220cc00b85ed09e2072a014c00113d5005e00b800113d6272410089d4803f1f342af4017802e072c0008362802f0004063800104f228cc08785d716ba2aa40be8029003e06842ef84c70d3a1a3c00b863b2ab6264c57380db16a603143a1872b23f509e608785df00021a743478029002e031c0ee863b2ab6264c06d874304f20a241008abd156e09f454a4289947228f4510827d89461cac84a8315256509e600080c704eb18ec76141d18cae2102051c5670145043e000810f06c6072a087c5e902b500b630486110ce50006000802d039609d40878704800300b40e5878b00020744087869d0d1e036498286eb0e760daa13ac1d1021e000434e868f01b24c1439d81d100020cec201950283a3043c505402588d60092087c00101ab0cf479740b381b20b72043c57f010d00d64268da280030004059802d096d00961ef952480070ca435040018002000c2b9802d039602cc4224001821e00041a08a0a800300b401a844d0166000c000849d0052007c00b849f09423d64012819f01aa1554253912502e617c41fb94390ba1035632c85f0804b113400180250ada0352012c0350166000c014801f002e0094253912502e60fdc8578dcc806b00b40e581d1006a0aa423e403583ba00d431f930f021e00b40e586270c8a02cc00185570cce25944d39035040609d20e8c0030ae6074213aca392bba28820e8c10f0c7e1134012889882370d0c2008ab0821f02cc982802d108a072a06ac001093a00945ef88988167035408780b3000600b434b868f002e00940e880eb25d6090408d85ef0b05074606a810f0166000c34b868f002e53fc1208a0b02370ffc1a18037091e1e546e8410f87fe11b419486a101ab02cc01686df039502ce1a08001016611b498d8419292902ce96a881707fe02841a086970d1e007c00b829305220904aa2934c807b04241874003807a17bc01681cb108a000c01681cb260a1e2a043c70d0f4900f601e80030d3a1a3c24f80d5000212749f840818e1e1e9201ec03d005a072c04095d70f15020601e80030002127400b802501ce539201ec003093e028c2268641005a072c0008697003e00949738cbb108a043c0e8846d0662121a01bc44d155d000e34e868f0e8600b40e5803d000600dc4b8800110c60e7a01bc4ad16fd000e200808119ea4a9424e92bb006e00f4001827300af10c48a84003810233d4952808700061ae400092d3093a4aec01b924d00c6) (q (ReplayFast.packedGroup 6 0xce199830e80170f949b2400780160164019803902b6203489680070ce21bcc0028425104210ac147828b02461e6c400858310d20f0c283847900a2013c01f8fe320f23e3c831803b012a4cb4131404f8de6001414780070516048c338880110421e6c434847900a210ac21283c3083a0e5c04281cf294a01cc0358077009e028c2658078807f0014215841d072e182430b85af00be020c7c28f891f523e4c01f83a707ad020e00281bb2a263f6c7f38ffd074e38da028c00520f6400429f806b294a01447d540738ffa027c80640078de60014212842b0616001c25983c3246a0a3a003c80d0616109421583c1000e1bcc039900d205a40647da84db07523bcc035808280e70c2c212842b0782001c379807300d6020c3fe80c120f5020e002842b083a0e5c21283c10106073c02f80a11855020e002842b083a0e5c21283c10c1201dc02f94a5051604741a081f1107e177c0b84077996235ec145820118560d0471a4069822607c201cc15b0016016401980770de600e4135808280a306eca89404f800a186c30886090c2e3f9c26593bc8073002c02c803300ee1bcc02786710071013e20e8059084a121c20e8059001620340288069006601dc3798609009e017c0e7803900fe02aa027c05100160164019804f0de601dc01c40ab83e220fa027c00b104221a440680050856107402c839700d21e3c002842f083a0b7c30480ab03e2013c6ea8d0304163772055c11f294a02aa028c05900a200ca07ec587015b18b477840aba5ce04ea03bc41d084a208421586ef05ea403c2e383c5031e01dc3b283030bae247203bc42b05ea171c21286ef201e0f140c780770de60014217861b0c22109430488210c2e43a42eb80ab05260c4408494a50152010499a806081570ca478140518de60142042c04303860212051d0b906e6419a04fc3a91f6901e683183732139018e0008939176d00ce01988170015017e002805f1fc63ff41ba8f8480bf4ecc1b983771f1d013e002804f1fbe3cc415d904e80670164019805100be018c7cf8005085610741ca904b20de1094243847b037632cc0508c2c80c70144002828b039e412c837847b084a1074243804300d200147f9842f0c1202a4031807f1e820b740f882b51a0a327c0fd8d5680c74244825906f08f6109420e8487000a3fcc217861b0c12431403181111e820b7429482b50a2e379a031d06f084a10ac7b8815b00720bd42e385c921ca0f147e583a92a35017e0028ff320de0144667828b00d20dc47cf841d084a121c0e7904b08f600147f983711f3e010c1b280a900be044403f8f71014604d47e581b503ea322a02fd04b08f600147f9842f083a18247a082dd03e20ad43a08c9f036a3f2a028c005052500ce00280590016017c147815b20de3c340288fcb036e00147f9841d104210ac01980770dde424426b90c50f3619c44068869072e4384874834106e62f22028c28900c500ce0028ff31e1a00cc41080510f3619c4406886921c206fc23c83732a221d4a031c08302b5017e02c800b00f2017c13580051fe641bc212882108564074042801300863e7c84881af117e4be404f8b6f0b9643949f08063246a42b204fd01d084a10ac1d083c3114612cc856408580ce02a41a2834110d2175c0d188010785017e0028ff300b241bc005841d08563f2c0428365072e424413586b9007e407402f822d117e4be49f087f721c902167e58079000a3fcc02c906f0c361094304842b010a0dcc1b890e11f3e010c848826b078240741d2809f0152048c08b811d218a3dc47a0852903ea145c6c5409f8086006c2d68172810b01e402c826b1f9641bc212842b078240741d281b5196101e60e4800b00b2021404f87910f0e43b486c90c5000a3fcc30d860900ca045c19c832d27f23d042968078813f0164005808502b63f2c0028ff320de1074212842b0072532c0e790e5078a0e547cf83a906e238f2042c085000a3fcc837841d084a10ac40681c929960e748708fcb21ca0f1429d837307523dc40fa8d7a810b00147f9906f083a109421590ad101a07241ce90e1100217747e5837321ca0f142db83a91c7101e628c82bb182d01ce03984db09aa3c02039c0851e1100e6185803880a301448628f0d09a242b2027c00500e6013c7fb4073856e0ad47a240599036002a027c2b91e55002e027815b001609f2027c07321cd002e0ad90a500160014803807321ce136426a8f2121aa01ac0e9853921fa01fc7a7804f0dde40c4140905f05de02aa027c06b0016074c03f8f4f009e440c3658005200e00fc24a8213201e14ec7eb8f7f00b201e47d78133015a21c4465943d04de40c203fc11f16f501e600594a5023e048c1378f4f20be4d748184073903a002a027c8090017420403c8f2100e601fc873800b013e001480386af0066134ca08897526b20692005c005200e01fc87386af00e6013c84080791e42440c36581cb0016430426980fd282206ac0db81bd12e63f5c7d7939f026a532472d41cb80fe001403c828e801701fc0398079000a1bbc0c7900f05260c04195832d1fae002c7bf407f839600048408005200e01e47908033104a10ac30b881122021d4c45f92f928ea40c410d835880e701cc03f90c105ea1bbc212842b201e541a03fc00100e6086c03c9081000a401c412842f10461074215807f21ce) (ReplayFast.packedGroup 6 0x28441008a5482db10141b5405394aa17b41028a808047008c202839d199e1c3c504402381c6008c0f2838707f605b402941e58046038c0f2816d0453046c508820b1485079601183fb199e1c3c15b869f0d220cc439e8435082a0d9410d8015004e0864215880b0ffe0e6c9b2816f07e61664214925b24b2120c8199225247a497435b890b0f561efc4c8887d04522d0c15881e488570cc420a821b24be10a4402936488532d0c1e98a48856f0cc420a80e30436087472782b68047005400e802308520fec667881103d110a6071816d085208341008ac48853290c1028a16884b0d2c7ae43ff8c4e144a1f9c45b08ae2a821ddc2f705e248fa1acc64910710bae1ac8b13165e0f5451442b7961a2bdc18c8b6481c7087c10c83bb082a038c1fb839713520fca071c3bb08d6038c1d68b4281c70adc07183bb08da11bc22a83ad177a2c3405481db15ee2cb41a584410d3e1a6434886a3052e241c4d882eb11c10eb6200836a85d7189c42688bc856f1004667870f1599067e43192c681c70ffc1dd846f01c610940cf95850406293a0cfc42501c60ffc1dd819f2b0a11b41018a22833f0ffc42684250c96038c31383bb08d6115400e8027085220dcae6842b2b0a067c15b820314510ade220821b06960adc92083ad23d50ade0ed821b04320bbc175922323ce241c0bd89b1143a0adc417442b884a038c21583fe8853109407183ff085210aeac28203144910a64db89a7077611ac2148adf13ca00d4ac28b3714524c141048a66885326dc0ed83bb08aa0d2c7c3958504062872212c0e307fe189c1dd846d08d611bc22a821b04322a4454d8ad315422a5c2228649109a0d2c14b8acd084a269401a882f15661c8c2148839136e3e1c80182b720b510a63a38c1e884b26cc480883920b60bbc81740e390c62b344318af710c62cb443183bb08de1ef45de80e3173d0e5614b93a681c7218c1dd846b1686076c1dd8863109611b4586834b088a11542128423052e3e1c48089b7134a0a1c1ca80e317510ffe054869f0d321a44351851b258e280a1f9c3f3199d0f6e1ed8af6877710041dd848687b71cac5c743bb87761134247869f0d321a44351836b150e21944708a090142082452443bba7de4fa4242893886e741843598a808237046c106820914d5046e540820716bd02a610c85ed02da02a408d837285ab18e416a43738bda0dcc52440a990ca005400e92c70bd202a21b9c0150bda05b4432801d0bd214c42f685df002a009c0b985d7077620741b983d7a33202c40da83c18376441a1ddc16d08020eea1dcc865258d0dce00e8027034105b61b1816d0772080431d8015004e17b42ef817325ce114c2f485d707820dcc4ef83bf16590dce31d92e708a6007434c84c5002a009c4c9802307ae28244fc80a913da03ac0a5857706e50f5e35a8ab915662afc395854487832bdc4eb83bf90c2570a1dccb651afe05b61b185ed0d321a4400a801d004e1a8c0b683b9077e0f042f485810bbe175c3e584c507b6051c1038b4907ae2d521edca7114f2052c1ebc7bd239e471c26491d287832a1c1038b64877f279c10389ca87732c5c1038a6486c717b44e28a2f06c6570c2f68a11076307f450b43a9901e202c1dd43a58d3e1a4445884530e7642aa1cfc405073b028449c439595ee368c5c743878436005400e82191ebe333a18ac7d306290dde4278bbc86e70dcc1bb91c909ae46fa1bbc4cd09a247021b9d10d22161324887436b8e1e333a1b1c86114910d661ac83d1079e28ba1acca2507a62c5a198c015004e087c10c8397072a1f240b74329802a008c07394fd01d50c561a583b080db01b403a93628617449c60d40e98032003c074430986ae0f8c1cc43018c5a23f2144c2751a4e39b40fe8d9084eb364413a8e8505120814736427584ea30f217ec65707b50ad618c93a484eb09d415a86b5031a04f42288e3d0bae177c74180fd1cf90ad673c85e91cea0ad42ef8e7c856b09d4aad8de31b4626ac4a2872b0c6217b465f863b0946175c74185450b0e38f42d0813d0c390a2617e8309187a4c1473c8301051215642f78e7485130c0461e831d1cfa4c1473c862b1b220a2415a830b25d6162c71e430b987a4c1473c8d9105120ad406c95dd1bc50c264328e84860332fc6c8830104063a12181c46d06524bb2001c46d00050c0643282fd8802123c1a08c3c85af155ca0b42b5856a30f216ac6550ac619ca15ac84b056a570c74242b59b22213474486bf040632fa001c40100050aa6010801b03d10a965b780132729042e14e80cf02165722150c65710be11bc3f942898c963a1432785d71d0509f6304873b0e7a0b5c9c1427185aa4c5a039c69307ca0d5c34a868900e5097e3f4825e84df1c64373803884db2184040426b8b0e191c2dd42638c7215e4339424983220654063422d8cba140c3b38550800300041c341e9800241d20e9c0010541073e00089d88397000446141c3800241320dec00112b506be00087c0834b0004746416b80023ae20a1c0010ed505060008768826700040b540c18002384a055c0010cf5028e0008982813f00043b7409580020a92042c0010285020e000827080f300040a0407780025672039c0010e65017e00085c480b30004343405180024782027c001268900fe00095ac807700049e8403980021a92015c0010055)))) (q (q (ReplayFast.packedGroup 6 0x17b451f44e3895a175c2558a7f0bda052451f43a5874a138c2f68a3089e3126c24c864d120513be31685a089c70e9455384ad0bae0e941588b5a89ab0b545ca42498936125c12444b98cd218eca1381dd10424de429a81b0895b0e9425684b909aa138c2ef8a7a89c72194270c63b282d13562b885df13f5134e318836a8997175c263c64d0977194456044b98bda177c51d81fb157512b62ef8b56895719341b542798c56147c13c85a089132e0c18e8a3688fb07640ed8a5686d7126c24b836a87b7165c30f43a5874a0f6c23e88610bda28dc1038c0114e911f61ed886121e50f0e24a849b08260eb63de93ae874b0e941d68ad504020dca1d6c5ed075a0f0a124c2492aa10eb61d683db8bda292c1008ace875b216c60043a58bbe17b41d283ad07870f0c50c820714ad0f0e0fe820114250eb6315849b09320eb44a083c303b6194448143c39afe2b3a1d6c63b0c56125424d85a1027a18749738453075a28640a58a9c875b126c24c81db0ca208044818a1f134a213c6d143a5874a2aea1d4d51f0b410e9610085ed14750e7e1f295a486e717b4528436b8492253c2dd43639b461cac194c9ad126a148a190c94f063722342d0431390ce435a182c7510a3d0ac632781db09361264180894f05610bae24d84990c62240c4d28da315f10b2ea9186008563126c24b817d0b7509f62d285f50b4d09c632e8aee84df0b2c0754049853a105c1ae82df09120124015426984d24abc26692c484d3136426992a08493126424d88fc843b158c7f6421b88e2560a0e9c45301b21222038c0711341046608c815a837b215c0e84015802a11f20d7c015049105b600a826e80e7005403940c5802a0312063c015018d000600a800082d700540e94143802a06f20a0c015035d04ce00a816a823700540a14117802a0502071c0150265030600a80c08157005405540a3802a028a042c0150109020e00a808280ef005403b405f802a017a02cc01500b1014600a8050809f0054027403f802a00fa01cc015007100ae00a802a812732e464e83191951014e6208beb03fa300a011c46725e9005602980150126038c2b880530046038c31d82fc81c7005402980e3022d02a63b087a48127038c0b6401580a6038c00a839f01260e9419480a904d1008e02980230236024c0718c01022d046e011805301c6046a0b6c9e7138a08044e8411b802a0dac4308405022d008e00a802300a5045e10d811680470e94071821d00462d92071c01501c60eb41d24093802a05b2029c11b00a6279c200811b00a6279c00a848f10ca280c4e881ff1395014e00a8093073e014a049c01501c6112c1d680928237005423c831b0562046a10dc21b158a045c2fb820114850076228818c802b0d8c1a2801d06c60d04425821d04e2570c00a42718d3e1a6434886a3095a238210cc31306424b4426c9156803b007410c8363099612e434f8691066e1cf410f82d506e5086625c801d099609c41b195c304322d92138c4cb04e100761b18337099612e45b284cb06c60074348869f09721cf413e821f8ace036c587401d86c60d0425c8b650972007410cc69f0d321a443518acd040a238200ec4b9003a09c442b821f0432138c22883fb07520e5a138c363066e09c413ec2b106e509c61b18317098e0cac25d421b8bee22d208bcaa50bee2d7a00ec4b90d3e1a4400e873b09960d8c10d801d06c6047408b812309721a7c34c869104fa4e0c7b3873d060a09c200ec363023a048c295801c84370774270401d86c60cdc265836309720f6c25584e1082a0d8c08b81230d32007422884e30cba029410d854f10921f9c262421b86c6028414081230436087c41e83c305d6135494644e3815221a226ac3630436087c41e80a505020a1405083c302b60bac93f84d5252112ae1b1811d022e048c34f869909c607c47b383050955138e265836309c3028402944cb86820d8a263cae314d6030c5a744bb96022b8c5a78297088a1caca0a8da289730d141b144b7888a368c3959558895b214c5b244ab8c12182c98b44a78ec2298a250c6270b150d8e504834306c50ca6228815f06524baa1b1c9e713a209a41008362821b094c086449f8f4a1c643d3449d8e1e0cb4022c291008a0a2a246c35d2bb10a960e482a489130c9c98a4485866e567a23ec1df007e10b2217c13d03cd069623881a482d70f940b54015802a02a21c7c4d5071d10ae1e88f50880f11c420343ad86860eb2154c013055107de1f281f6881f19446ed4095884202521b6c2751a4d097e42b825e857710f41b642af85760aba122c21504891036206840e834b3bb40d2416b88e205aa060c659018110a632689be847b058c11e400188a200020e9c0ab03a50b4e16990b2880f0cac7fd43f38d763de215ec40705790e06002838087630ff47d3439d868655921c3c3f90e010256217809486ef11bc42c852086630a743d6431b9396082c1588a028167114c059421d86ee2d92049c69f0d22087410c82dd012642aa114c34b1e35046e1cf811a80a7014c18d8a6a823708a408d8a2e84d32744501820513cd05be4268286804f02ec21f401590ae195c2f680151ffe09a200ac015004e08642f685df02de0e1a134c331002a009c10f82190bbe2054134438790121fec1cd42b787c21d7a158c5ed00a7014c10383b083cb1604a56405380a6) (q (ReplayFast.packedGroup 6 0x29a423583c5082e0fac4318a8886d700941e18a6d08de076c16582791506191c138836b02f2061c53483e904921f341e2841710b2448a1b5c025059609e4541864706d50f0e0128279150608140128a568597009413c86271505009613882cb004a0f0c26589e9040a274a1e1c3c305ae09e424a8499224a02ec2568b8b0976148c3958bb515e6313419e8bb9006e19345638b3f03b6061c26944bb84f20c745cd8495093624bc49989b3128a167c3db87bd0d7e2ca45dc89f70d0a212c1438b3e895b0f0c89280bb05ae125424c864713ea12ec28f89310d7e25942568666897715642f789ee878712ec13c8a0502c2057c16b864709aa27ec26e83c313c113764298aa68977057c0b08279140a27ec4f083210d7e12b2012c2cb04e2009418e93471c7e12ec16bc2790c4e0b5a25dc0bb04f2125424d849909762e2c5638af303b6193c3958903125e148a25dc0bb0936126432384f103b60814481892f05d506560c881950189009613882cb004a12ea158c27905622e6c3158b8a897712ec31085f30bf2189c98184dc897712ec13c8ac702be04f42898853109a2a9c35f8ad489772aec13c84bb158d146e2cf93ad076512ee25d84f125d62a9c54e8853064113c605d80d906c7125424c8aa715262ad442983628977125424d84970932509c8928603017603645498ab50e56148c4978935129a26b480f80350f9a3cd456a402584e20b2c01242b18c4618945c140258c9e076c13c849509361264158930325d6089c31080bb120609241b5892f134a1f340bc8187004a0bac1028af309762e2a175c49509322b9425d8b50804b009496a8b3912de2b82158c64f03b6125424d849909ba189c26a890306d611344a089a5030e13c42d082b1027a2c5458f81eb07d6575c06c884b05d513c62268b2308822cec891803710960d1c19d9069105d137613c8b9b05622ca2165c27104f2190426e8211260a4c0c35a84f1158e0b2c5cd8b2903b60ac2278c13d09e22a9c429851389362aec0568a9c89e3191c26ac1db040a135226ec2710bce274c26581db0c8e53fc4fd82b113c113565ab82b11631132e13c8a04864318b41e142cb84f2193c56342b1892a126c24c862d0f7a0b2a138c27905622914509862704f22914323849b092e126413887cd09aa407a138c279148a125c24d8271203e253c3238499099509c61388a2b04f22914323849b092e13742dd8187143109c61908a5108e609c226ec49b093213564a784cb91fa076c50c427184e2292a190c7d3145609e45228321098f28c41028a18864311341f5886314950ac6158817d14ae0c84158817d06e605f4226817f15460fac4318ace895b21345064373841a2a9a158c2b1064212b41b984970936191c2dd894f1262083424a849915762a9c4e9863f0c4e4c1480b8981156a2a4c05d84bb8e56148a256ca5706e7191c0ed862706d50c8613c8a83158e076c100864f02fa2d84502844d04f206342698b8a85af18c45c542b184f20ac456382d70b3216c413c8495092e0dcc84185f109d23bf431184950936125c0d981b9064209aa18dc31b136d11f603592fe86e7188c3268495093613c41b5894106e50e9631184950936449409e884d0b42250c33342d7856209e45638ad5041a0b5a1b9c1ad0b410b5e5678c4d154d09ee1a3933c84f311f413d837305ae0e9425684bb151a18ec90f9427017604f426a84950936126413c44bb86e60e94150846f09762024a2144bb874a11f46268a8888fb11f42eb83a504f6144a23ec27b0976193c26384cb08fa05f4528447d874a09ec25d84c70c9e132c0c38b4708d605e4256862f03b20dcc1f49123082e11f41e244cb895a18bc0ec836a898f193c256862f03b20e9423e82a0897709ec1d28ad5189a2b3a13dc3a5095a125424d827b0c9a12ec0ec862f09e2250426382490b42167c3e9813d029e1edc55186851539131e2f4815b097609ec32684ad0c5e07640fd84f11282249c0f182d7074a125424d849709ba12ac12485a100f605e40c387cd027a146c20181d489770dcc16a84bb04f619341b984ad099629d431d84c7156a0ac451b44cb89760e9425684950936132c0ed85271266251452b863b155a509a293c2d7074a125424c851f0176487c52b44cb897609ec1b982d7074a125424c84f1125e147428f87230e5602ec90f8a8914ba112c19e94f521ad12ee1b984ad0c4218ac16a958113e909ee1b984ad0bae09ec53f84cb0a4e18ac25d45278bae0e9456081db243e02ec1b982d7092a126c24c8905126a147c25dc2d5170d09ee25d81d9095a18bc24c849b120a24d41b982d7074a175c24a82d5170e147c28e8bab13fe02ec0618723068e15bc0978af1091e09ec17044bb8bae12ea1b9c86507490b5e1d2886506e6188416b4373874a21942ab8373282d131e1d284ad092a126c24b9427089a04f489185a11282253427885b903b61f4c5514373898e0dca28dc3a5095a284c515814f004a289a23ec7cd04910dce28d863b08fa12b42938ad505620dca293c3a5054231343e68acf0c9e092228dc3a50bae144e5d784e3989a2eaa263c63b08fa175c26384ad0bae125424d84990c0225142d084e30a2629fc52b85ed02fa284a289c4ad0936125424c8601128a167c3db85a1027a0e940a4814f0a2609243e985ed144e1a1451545138bae) (ReplayFast.packedGroup 6 0x367c813857307123664aee82cf1aae35f422980d9067e17460f5812b0206041c0a144338b9e080c219854c8b9f330c2e78ccd0ba6332c81383890ba2322c3258cc5059e32ccaee8079193d17464268ccd0b9f579466544e989ea1542219c2030a250e060838dac82cf11440b381ea84b7080c6cb416da81205b2024c29d0091013638480388093096c024804d086501261af825d00910b761c082dc89cf33641018db6891b139c274909e8337066c24645cd996e080c6c245cb888234822e4c68929a50b8693a82e081d303a45bd42e385c61b0c16e45c78c362ecc00345c5a64a3dea2dfc84d1d3d16e64268e4a8b67214c62445af90a6213475945ad9cce39942518e628b53196caea459d8f4a1e8c37f80768147167405145a588ba115c6c9459d83be388a2ccc35f1ec5165e1188dd08b17114c973457da45a17422bbc19d033600aa2bac7f710060e62174ce8f071e1bf494b426984d20ba20cbc5410ba1064e0cb819281bf033c06f44e580d613922b0ce97082639022adc6230c4a36ba2aac7bd1b5d15364268da08a7f15649bd45318ec623120c9c193005514be4268dca81ab177406a852d981614ae1018bd88a3f2fe41018bc681ab035428f452797a2080c60145239792080c5fd451f8bba409a289d5e51b3d14264268c6689772134674442587a21092167c64909410906429884d189505ce229899c8037006c00781728097012c1204225897625ca06fc0df0055088e1118225059d095612a876308ea1c3c42a87a910861f7c03b44f18e1e101411944ef8e1e21540eb88770ec21f7c03b879e89c71a3446944cb88a63f6225cc50909950b3e25c84ca85930b24167843282bb057406f912489bb218463a40e781ce4d5226ac70f103d09164119366804b009412244d3804a21ca006c0250019132e012892a898f00944b644bb804a25aa25cc02510f112b60128870895701c43d24279889609e224dc62d0f7a3dea24cc7c30f8e02aa15dc9a71f3a4e8c2fc82ba86630c9c198449790a63aaa24ac4671fe1124e4268ed88913155c18ec855063910d642688531d590fa623788592b810dce6038373188a081462f85ed07d10dce630834306e5102ea2f863b03ba208432b93790542334c29a84b92956187a1f4cc0717aa080462281fb17de080c2058c5e86e70fa42f6837287d30fa46228bd50402301a205d57118c10fa6ab7837287871134ab343a990b25612024c07700910dce62f8373188a0814603437386e631821d2c46b07ce1a821b9cc5f10c656145ea8203180d07463f281d086c71f7c0b5432987fa266a190c70d13410c7643b87610fbe075c03b816b0e0e1e72175c857034d0b5e236886326790ac643283ea84f30cf4124c8631e8d07b61188d88804b00941248209041607fc5538a1903da274a138c141103e1c1c2c68038849309e4012824916c207f45634249899609e41388249148909c613c802503f62b1a124d5d7176907ce22980d903e5038606880e1005507b6aeb8ace804b0094124827105620b5c18e81ed0bba271a0f6c37305d607b450f84532b1907b61b986b505d628dc31386490936126401a89a51206076c0f642eb8d6a189c4268649093612640f681db040a240c4d282eb086a114c226882f15ca1cac5a842eb909a07b43138499093619240ed88fd136e57343a3890312c6199c4d2892f040a1ad497381eb03de181c05d80d905d60ca45c18321163e124c5c843298aae00d42ac8bb315d107b635a8627109a07b40f580bb01b20ca41b141ed8d6a113422881ed153a0c8455d43738c920dcc09e83a9074a175426343a987d2076c2ee8a18874b2d5c1028aba86e704f4313864909361264982832903b6240c1f489a5091200d41b98a3b2bae2e821b9c5d5202e287a18ec2d7063a080c4e983298c4e125424c930506e60ca48924373a60a189c24a849906e60ca605d80d9156a2a4c395832900690dce9828ab5130218fc09e884d0c92125c55d83a507860fa42ac89450816056c4d584bd16223cda18ec20306e50b5e42682d7164e0c845cc8ac1040a080c5ad831d147d0b5e324884d05ae2e1c313849b09322b040ed8203120628fc4ff89a5044e00d457842d785ae28fc4ff9305041a2d6a16bd4ff164e0c842f38b98856309e41248271004a2e9413c82b10bba2912158c27909562d841d48af3158e09e424a849b0932076c3288a05260a2e2c16b872b120624bc29180bb1302449431f813d05610ea613c84ab16c222c456381db0ca2281480b80d92aae0ac613c8495093612645cd82b1075112ae13c8201158d0fa624d84990c5a547c1e1c495093613ba0f6c63f0c4e405c0f680bb06c509ee237885d04f509c6012827107860fa42718b5a87d30ddcaf28b66878709e41f483c317490fa61028ac12bca2b3a1e1d5e5176909c60128249175e09c45ca8a0d04f22ee43138495093612641e18b6b15aa076c32589050c0224d44a283e91302449431f813d0b422e8a1f4c2791772189c24a849901760364291872b15f90f0e13c8bb90bba0834528436b867e1bea165cda306323ec2138c27917720924506930516d6081456a424984f22a0c1388a6d139a295c1018249142509c613c8a83040a295a124d5d7151100960128a57004a0f0c53682cb04f22a0c323827103b60dac54684ab0492100c0bc81870f9a))) (q (ReplayFast.packedGroup 6 0xb1c19180f9058e0c7c2578203189a14b46b190230aae15640ad8d8509da36f43558341011d12be6268698863f0dcc101831f04f6370a1efc10907bd0f8642c92c687bf0cac128877285a3080c16883df17fe080c6cf807907110f7e168820307122ffc07c9017078735f46cd84ed1b310b4616384af05a20f0c29642d1895e1a6201fc325104211d44bf829d089e0b44acc8101002a00fc65081ca878711bc19d83c287030cec35042c7841a0b1a07fc0d9066e0f84118931101fe0a7c0a1808d04ae569a163c2c70702080c5ff4381858e422c163838101f20f7c1b945238fa655721efc203089a185484989a513660a1c6058bfd08d6179429183df18a117961a185e48c2b080c605833d0bca2aac29145e5889a10ac7ac8bfc8703026c163c2c707021a922e6cbe112c50e061c082c70b53080c6cf438187020b1c10185a901f209d46e182870fa610ac0bf89b90b9a21fc1c5855f1b7916a61c083a586820e921c0c2c70d310c7e104820319f50b1e07c8203033e0e046cd82c71b4216a4199831f0aae15640ad810920b90c7e312866712c626cc18f86b28b530d142d445c78eba1e922d4c2031ad616a46ab857308ce1acc6d18559134a056c4d9808f10721d1c043905d0206178c6cc84ed1afa11440a180b7022207aa2d4c57308a6036480b836b03d63664083810309da050c6be4381833e0e2218fc2d705c6080c79142d786660b5a047c107011d096e6d18d0481f3071c07c825a846f117422d8db681f31a8c00180f883a708dc149408186660202094c0a50251071e07c85c7038e0c7c64581d310a232642988c9683a70c7c81386b703a5092e2bf838083a7171c0e3831f01f2325c64c864903a6320c12595dc83a7325c3248c8b0c4a092c1c481d30e4655847ce431f838e171c5e181c70b8e1b4c64b424b8ab21a0464641c7838e08142e38ccb01f2071c2e380030495071e07c81c7204e0c7c04d41c7840a171c07c85e5109616a44258615038e21346664615909a18522f2c0f90a621792047c08f0259179636f82050c96171c07c86d3199a327c01a89a5136657343a395dd0ab2179428546df81f20b3c1c4889f07551b6e4298ccc8da703e443182cf0d811b3e4268c0c8d73214c35c46cd909a214c6f846cb8e56358a35bd5e301f1171e2e3852d0b8e03e435b831f204d1ade04d85c781f21adc42585850b8d02063b280808b8f1adc2e386c984061532360c3330cb21d942b985890f4a1e8c28187070e851ade10686b681670a7405946b78406171c6cf86b70b8e080c31280f90a623ad436086668d6f171c10186b701f2367c1998965134e18946d18d5708a6036498a8723105e110403c8d7c8d8303e42ac86811b290b8e199847103ba114c14e80d9262a0b8c122807700be270235ec101020a00aa35dc3ef065609440528f3880930014024454d90a6153235cc84d1a691ade2e383888d6757746ab46b182123ca22e3c0f90006171a2f2c1090bc91aae2268fe927d60312340c1090eca1792300c84d0d49171e34c886301f24e24197846d02121d942b98ebd097b04ac096804101dd0b3e236829d2bcd03e6167837701f109261248c8f03fe31da124c209040633da07cc24901f2139a124c0f90a4e092407c868119ad092642680f9040636d4167834701f208241018cf7089a174c6d78aab049236042128d8a81f303e425e8caf040635da07cc4bd0c0233a442684bd0a5a119c32486010d46077425e82cf192e03e42ab855902b61aac31189a525e226cc41c88370e8e1f340cbc5c7032d1aae19d80d90703029409740f9897a180432480f92bba329207cc4bd0c02192416786a3202e337407c84a1196d03e606c91250756181c19d8c0f07ee1b840ac86a101f21084ad483810055180625e86010d491aa63128949121255ea352c2031b95180642684bd0a5a192410184bd0d4a19ac4d789490ba636f429f86008d4b12f410182cf0d46113419d80d9202e3d646de8275084a36141fb95750d411a8e25e869c8d3f03cc207469d8d3231fc0ff8c968d33080c34bc20919fd1a4e63781ff190d12f679982ce832f196425e8bb313e64fc40cb4615990207fc64c41978c2a03cc7e481968d231564333468f909a38ca346c84b258d1a1e225833b1eb10e0e38f83828d03067c167467fa7fe07aa33dc6491b9519ae6d18d628c8b04fc3d045cb86823d622d2c34124a50eee22385ca85df16941dd918705de4612317c08d0259188e6d18ca48c370d04976461797ea030c60e461188ce32122d2d271249e0bb48c942cf859e096e12d820d040a323a167c507059d05b6a27816c89e3113c8bc417387f205ca277c33909e1124619c84ee862b118c18a442d8b5e12421f4c45b0b490c8e22483e8856f11c415b407388e201ca16ec86f053a11b4191842d08960b7218ac17f0629182e368874c8c0317640ad45f988b2116c6bb45f788b21174714425b859e096c66142cf859e17642ac815a8afb19642be45f5909a3a522f9c84d1d4d17aead481428bcb15b44f945cf86323292219c1491c850b3e219820d040a409c1c48c8f10a6173c64c8649192e0b3caee8c82859f15cc22980d9202e0cfc0f5812f192204ac03282cf0206050c64345cfabca325a289c3cf06963ef215ac43905690b2e21d82ca8867173c1018d970866144c75a8da10ba6) (q (ReplayFast.packedGroup 6 0x744083812682b301f401981591afe0c1a10dc5d706e50626588850d2b15059e134815a82b301f40198159191e07f41df8c7682b300cc03e81672ab6056442782d103110566aad85df05d617a40ad84a30bae086c2c0833f10c21b94935847b250a0b4440a8809103a062495b87a50fa602ac375835f02b10bae64881fd18f1059e019816700f907c639581f11b45092e1a2824a8437324c0fe8c7a82cf160432a88610bd2177ca0c95c30bae181c310858902ce049c083821b02b207440c4884f02b60bac6418c93061b2f8c6d141d183a21d8426293f08437056c12f8189109e0bac641821b18d10bae42781db03fa19446358c7b18f21cac6d18587094626944d692ab1206236c28687ba84a712dc1b880ac824f3d9c9b192ff213601ac09341898312326210dc72b1b46030c0f8c78d135903feae589a480fb00cc07f8bd92ab601f464b418983fa32020b3cc8503fa31b20accc8903fa31c207fcbd919ae00cc07f8ccb194a325c03e8caf0c763b0c64b872b087618c46d189a503b619542b882eb0212177c2eb8ce919ba338c328853d0b0e1d1c274890281ff03fc0ac84670dbe332c6528c9700fa188c21d872b052e12dc16581db134a26b4480836711b632dc6fa87ba82b3325c674918300f904c625191ec81ff173c665407d999607f463f403397ae00cc0cf8ce480672f5c672803319aa18c4664883f08a6036480b81eb19b604f40ac848108f6059c0988ce71992056423d8481006620fc06c845303d604f480b8cdb192a339419f843b19aa18c452082e3195a092c07f837d196a128c3de84132a7626944d5870f07de0d3c4d988ed24fa57341bf874b0e921abc112807c82cf32f403c8653196905660988ce71992213c019883f202e336c06c8c9519ca0cfc66a824b02b21c4c1be415999aa00cc41f8c95202e336c06c8ce5067e01e41258cb506fa1ef4251880d24d104c601982d119c9021e42a8df8806733246728033109e339c3f78cad19aa33946518c951992116c019884b0902213c6738b7908fe20fc395843b068a04c465a838b07f6336c92c83f30e861d5492a80870a4904c614b8b79197a076c395834b12020f744d280bb07661ef466d863f1e9207c2019ccc9192a3354651872b087618c4672882f134a4bc44d988f30436056418b847b063232b40b38cbd0066339c14386c119c100ce65e8c950ec63f340c48ce111d21f343e2813101e6090c01941678c6220bc4d289b325e211c412883df19ce14f417287470f9a39cc18680f3084e0f2c207415984363354651872b0c62332421d882f1362243c64a845b03b620fc672848304a6339c29e874702b232b41998167197a0f3c0438cb506fa0e2c377926a82cf059c664425399aa328c3958631199210ec41789b1121e325422d8483079a086c6728b79068a1c3c93b84eb04a614c447481a323d5094e6568dd1052e088425b421b99aa328c3958631199210ec41789a51366325422d81db107e339437b8ce702ce32f41438ce1043611ec18c8cad04a61bd44d588ed134a0d2c48082ad0f7a174c66d421b8e5618c4664843b105e32f429e87471362243c22d81db090605641e78cad196a094c3784167992a1cac318843b105e26944d982e50f9a14f43a38167062e0c6465683ef0435059e64a872b0c6210ec41789a513660b943e6853d0e8e26c4487845b03b6120c1e68159195a0ccc10d41598e5618c421d882f1362243c24189ad11b6269414b87bb096e240405d83670ae632d4228816703d607c40ac8f67020e14d237bc85519c91bd665a86f1913e1b8a292c4a306f9094e19981050a4a094c3c2830e8c5f041c31746ef8946336a376c17701091baeac0900901551b9638387370f4d01363aa804d0f4d1676055859c8dc7114430e8159018a07c20e8c85b0eb607420f0c32b03c11b866398cc5029e32ca32bd25524ae145c8b645c1a50a45dc28b928e8a6b040c015440b9782030c5e242a18542195c9bc882103ba18ec2058cd30a6a170236fc84f19951a664298e9c84930924813452784920b1c293424989ce0b1c124820d0406365c13d8db48d0305fc0be8d8a8c03189c7ce4149829234740a58d3c8293051c0a48e548b53215434044e789ce0b1c1018db48a470a1c0bf852289cf139c426820d0b52139e16384e68b53092416385a90406365c37485268b5303e416382031b62365c6c08527089a0d1c2158f591b15092612482c7858e214c18fc31f0c021a642d4846f058e212c369c44d1eed1ade22695168d330c7c34c4601863e180416346ab88920faa352c84d1a9d0c7e3529027189a0c7a352c0f9058e0c7c35286ab1096197c359c619071617c230cc70d068a1862355c31f0d4a09ec16380f90d561fc40d186a3040635f46c383d10cca212c2b98877101247c2034c7d9082a21dc2b987610cba153c97193f1010a1c1c03487a48d57080c6cd46a5863e31341c446a382fe05f46c346818fd2263c4ab83e50eaa1d6c13885f08c2b05fc3e9930a8bcb4ccc98544bd934a56844d541a58eca0692258c4b126c512be15184bc87871c8c7bd431f858e213436482c710964b1c84542c7841a0b1a168c57306390b1e07c820305a20c7c6cd86471aae0e2416386b31b4615644d2815b1b3e25341e1838b10aa2c2c6cc887708e6161c3e6889b1b0d0f0e2f183c2863f) (ReplayFast.packedGroup 6 0x107c1d88d110bba344c0b787d3030e1372298c14d0a3e575c17581ff1a2e147c0a683232bae1a3c175864b29fe17bc0ad8dd320a2389a28fc14d27e630a2175c14d17f2575c6bb414d87fa0534175820503fe387c6878c21044e53fc2ee81951b9e385c70c84bf1c190bae0a683fd1ad635e41058bf919da089ca7f85dd032a35446b78d73097e35a20a6c2eb040a07fc6878c21029a3874288c8550a2201a2175cd6b0416214c5fc8ced25d6089ca7f93030bba35446b78d730c8e57742ab85591aee35b43b082eb11290e76224839d076105d60af8174832b057c97581950db114460c7816285930fd4298851084df4c0c304815f03ba0fd4224846b06ae00dc16494da816b05e436c4047808e02d413742098412359c1018ca6873b107c1ce42098b520824374851e841332bc293851f003a08222d4c5c71956081464243bd90aa0ef42d445c78a4e197c2c690268413080c1048cec8b1b007441f456d9c0e4fcc705455f851601147ee455d850e32e22a9c20917b114d62ee80f88a63028405b452588720c646d245138e460a1c98f86008a1b15ec83844fb87f60d1411c8dd089d31f4c14384dda562157a25fc035263e05ba0bac7b702e912b63f1858c87b319440c387d311e90de631a843d01860a246d189a5135e240444095bc857f15ec06d812a810315cc040414190aa1fa44c7881f0eaa1d6c0a042898e56030c7728da281ff0d041a280ff1d5d06660c88f4c81ff03fc1a28e5e81ff0a241a280ff062e0cdc195837907aa0f3c134818d082a105c32080db03c6247c21b8e031b8e38bc15f836d19ca0a5c0ed84130c5a06644d289af1daa2404327858706ce23fc0ac84f507b10de648f86a7057d0dc612195aa857f371c76784e903fa33941088d4a85130d1472f8345085a212c5bc8337068a380c1958e2f052e371c0ed85f9086e03fc14484dd08fe07f41a58ce51a96240410886b511d63b3c09e87bd1f4908b6320837082b3571c1b4882b057d03fe1a083451cbe0cac1168345085a21a40ac8317066e12b477c90f506f20f546f68e9b1c363ac425f843d1b460a5c23380fe86f33be421684fb1bf63a6c21d8e250bee0de414b82bb8576243227dcef9085a1104318882f1362243c1bc8eae897f37b425f8e9a80df01bc2a7400f8026003c0d444d3a26606e48dd422d89a6216426983471fe9021642a822d010a21da269c4d302b213a675784dd8402371a269c4d30f2e12b438386ed10ed134e2b984ad0ec221543ce44bf9c360a5c25b44ad866e0d1434544ab881a4ac476e411b8212046c18740638072018c48b4483814204ba23ec33b155d109e27d84d2881b193430a440b8ae641c201ec3330eca00f21efc34518e9055e1ae81572b290c5632683150fa605fc2f243cb8ae6171a18dc109014a0c6a1e1c495136d0dfe23481870fa64fb476e437d8ace04bc31780c686f3120c9d2845d1c6103b63288ed6806300c4076437181b6379210bc2211b11058e1a280a11edd05667648eaf1b8e058c4198869085a00340ac8371024e085a1b8c68b1df20cac20281d0824f114c26580d903d6049c0a986bc82b3058c419842d001a38bc0ac8279042d056677c81591c050d7e19b812500660cf6083802a863715b4096431388ba3eda0b1c1631d5d08d6385823505250bae08981211ecd05de206890082c700340b181771db50a7e1e7837884f3114c05084cb01b207ac01981530056041c19b812484d3352c0fe8dc682ef371c0bb8217080a0cdc80b8ecf097e17bc2518ebe82ef371c31881771d0a085c80b8453044e036476785131cbd05de23987e902ee085a0fbc4731ed505de1d580d90c06404c42441639db600343458ef902ee0cac202816303cb12040f24163801a1a2c77c8177080a0cac0b181d183a249da0b1c16302ef371c717800d1df2380c0ac884b16f20a2477c8e0302b2212c0ed82970632116431884390d1605dc0eb81f7042f07f46a541f783ee397c98192eb02be181405d8aed0e2a021401c87b711c507de1a5890107ba269405d88311c7e1ef4767415983b60a5c18c84590c6210e41658f9d096e07f44d289ad1a96240446d83670f76056472f41e588fe49620e8c47b2529060e045802a82c720042a9415981764baa0a6d2eb032a07da047c56d011d049e050832b024903b6256855c80b305540b1802a80670a7cad4400d8066003402c85d717b2219cad98bd117b255c45e98867178217a40ad84a301da112c19e831304f24884ab6842117960f34aaa8bc881db2f04076840b178a22cc5e4844907d6068c9c7916480fb11a43084059801a0ee4019400d82b22f3401985d702b200cc03e8cc3077e31cc3198581191621842f485df1982331425181d1199a003419f86e5198e177c66285870bd221842c094190c0a049c9b193f101e61d1c3ab80ab25de32e402c835f0f6a1edc40884990b3e1e9c6598937135e0f0a093c1270a8e12aa093cf6708fa04b2006ccc70bbe33141df8c731986327c4598cb308d2161c2f48cc10946218432786330b0228b4a0c812701e604246558297001a0c5c387826d09ba0fec24f87470932207c3a187cd15da20ec09e831a801b22cc39580c30b0e193c223863303b21c5416183dd0f72235446c92f1120625143e281f909f216840c18185029a085c00641d185a20efc0f285e90b02))))) (q (q (q (ReplayFast.packedGroup 6 0x76c6f88c4b1d3e3a9c14685dd1b4639bc75689a5135e11840c3858725e225344a4852f0a5607e413585bd0a7e0a6436b93b680bf06a410281ff0cbe20fc7488d350bce34b402f8d3304b602e40aa80f1018e041c28640f18cbe20fcaf08e908173197c41f820503fe3a442f38d2d06ca00040808d230af60ff436c81af2bbd017e10281ff03523a4432f883f0bce34b41fe8d3503c20ccc12d857b017205542c98d2f0202348c238819900be0644041839b03aa09fc07840b9817204ac08280c72b2600aa12dc65f107e08140ff864b113a096c1c6c9af12920c2e29f8fc083c308140ff8d3303530d9422483f7035201841c695c50a5906a60f083f7071611240ed836502be4fcca7f9125017606a46d3828d029a0004232830b04ea04046ff852f1d890c2e05d8e05052e14ac76541a983c253fc9f9868b02be44941b2865f0616431c783839d0002257c2d885ef208a160c96b9191101a07d434281a924190e7600181e188920d941fb81e100c2571404d41e1889207fc1b281e1071a0e74aeb886300022fb45fa912302022f920f0c1ff0bce35141b283831b4e000422485cb03fe077e1b681ff0202353a0e3c1df0b1e071a080c18709d1027619583f906ae09441f68c25013a00ac08082a303c113fe4b189651366269c6d18d8b1b620a1c6db44f78cd636d2253cadb00550b0e42a95d4856f057c22881dd06ae11c41618308851b0f8c0ca401f86ae0adc00f828c89271f5445e8cea88874baca7f90c71e0e06a2210c853198d0e164298c8a819b033464c8be3191104ce42985f2803f05e400f40cd991e368c64140b98546040428080cd0171028e32c84fd0145025642985f480e7213436d405f80e61f1c3e18133012a014402f84fe85871dc4099420990220e6a0e9c09903a5024e2ae8ccc80c300041048093070a1ba404982c303fe018463f809300c20e1419184bb07160b0c23281db07ee110c2498cdd0c8e189c33384490b0e14fc0ad84a706760e0406c808f084217ac0f544a78c4632944d289ab052e11143958903128a06242d5813d0b9d124e19184bb12c625944d989a709260a1c3118687197d124e1918ce888874c1466b43858646112403085b10136422c1c58bd3109a14b443183eb271e13a45e542c380c214d464b409380c216c432f902707120e1410284430126212c42686b31999024e3238061204e0e2432f858d0c4e0e141028cc3071633142c3844303b611442498ccd00f2327c14b84451b46577439589a5135626b40c489b31206251446d82c3058a0a1c2d58093044204f41f294da89270e242d8865f204e21543594443840a332a1c2c65f204e1634030862707120e2c22886471916323c64888530b0e325c1c2833f190607c46d195dd0176145c4d581eb128a2ab21c2c65f204e16343138c8b191e325c1c4838500f2320a1c2c43b10a60c640f895dd0a2e40e40c440618cbe080c2e3838500c21ba425343858b8e0c8c27384490406191c1c59305181a302c60286cf10c6161c1f5852317f90b8631e84fd020e031c29441c790421974a5c4193903e1c342f840d190a6332a000c35501a20004374837281a300041aa82091b86080c0ff837301a2064c1138d4883270cec2248c7b260a03640f5838507ee08fc11882e081a3370c0ff820308ca076c2248ce307ea03447008d4929fe057c9758ec7017614ba068c84b2b9e11bc249400186aa082400084f70a0e071c1fa85a901a2141c0e383f50b52064c22181ff06ee1a943258d0b1b4626bc4a485d51a8a14fc2ed815a8b53110c0ff846503b6141c0e383f5089203541bb8bf302be4bac28480bb183614be14b852a8887141c0e383f51816110c068c33b01a2028440b86128887141c0e383f51816064c224837719fe358c21784550c3510be0ec852f0c4a0a5c06184430cd626bc440842f0a57368c222872b0b9d13de28393f3038d034606880d480030d5427b800127e607fc2958d4107ea064c62b452b8b5253fc1c1c1ff17e50a0e42592d4825704b4095808b018d064e2c9815f25d6032406980c50326022c0ea400189ee0d5400086e901f24c1412740d18676123a000c0f90c960d5422482090cbe0354295820300c24cc41418bc50c82034414b92e700020e0c5ed884d0cb2159427e84c303161d143a380f300ca008c05b83172ad513de2ee84f68b53164c0c1c3410b51025e04b818289ef0d5479984f68a6b0d0c55544f781f2302c98284a687071124410846f10ba196c42383830915129e34b8c9686ab0824253853506e60d5427b82050bca082c67d822725d6357c05d885303e117961638c9289ef0824253853506aa08146d8435586e6366c74c831f03b611941fe81ff1a5e11440af822725d637ac05d8297088a1cac2e783b30f6e13dc1aa8221069253722e7c9a5135a240446d834912d20b1218fc31f198d14d625385348513111c14b82170511129e2e785e5040a1842190c8550af613f425387610cba21dc0eb81070a961f7c19086008c2307fc28f8d2e8c0301443ce45f98c82036c9c145cf8bca173c6cd45f7841633ea2f2c65f09ba17742c645cf8416147c67d45a981420df22b6c8531b3d14c60ff8d328a3f007426ed0a7204d0bae2938cc6841308240a68d67040a15b20a6c209029a112419182eb03fe147c29882270d0e0cec68c8d0d2632) (q (ReplayFast.packedGroup 6 0x300c8498417082a02ec4d281f113662fe40b7867517fa1f341f8875882af035c0518dc5003e08145fd8c05094204160828fc081af179c06b82050146008c00f8157022e26944d98e8b0176034c06481671b5e36fc6dc81f10cea05bc6b887cd04b636320b3c0d70ae608146e280a3003e3f0429f82a3046e36dc3a3835882af25944d381179b460ffc2aa8d8081af081401180a301ae058446380d3019213dc4d289b3017608146da8dcb1b8607c433a816f1aee1f3412d8d9081af08146e280a31b7a035c1858db481af156c21c8965134e035a051c11701460386609820517ed028e0118117003e028c07081570bce310a0abcc2d0c8210142f7815b011e192c2508413135625144d2894d0f7a189c2c380fd0b3e04f426492e704d6407c20b841502f2061c3e683c518690386051811717fd028e0ab8023022e190400f820517f6159431380a3207e2fe407080bb02ce179c6024167852e1ef438a87231ab103862b286412705028e2b282051f4219043b2832d021a059c070815307da4b9c3f78bfd082a106420e8c0d0622028c38783730a2653320b3cfa1283e16540a9802a82af045c624811702ab08146054117845a008a075c7bd08264eb42d340d7803e20b46de87bd1b09008e7488303022e042407581670046197c06b81ff113a0a246b540eb9d22045c084816703b2008c00f865f01ae094c0ff8d6b03c218f42ea82e101d6055c0e3821902aa0f0c0d441e18046059c0ff801f04a60c0c2b281e1082626bc44082c30176577a170c56705c10bfe23484651c3d059e74882ff02ce0c8217fc0231a6a008c68281170212343c14b83210ae633cc00f80f308ca058c15182430e8e0bfc97995cc8643008c699431f803e377a0abc19102ad008e1058e91040a33fc01181678ec20c82011ccff19d6045c079816702aa0c7c6768319052e008c3a383218ae6007c151431f8212045a189d5e506410a8e1a283132bbd045e74882a3081614c408b42a388160a8a189cd890e1e1912181c2c903fe045a164c2a31a650b0e679843f03c10a8e102811684a7094c6be81ff1a3503ae07581ff040a34ba12dc3f11fde11c40cc802a84a708141058cee829f185c62c4119852e07641bc40ad827a02b2078c253059502de2c380b6818f0c641e78312816f053c056408f8bba0dca02fc34b0729007e313803500be409c02f8035003e197c05b852701f2031c6418c93191e20fc323836500c20cccaee85570ab2056c0848765011e03367b386e2818f017c05b8527003e325a05bc05f006a197c2c6405f819a017c981828d0c0602dc063801f00be4baca7f85ef02b6358c6da80bb0ab2368c39586a9135d02de07880b700be4bac05d93030c0e180c066828d29fe00d400f83650bde17740ad8dc509fe199c2ac8d971b6e362c6d882870b1226dc0a688d7042e1492078c0cd00be0a34a7f838b003e35946aa8d5d1ab619242f785dd02b6357c2e6853e816f033402f828d29fe007c2f785dd02b637140788d6280bf007c01a80cd0232045c05083650002191c05b805e823304643f78035003e045a10ccd87041633c20aac1551b41078667c820b1b31046600f8035019a17742f780eb013a059c0d489bd1292199c08c8117021214320d4cf23041643e20b3c6491d6a05561058d00822f33fc1058d9e81df003c84d934f01dd03ae2fb8d9a819b00d400f83650456033498192eb29fe181c60181550082000432380eb12ca199c2ab8a5b181503ae4d39092808353fc9758f07218e4c0c301815f08a20ff423a82b7186e010407582a315da222408b8ebb100221220aac01f006a0334a7f8c0306ca059c000814d181a192497580bb02be0e2c22883fd02aa0c24a6d85ef0f6e08840ad81050cce259446b888d1f1635742928d9882ab16c4606864902a9059e06682b7003e303432494ff0bba05562f7815b020a199c27f8bf6820b156460140cd806a3a4205cc527019900d61b280350606018201ac01f06ca00d46d380010b62191c05c94ff051a0b2419185ef1ac6056c078c4ff2846199a05cc0350892172c01a95d706460d946d38001029a0fd4224801f0c3602841a0841f08aa358c67f8dcb1b2210bc1438db5136e269c24987b7073205541be40358a6a302c00fc3650406081400f80350172018423a8b0b199502e601a82050c9602e428f838b01e237a474b8da30bde26bc0ad89490d2103c605c93030c0600d428f801f040a192c0788105051a17740638eab1d3a161c3258da32bba269413a855725e225343e2818701e612c42dd41058a3e31041c68da281e302e49818603006a007c1028c13051a37bc063c855058602840b1870f0bde063c0b340b9806a007c32580b910aa017e32f80d71d22028438785ef02b6017c2bd8218817308140ff80351a65017e44e81192bb900d6191801f840a080c1b281a900be147c1c5803500c2330c6668cc501f2406c18f89a50202253465c83e5003d00d602f838b0352147c10280b9006a0a342ee80c71bd23a5c73384bf1d41031e02f81a9017200d42ee828d08d24bac05d93030c0e180c1fe815f0a3e114410281db06ca031c0788105020239942978589029904161b2858906a903c675581011cd9031e6f081011bd500d61c5851f040a192c6218c4118260e3401a40b9a5d602ec1fe815f0716147c22882050c96) (ReplayFast.packedGroup 6 0x1f41028cc30352197c41f809301e20ccc3b1803f193e071c08b850a807f02dc01f80b9196503c605b807d040a06a402e865f107e024c0ed8061195632cc23280b9193e10f414b901b134a24041a58b331971024e03e805d016e081466580f1016e017403e8205198633340d4865f107e059c64f901b038e269428589b30d76024a0b3c0b7035201f402e82e3202e32e40808cc481e302dc02e807d040a333432f883f016e01740308cb3195601f42348cc30c4a06a4516864b03b6110405c8c9f20360a5c39589a5135a14f497889b31202236c3a5874905ca0d3c1a680f103f206142da95dd1206062427c8223058903c614b80f501ee0bc411184b6817302dc06c8453202e07ac662813d01f901f605b805d192e0d1403e80b700ba067c64b407d816e017403e865f107e02e464b80b701f2042401e87650ae6153c0b382f4817302dc02e8c8f01f2324c6458c91190a07b42c380b919060a5c18c80f08173036422980ad815a07aa03ec07d016e017464b407d80fa02e416b80b700ba03e46498c8f08da0b3c64181c702b615fc08484af2bcd02e603e80b701f2017432f80b90ec620fc6478c93202e320c0e3815b022f15fc44a40b980fa02dc07c805d0cbe20fc6478c93202e320c05c81c70d76056a03ec07d189a057405b805d01f2405c6458c8f1906324c64281f1038e02ec125815a80fb045c10b80b700ba03e403e844d19263d6405c407d842e02dc02e81ed18d2323c6418c85193201f408c4117842e02dc02e82190cc2323c64185e3022d086610b80b700ba07b42b98c8b191e320c6428c9900fa0c6414b81f1059612dc82182ae842f405c0cf815c83db0184643415d871202de01180150676085c2f7815d03fe008c00a833b0752575c33d8023002a0cecaeb85e703da56140ae80230896100c243841f0c521774406866712ca086409e83991b8636f405b8d848433269c4568447112e079c39180bb2a05083e74e85591d2500560ae81ff041e367c011865f02ba078c00a420f841605720f6cdb50ab236aa0efc02103d90576011815d067e23bc0ef41ed87f2016427841df82ba008c32f80158ae600cc19f80a103da058c2778405046a18bc24290710546005401585e70a9202ac97e85430c861f8c3d78360838b1b1423d81c482bb008c107833b089605740ef85ef1a75077e011820f0896100cae2833b19fe0ea43258145090e107c0ef80a10432350469085590942179c6a241df80020ec40ef8d4482bb028406c81eb02ba096e0928153046f00cc19e42198ace121210bc0dd0ace120a107c2c90046132c06c845303d6054c050835f00450786083805881d718b407541c78c8e41420d4c0f905d501a642a8068833318b432941838146318a0abc43702ad05be12f83bc82cf0cac18d416188b60bfa0a6c44d2b890516225847c81db192c07640b3864a02ca030c36500c100061b2800081af0d940a640cb8356139a05ac507058d00ce065803280bb06ac29340238bce008c9f9805d1bfe035c02e8c1b00ba02d40a2831f0046192c9828dfd082626bc4a4853f0bde37da0a2c05d016a07fc68540b581ae358c02ec0b5004601749f98c5c816b17bc01193f30bba008c05a86bf1b8a01741b9801f02b630cc07e9051027a52ec62b40b5816a035e9f98022816b0174051c3831815009e44080272bbd01762ee80232bae008c05186bf01ae192c05a80a300ba189401181611b4657744d289b3028a3b34769816f074a09d20a2cda3134a076c21e81450b0e3b647168469052e24041a583a51d05035e05a80a300ba008c35f81e30c4a11e40d58dc502c2368c4d28dcb1b862b2c6de8d771366161c1078467106e0d6406b88bb0f9e1f443a484a5098d02d605180230d7e007c6c280a3004602d472c4161889a100cae240b5803e39747308101074a38f2051c01f00ba028c05a81ff1a8a07fc32581db0c4a57740a285871a9105166d189a5297a035a05accff116636f2051c0a31b09017601195d70046017498280b51d8e008c9828ec500461afc01183a500464c1413a81011d9502d6011805d260a36d202ec0232bae008c02e80b5028a1c840ff8d450806192c20989a5136611ac6a08d4f08d220dc3e681518332060a0a2c0230e4207fc1b68d4f1a8a04046a440b580ba007c051c1ff1a41017600f8d8519fe370c05b8dbc804717bc02e80231aae192c0518de7003e37540ad85590942179c6f4405d8bba017401185ef016a045e828815a816b191c3258d9a80bb008c0518c410bba008c05186271b2e192c00f8e411d32017473285e707e23a5c2b080fd0f7a161c4d289ab094204f44a689450b3e17bc0ad84c9016a09aa02ec0230146007c6cb85e71d32061c720834b08c2189c21e864b03b62d3474b856101fa161c4d289af02a2051447f92f1129a24040fc826b05320a6c02e84268047081401185ef0146356c312801f1aa6056c2ac85e71aba1ef420984a1094626ac2fd952281af0eb46d140238bba179c10280a3004636c4204801f0146008c2ad8117135a24d48368db11b72035c2fe851d09463f0206bc01f0146008c08b89af129236c41858db88047008c06b8647081257720abc4571e49035e0518439003e36046018daf022e1ef44d588ed1b6a215410b829f16f2362a011c0d706e6055c01181610146081460681ef118e))) (q (ReplayFast.packedGroup 6 0x258c4d9801f012601ca00fc001016e007a068c001016e008c06a8373006a3172042c001016e02145f340cb8316167c2b5806c810b000401188b1268e02dc06a8373002a312c6218c4117fe076c0808c35010a15642f78c3e8187104c3de84bc810b000405b802301aa0dcc9a38c430b0e22c462084530c8e189c01a8667185a258c4b2815f25d6240c4d3830901761edc2ff850f105101ce000828704e9012622981dd02161d94193829d08e20914039825d009201dc16f40618e2e089200fcc67002b00040428015003e09540428001002a2154030801f01732c2c20f80b8807721543f4803a817321dc1fe81d70fbe08fc0b54085802a0214000865f017202dc2c6803e817302140aa8c48802b000405c80b7002a030c102820d190d030e00080b9016e00540428d7d040632ca05cc015010a30b41028bfa806b191c00084a0802b00d404280010cbe20fc00a813a806b030c000803f031a105405c820d040a02dc065803510aa148464940cb817208141068001018602dc64b40c3810a00040619027268e008a061c0850002030c05c808500020dcc32380cb204e08140118c0509121282065c1550173000405c80c9845a00fa05cc085000202e4061c0d50046409a05cc3730c8e0214000902700464d1c62184a10aae0c746244085866a021204dc275012709bc619408590b2021200bc001002d021623786d30002008c963809a802f4c1401f4001800202e40424001800202e40494001800202e4061801704aa01844258e9102be0ca443b81d706c5030e00b80b90002212c1158e91204e030c975804126063c1c4af876103ae43a45ef403b88e6263c33e88cd0eaa1c3c460803a818702e400084dc802f02e400b800110a630b205ccf3f01720c8c79f8017000230ca05ac74729a9005e05a80170173000428440b59e7e005c049c001048101f6196870f13b5005e03e8017010b00042d9407d88de005c000884b0cbe060cae8852c802f31340008017204d01ce1939322802f0004425870f0bba0dcc33187610fb221dc0eb84910bde3a4442984150fbe03840ad81ef1886161c00b80851881005e2b2860080031a3403980011096197c2168017092e148420a856d031a07fc03e40738002005c24b85dd0125000600080730bba005c21a80019096069caf28000812b063441f40018002005c2108853016a02e2000c095002e0004af288531c890256429809481730c4c74c40958626579400b884b16f239a4168834b0bce366c70c8e991d4237ac0ed8465052e1cac2208901134a126a00bc68d002d017620b860c802f005c02e807d03fe15b203ec8531a650136028804c802f1a3400b404d809a1e8a034c6e100be10ca00bc01700ba1ae40ff854c80bf051c0a58d2c802f005c02e8388802f0c4c2f382d110a6017400b85ef00ba01a40ff8d2d0b0e2274313884b02b6128c03e8253114219743b085730fb221dc02f83fd0a96107c20a854f0a0a1fec0f0839880d30b44034813d0bce0174429862719e6365c6cc8d570186111c2c381e7115e17bc4a290971b2901a602e8069109601741fe85e70bde214c313864719e6365c6cc8d571b2a076406185870e561564a3b84f50cba1d842b988770a9612cc36c4069812a179c034409590a635f2034c85319e6365c6cc88b31aad017602e8069012a4c1406882030ad9025602e8069012a032c25d409580d20174049884b08de0d0499e40938d3202d4068405d80d2212c02e92d50b5d017611686bf00d2017404992eb07160a34113815f0bde035c1fe88530d161a644258ea51bde083c749872b09464a9408a8121023e075c8c7926703aa0bb477a92488127179c2f7885300d23924749809304f237ba049c6991d4a161c3128085894601f2036c4a302b501a6034806d010a4c14039c6c900e5021603680690196067c039406d90a608b42f795d700d216fc02e80950ab20214975930307160a3411380c901a604cc2a684770d9a128c2b98609109a1cac73792a5030e0b348fb806d038502162f3808501420cfc8154085abae01a42df80950266128c2c385b90c4e1b3403ec7bd0a3501a618988531096186403e827b0492330c02e8cab070a16c44258cc10ab222843b0857300d2075c0d18cb905ea13140c38107241e460417b91e280fb0174450851080bf212c0eb88770cca15cc2d8815b09660f242628107010a1c1c02f911b241613648fb405f83ea061c2d6918c80bb212c0d3884b0d6e02042d74035806a0c4c01f4035806a13b401f8203041a017c98286b5031a106402e8d9880bf00d410180b70cbe1db441f842b068e3c9c60a4035807e02dc02f807d260a189c0498693006a037416e409380c207b40ff8c6e80fb00fc05b865f0b1a321c1028cb280bf067c01f815d031a106435a813d016e03f402f805d80ba0d1406d857b057e0194097405f99220814662405d81b656a4027403f807e0f8401f80b701f2017402f819f19c5017e01f80f1000602e405b805d00c232dc05c80b700ba335c07880b900ba02dc0498ce900fa076c02e80b708d2110408b8167197e329402f862282cf326c1868ca8822f0e9401f409381e202e401f807d00ba02dc343901701b2449409e809301fa337a049c05d012503c605c807d016e093a05cc19f007d024e65f810119b900fe03e80b700ba081466580b700ba) (q (ReplayFast.packedGroup 6 0xcec2258405090e11bc07695d7014e082c0c2833b091e212c17289b910fe061c98595d70bce008a105c7d30309081626580a101b2114c12d81ea840710ecad141ff81e2213c07240ff8fbe1f0c26a40b7906a1b4405b87d70d0619e44c2860a816f1b444ca893b130e25e433b860a815f361405b8d2103f602ba000c00101fd0036000800c83df000480241ed80023be20f0c0011929075e0008ca283ab00046ba41cf800232b20e3c001176107160008d248387000471d41a9800239aa0d3c0011b7506960008cda833f0004751418f80023b420c6c0011b81062e0008d4683130004754418580023b520bac00119f905ce0008db282cf00046c7415d8002360a0acc0011b3905560008cc882a7000474d4133800232d2098c0011c8d047e0008cbc822f0004673411580023392085c00118f904160008d60820300046f640fd8002380a07cc0011a1103c60008d3081cb00046a640e1800234fa06fc0011a3d03760008d4281af000468a40d58002386a069c0011d9103460008d4a819f000474240cb80023ac2064c0011b91030e0008e308173000475f40b7816e02be0578cb6816f000472f863b186615c4a0b80011cbe08044328e48815f00042f68e5e813f34cc1008cfe81371cdc7b940399046209401c409180d61312047c339089e0fe4119823d070e1c0c1ad8076810b18ec30e4027800201cc69880271096000475785731b120214aef40278002391c75785730bce009c751407d830e4bc4479807c810b04fc1ef4073800217b40398268804f104c01389ae80e717b400080ff014210140b1870f0bde0bd40e2815a80df00047264049831e01bc9a64047811e010602380490082114498d4041800201cc0248047056e394c6238c1918760104632884f061a53fc62a40418092011c03981dd008101ce000804902be039402382b71ca6311c62a8c3b087618c40398c65109e05d404240738002012472980471812311c22d82b71876061c327815f00e607e407983fd1336077423a809f269101ce00088b7137a318c12a8c65109e0a1a024c5ed0136011c43d8001009201cc427884b008e069c6324073800201cc024804718760d2c1e7803518123c6c3f78c6480fb1f1479683ae80e7011c0578034809300040398047009237b400f80911d3636740008e6b06961d943f785651d6202dc425807c816f3c6c1ec83cd04860cb4387855f0f41024600080b70f7a024205bc0010c6239ac1d989a513660cb438787650fde36747588e870fa60a1c42580b680e7011c057801e809300040238d9d003e09541988eb11d3618c40248e6b0eca02e43de807281731f4c234832708820214425870f016f061c1a5879f0e463dec4d292f111e61f1445283b68093011c024801e815f0fc419683ed04a212740d240478bda0004613804727e600d2053c0011db502165f1882c808f011c042809b08a2029c000845f1812311c61d8c650c9e061c3e9884f106e26e443f81ef2616316a053c001010a011c04d83fd02be16c46048c471876061c0578c190bce316c97594ff088602ec62a81d503e2029c23f813102b502be0008c6310aa02e2023c08507e2011c22683eb08d600dc43180af02be0d5ca6d857504c23dd2057c0011cbd011e042809b08a2057c17983090f6e011c0008c09188e319462d81db0c9e10ec42785870c5a20b44d289ab1366240c4a295cd09ea4baca7f930318c61d1c62a86030195011e228815f07e20d5ca6d81dd20ae4baca7f8046813700046184085813635fc0008085181102b64278dca813702142f680938002371a042c5e70109021e0008e2e810b17b400080870136116c32781db0882316c6138a0118ca161c316884f082626944d689b11366240c46d890f2b9a0b941438c630e921d2c3e78c3b010a306414b8319056a24041b382bd096e05640578729097102161f8858708a60ce4042809301be02b2049c45302a6064404981ea810f000404d85ed18b6309c0438c630002212c2c3864f114221dc61d87cd030e244447b89530b79021e00085ed010e0c6463184911831021e00085ed0cba3ecc61d808718c5026e04d80a39afe00fa04dc03f1e66000462340918bce3a8a042c0910109024e22992e703aa1814048942101bd021612b8f6e80e74d1c751403f8bda00d60008c6280470004767401f80023aba00acff5000300541058205041a007c634802300020322011c01f002a08341028bc2803f005400080b70046081423c865f0276132c605801f17f64bac06783fd046205cc19c870f2aee073a00fc01508f2000405b82050046197c09d9347180a03541b988b1020a00d200bc7ed0eb1005601f8017002a078c00f819f0d3900fe00b801503c60e2200fc017002a078c8298f33002a154c00bc01f0002008cac480150002005a00fc01503c601ca00bc0b703c63a4200ac015002e007c042803f0406067c67f40859e662fca01fcf3318fd007e00b80150711005e00f80151e66005c296401f80020054813803f0c82036c00a8001204e379401f4015810a005400f4073800202dc051401f8002008c05b9589014500560008023010a007cac48001004622c405b8c570002008c00a80b718ce4d1c06a83730c8e189c62e8c0b0b0e076c08080c30135007e0008023010a56240008023268e034404280b701aa0dcc32386270cce) (ReplayFast.packedGroup 6 0x24e2c0826c810f366c0fd8d2e80fb08041038bdc806f04b409d40318afe04a2012c13b00473ccc000401f9e6600d200ad5e50001003e21d84450201000e4318001803e0054007802301fa10f401b80cf012611840ed801f000204541a5884b03f600d4068930501a6368c4d28901052e000c0434023806a000408a8093004607ec06840238046212c01b80cf0002045400783d1018d008e00a801f803e024c00082010229003e000811502ee02bc01a811900031014007803500020cac0434001806e033c011801f08ae00d4007833701fa111400083170356071c14b80a10126076c01280d102be114400e92eb03ca07b434580bb022611fc8dd83dd231644cc1a880f701ea00c2012c1450047003c01a800106460092007c0a7006a082c00780af014e007c113838b003a008c06981ed0d1617bc05c84a324ce11ec93f400f814e007c21d8037019e115c012834b079e02f4068800f1096031c07e8183134a26ac4d888ed121e055c15a808708ea024c0ed8901052a0ab403e87bd030a1754011400f8126029c00f8037019e0f3c05e80d1001e031c07e907d24be02fc01240c7806e033c06c901708a607ac0cc8022817f00dc06783cf069610ec22b83190306021c4d284750b0a24040c2829500f9003e053801f090200dc0678025014e007c05e80d1012602fc2c28185030e049c07e83cf06ca47a400780c703a2209c0f6925b01b656c477440c7814e02f4068801f006e033c1e783650d16138c10880231f8a1ef492d40bf814e007c05e80d1006e033c1e78087004e08b407e81ed0d160c6492c40bd83c6082a053c3a9004b00d40638283018e17740c28037019e029c2318287136e22b44d38025010e369c0a6886f015e0eec06880fd0696076431a88970faa21d4159809303ce0dd4114402582a200dc06780a70bba061414389bb11be26dc4d388ad018e193423181c7052e111418680d3260a03440ec8635112e1f5443a84950e521c9c3db834906a60d440578449073204f40b281e7004602f415c80bf0b0e009418082fb0e9612e2063c0a70bba061401b80cf003e10b421d8195010e009c07e80c7061a02bc11994ff0415065621680a70bba061400f819501a207f404941958c9a00dc06787d329be26dc4d3812701fa060c18680af003a08ca0c1cda3082608cc108802282a3009c07e4037806e04540bb8037006a0544000811507de11ac35080d103f6024a0a8c037022a05440bbc01f0402024a0a8c0370233045404981fb02d24c14068403787de00dc08c81950b4a082a01bc0370233011c0c14037815e0fbc01380010882024c07e803701a2082c24783a904b6212c053808708d20464069880108d6054201bc09303b603f41f7822d006e08940f6868b003e092c6d181d108b6269443488dd08e61f7432e87e903ee021c3a38319052e05da130c42b0351090e12186811ced09760d9911084b70f9c236832f090e106420342198c7213f41c840698daa519a02fc06900be346a0a3c0af028e086212bd27b250e133489741c387a60f540e142558262067c21281a88187030c06a84670195030e22e84590185094e372859c849f116414b82bb056909366cc820719f108fe11f8cf7040e365a0fcc1f905d20e3c126424b914210b204fc09f040e07ec6cf4249836a06fc88f4245a4fe4a3428b9174847f080411f42438d0205ec6d842418352032c255819e847f07ec69541f985d207e426b84c9228907e689c84d1253105860b081f8847b181ca1842378c72098c307852883cb034c975815f044e02ec0f680fd052e368c22285ce83a307940e84169840200d411f81690dba007a0b4c23103f608fc100823d046e34cc00f8eab0c7605a211fc23d040208fc75582010bae007a11fc23d006a07ec432884b030a03441fb823f07020cec06c9574847f0ddc053865108d211241fb95c5010e034c31880d103b607b407e868b088a368c14b853d134a26c448392f1136620dc1d2836d02f60e8c20782f10682496211ec035040207ec069823d109608fc12080d10716008c19180a71c220e94067424190ca08fe4258d33003e0e2c042955b1d4a04f46f785870c56368c4d589450b42128c2f48e92847b00d410081fb046e34ccae1801e846f1b7401a40d384663a7406988651b6a08dc01a958101a508de112800d01a618ec0fd8d4084670894119800c846b08040064233840236d2118c571006908962f680d2843302bc0a58d44806b302c01a803f0bda2f6201fc03f0402312201fc035007e319c1508218807f08641128373007e00d4226823110960fac61e83150bbe3172118c035085630f4115c44d056108962eb8034843307ec5f9403f806a02bc10c803f1ca64eaa10cc03f189208045ec403f806a219419186ab18ce30f401f8bd903f62fcc31d945f0716175c09e8c5d06e618b42068587129e0b54a0b8569111a315c84b8c5281f333ac07c82190bda31aa10ccd0b04320804682421981f2219c7c14199827a06620b6c4fd0ac6195410e816d0aa1085e31c8d58816302c48cc83c0841f1b2c6da420d9a161cac6a0420582fa05fc6c841df89a606fc0dd911081db368c0a9408f8e220d14148402781da177419b8205004e0cdc10280a101da082c2b9808f025a18bc0ef82368417024c068814583fa007a076c5dd2bae024caeb8145019e)))) (q (q (ReplayFast.packedGroup 6 0x300c012842b03f630e41158bea822721940899584817b300c5f58015017a08d2089c3430069042e2b9856f004903e603e800c81e318b43de849b030a26ac11088ed1b120dec0a5800c815f014412c855e80ab081c0f04041802a02bc1b98c4d0276010402a40af90aa1c3c054c04b0ae602a201fc025007e300a02bc0af00ad03be2b8821281cb039407792c303864b2a077c0891a6e4aea072d2ad2536071c95240e1a3e200340d98183225e46dc03594a081bb09549554057a54a015c95d40d7a41a06cc8a840af815e070c0e8913a815f4a6c0ec9146814f0efc6e180a707720592053c5ed19c60464006404b809602bc1a080a701ae3aaa053c0a7015e012c1a28dc2814f080405340d783ca0efc053804b015e0d04043c0870402081c67d40c581ae03140ec80892261035e93d912f03024a2a062d12b01fe49f2057c5d703c902b690581d923f102160d9921680970d1402580ad014e05a404240ad809600740538341013d01ce40e82088097012c1a080a7010a08040568d328097029c0428201015e012c10f8072815f079419b868b01b64d52025c0d703ca029c042833702fa16c40d585e9015e15c4ae1881b102e077c023801b05ea13141478689009502be0f2811d02460a148d583b5241a485c04491fa815b07ec053408581ba33fc19b8085015a083c05380af0a8a035c0d340ad83ca031442580a7015e13b42ef81a6810b0d046cf80dd03ca0fec070835704be02b467f833703ca0c5c00e838b010a11448ee820f034e04f405d85870c5a3e744d589ad128a236c2d185a10f6e0e5c11082c11ab617a403640e18b62029c0d581a3066e079418b8cff0c7600741c591dd041e1a2c0d38121023a18b417e83e9015a092410140df8862481206ec0a7040e0d046cf40d78bbe0792053c1e50bda029a062c5790229029e12680a703ca4d5405380c503ca20cc08980d7065605b206bc1e5014e15e410b40c589fa079432a857905aa1e443c381cd02261542060c0c1038607448a040c1a29a07649504095812a4af48a98431254d029e05381e4817f4b2c0ec9158813b02240c09150812f4a3489981d924fd025604a929d03a244f204ac1d9044d022e122811f017d01ce1a08337009b01346f7405980b206e40d6911e80b309748d1404d8e56034a01bc1b92275009e20a93648047067c036815280230794228835707ca1f840008037072e3c2c154801104ca008c261802703d100de00085730fc21f1c24c8e510182040c01b8143033500de3f080010ae61f1c24c80c102060f941ab80370986129a01bc7ed006e0674083857c806f0f941ab84a6804f031411c8063054e56a2011c45106ae15cc1cb8f0b05520044132870f008d00463f6949d002206742bb80c52b51008601080f9004a009c0394021804a013406f8037038a01cc04e804d01be00dc0e2807303ca035c01180e10ace022c02c8021020604aa02cc059012a06440d78097025d02561f186d8807705841b882f88047008c01d81ff01e201cc0f8800101763a2a039c023107d00ee0008037038a013406f83e500750136011802502ea20fc2ee8365004603c40398201021500de0ba802301e200dc10085dd021500de012802301e200dc039883e806f008c41f800101ca0ff42f3809501ba054400080e510aa05d40c581870c9e00940f283a10556008c078824b129e25544d388b90f8a03cc026848108fe47a40e48037024a15ec077404d90aa079401180f10872368c41780e10e4615ec02686ff0f4d092e2c38ad90b7903960ba818b030e193c01180f103fe039410087d3050e042c4dc85e710fe4c2c06e4195a51649ec69b928681ef1ebc40f40f581ee03d41788195096d033e067824b02a909568ab84312581039e010801301cd0936126825510ae02e212ac24d004a00341898000849b33a41268861022d093600682d5022d092e06781a907a204c211bc69b299e2222119d13f0386452a114d2a9257e10c48aa4227a292070c8a942258522088e17a80468423532c108405b8e2e016c36a82f71315084e2b9800084230bd41e3420b8416175c8af420b8e1e00020fcc00d040205ca0fbc06d03db30140d3cdbd034e07dc43381ec83ef4b1c0f6c1a70bda218464895c3049907ae0b98105059607520f3c6e721c502d64db894f107202d42dd41e5868a00020c7c18f109e067a0f1c20100dd056e26f815a83b3135c0ad41d189a2056a0e3c4cf02b5070e264815a81ff136c0ad404d90aa013204ac85501fd005e23880168127025402a405f80be1b82047c345012500c61a2803080d30294047405b80b601a20ccc77729ad026e19c809a832b084c1114185888217120c1c1ad037647c20bbc63b2356010c4c9416584023aaa00ac5d70029057e0f0820702e9033e0e180ce82af09540aa41518c5a18d406e414d8bbe19b43349406807f55c401f41458f420002099c0470a8e1e9204cc1dd00fb01f45ff81fb17cd00ae04c808d005504a60dd81b523410346068815a824f367c0be8eaa823f14644d1408b81164f7202fc1ab00bd04664308581022b036c11b40fd8e6a014401c859081a3095c668912b09a249e2067c11f079e04ca063c1310312098406540bf848a45c428a9172808f13cc0fc815a804b008c012804700a902f602083728007219400140b985aa0032053c5ed0019) (q (ReplayFast.packedGroup 6 0x84387804b002a1fac12c801709d6157c00584150125005e00883ef002a1fac12c83c7004a012c38780450516003c02480210e72263416d82d9001a080401c815e802b008400a80770022008401280490e72003400784790082015442783ef0ae620fc10081f900f203641d580bd0c0a16642e04015801e11e4020843b004a012402a884f00220fbc06080210e46012c00a81e1001a073c0eb86510106014414b8319095a0694316882f134a20fc97888dd057e03cc01d4015801e010401280490ae6005423c8055109e0094025883f040204140ea80bd08a200740fc81f10176174200ac00f08f20104012804900aa213c0108723107e080408281d503d60c6400e824f02b9004600784790021003e799800f00231c3c012803110aa02a2007c0250092003c799883e801f00941d2801506ae0fbc496819f0c5a01e4007804902de032c228815900421c8c38785730096004429e884b0f4a044c0558499048d004601283a5002a0d5c1f7892d033e18b40ac804902de032c328846900f2003c0aa80210e461c3c2b9804b0e8e1e94008884b031220bc0be8587134a269c05a92f10d3d00560128049074a05540ac83ef00421c8c387804b026200540c4817d0a8a067c256863f0282032c00b884b007a008c06a802f00661cdc39881f300c60234027402f8e921d2c0ac8469026211040ed83ef00421c3c012804b020202bc14b81531b4626949788901081e0d3c1a680f48047012c12882e30abd005e01283a500421c8c098804902aa00540c48545033e0564327817d004a15cc387804b0f4a1d1c24f815907de05040658469095a11040ed804902aa00843918765079602ac08e80d504e2014436181010f9a054c149883b0c6201ec4db89b9134e3e1c455883106de0da40e04015804a0e94098804902aa0fbc01087230e1e15cc00a87ed002e00bc425881f0bb21edc2e9818f0296126c4d58945004609f2017c159002a032c32880c30fda1104012804b005e15cc2e9819f0c5a052c209853d134a1d1c978819701d6008e2fc802280431c3c012857300960f7c0a2884b10c621543a3802100d2056406595cd136e269c03781310826047a037c025009215cc1ef886310aa00c40108011107d005e3f683ef0096005c1288fe106ba127435e4069804a012403481e1004215cc1ef886310aa00c41f7884b0e1e012c0a2876500de004410f80bd02e607ac06c808a80df218c41f4069804a15cc1ef88550092218c02a803100421fb41f7870f009605143a3884b2b9a26f445b806902f201740374021804a15cc1ef886310aa1c3c02581450e8e212c024803d0182015404d80810e8e00940c6864d107226dc4d38f9d112e18c4010821f02e5026e012857307be2154024886310961c3c02581450e8e00f402a80c1010206343268839136e269c41f821f03f218c43958b09020a01e480b815d0f7a07b2040c025107e080410f800c80df0804049800c80d30094025840f01e620fc10082bf001900f60ac80cb02aa0624ae6817d007a20fa02ac11704020322024c5dd0ae60284387811902c500f6012857302b2012c4db89bd134e22dc20780f306d60afc07681008073405c33f4031804a012c02a88690ae601bc01880d9007202cc01e8265166100e6012805510d201bc018811500f2033c38785730072009406c809b08a600cc3878573101a200440d80c500564fac1b083ab0be202ac0b584c127e100e602580a5008e206c246403180de077402a88690e1e00942b981150096020406383fb08a2033423b80390f421d743ab849909f6038c0558237207600c48694039804a012c0e985730ef213ac1f9803900921d0c03482910a061c740468cbb0206072a066c0250ae6012c0848765021a0332063c1150102003402a884b018e080408280c902ce05cc0ae830d084a06342e981ec810301bc02a8869004a15cc2fc406f822a20fa02ac02500de0154832800080ab00940378567022a012c00780550352032c0aa81590202076c000808101aa0a5c38783df0f4a0f2c3918747005e20fc32080db01e206242148241103204c2078c4fd0cb203f202ac06f022a009402a81e103fa03c202ac025022a080402a80f1845a0082040c081004901be08a800d01e201bc100816680df03c40378115001a078c08a800d07a6009410081eb01020002078c00102a601bc080872b02b2076c08a81a90196003c012804b0ae6020438783df01aa1e941e5907f052e1d1c05584fb019e04c41a5842901e2048208fc5d3033d01be08a8025009601bc0d480cb02b200042b980810e1e0f7c3d283cb0e461d1c08f80cf026211041a580f106fe04860cf85d30311031e08a81570ba6031a037c115001a0094025800101021c3c1e5811f040200940b3806f02be0574212901703d9047e1fd8596823b012c2b98252822b00042ee8025009615cc08a8f6f0e1e04662f78222822b0284012411387ca1f8c3e187e1095a064a06ec1c3223103060f7845b08b2115c0ea841102cd02f61ea815c8147030406e4053837e445a01fc03f185e014c620802507ee56fc01a405388f200fc6178c03004a014c1008e53001900fe012803f001a02f40518052817b044c012403f9806009401f8c5903f62fac05e82a1188100fe6018115109e31040fd803f17d5045660181150402310208ac0250436) (ReplayFast.packedGroup 6 0x1144a748898807f0084018800d001600fc03480ef008301041eb80f1004a00ec037804100c600b429980e7015e04dc3d880f6807f0084001800b006200b4035803f01de004c07c403f8016008403180910d8e01ac97f82112996009c17a8003007e47c404491f2807f0284005802d007e0134021808923ca486c90c83a7106a39fc0368e7a8087482c8f1920f24260e9c05b403f80620034005804f0192010c01f9212809b4854044921c808700c4006800b009e2034064803f241648448f1920f241a1ab43d5821500c212d201fc089006a013490b40278016018c01082f50062003400191ed23be009c8fc8053299601ac108920125fe0e9c8fe80b72406013c736820706d9009e0318031001a457c02940218006002c0138023007e201440b802100b202b4021847f00a248043878273078e477c1d38e6c80a3002c0138023004200fc40b80ad008611fc001802d0175010e8f891ef038647b2010c03f0046009c018800d0006018c0288021010e205c402800b02fa05fc1038cf101160f1c680884f00b90086028803f102e20140118027006200340058063005a017c0be81ed004201b41218043078e017613980a2804300fc011802d00620034031805f02fa07b4402802700160174121862d00410176402806300be00b40be81ed02fe002c31580210e1e09d2010c5870de60f1c02e80210b42251c494827301a203b40db85b702b5008609e802080bf029c1b94051807e00c4006800300c61c3c09340438486022c4278db6802b005404e809723e900fe01180470062009c0058051007e010c00681b50006017c02780c9006a0394026c04d0102027a02fc055008e00340528045015600e48618111019a035411f403f801a06ec03f4027804600c4006800b00c60214033803f054a043c5bd807b004e02f40dd8070804f002c0168051017e1c3c0138146807f021403183b500960214018800d0006002c016809500a2205c13f803f00e601ec05f805f029217042408656817f46dc8d981c3236902ee38780ba812b0214018800d0006002c0dd8071007e01ec387809e807f205c052803e810b02540238817014a066404240958016011c40b80a3102202544138008804f20144088073073e099c01340bd8e1e00d2059c04b0515016602c91f701be446a02cc05903a207648fa40ad81c6482204ec0890386481a001c0032ba6123c0258034806f00942548036812f033c00a408580aa152a038c0f5018d01a605980ad030203fc8fb405981ba445a028c05103290046035801080a301440e180892511015e077804b0449014693e81c724f100fe08880aa802303bc025915f001f4bfc3d240098046015c008800f00a200fc0048f11006e447c0378001021614cc29d910501a607d40368dbd036201a402c800c806f00ec01b403f807600240c090d9007e00de03a803701ce06ac065403f8302021407780010a7600fc0068069017901460078011013a02fa007c023000203f40288097002223e488f800f220a018c038400f81e607d40f6806d001e00fa04bc0110002076447c80d7012d03f640b801c80230044000c0490001004600880238216008a04bc0310019004689d8011255a23e48fd8031001a06dc40e80968023004489d40e780aa14cc073401181fe4a940208011006202d201bc03b00de229c299804901ce003403485c2802300ec84a8009035603f401b8011238903f68fd81b3227503a604491c480ff002c00681bf036a441c03f919d0202467c077803b01fa03a42c58f9881fb00340da81bf220e01fc8ce8101233e010407783cd01fa0a140948d37233503f603d848f00f901fe00681bf036a441c1e6806b2996469c07e919f01de14e403f806f0082469403d91632352210441a847f029e55f462540fd801a06d40df910701fa022410581288203070c8cd40fd836a466a07ac0f5038e02248df40f5a396070c8e140f18846106c245809881db08a411981d903a24a7a075c3fb02e1039e012861e81c7480c0e1921481b70c3c177953724c5036610781fb0419031e06391d081ab005428b91f5019f071c8fc40cda2ca45a40e191668167446c88b80892239004e272807f002602ca065c1390195032602780c8819714dc0d0401180ea0042064c03500621a2c0408003013e0032063d1c91a6e4702061c4eb0e861c6c65d40c18096457c038812c809b083c100804c80fb01f418340bda32a07dc95640bb9d4a01b40694001842e0002053c0a7000102e60738000816b02e400040b382ee0002057c14d0001023e047800081574f2c00040a984320002052c23d000102860de80008137570c0004093843a0002046c26d0001022e12f800081070b540004081aab6000203dd1ab000101e6a0c800080ef4d54000406f8cd20002034c5e10001018e2eb800080ab195400040518c6e0002027c861000101262b18000808b19cc00040418ce2000201ec66f000100ee3368000807318ec00040338c720002018c5ed000100be018806b005d00c60009355005e044497f822e805f000431c8de502220872016c5df0001009600086710c125064011c2310001001e0008007109600b2010d59b00010076a0b8000802f13840004015a3ee481469b920a802314dca05400b8bd200060058000801f012c096400b804a0044358800f08f20094024801107de))) (q (ReplayFast.packedGroup 5 0x2601180011036207400580630062011c0078011025a020c04d81070266001400684c50b9201a400480d9013e1a1c0154011800210040008023103600c400b807c801f0004011881b0062012c00e8039003e01f2003c28100d6003a002c00100c600c417340038002002c018802d07f60012000c0030092000c00088170105001600d94a48003000c0058063006200b4008804705ea001403480070001001625488a70b860a3c00280a88003004c00580630022011c17a8003006600b41478291000a0b4c00c805500ee13f400080b921be03ec1ed401983ba002c0318011008e0bd4147800500d200c4009800300ee0004054813f00320f1c9c7401980c600b43fd82a90f61004e005806300ae0046008806b0006019404940118062000c0058063002200bc5bd4011800600cc9c140038016018c018802d001a008417a8029004e000c01d803d008a001ca65806b0122084440f86950d121f2c00981b5001a001c0d68011237202248d94013a94a0e4c0594011801a0384008802a800f06d40624003800e00a4013802100620034001800b00c600b401280ef0026026400c803680270034077837302fe05f4035821100261a8c1038cf0806f00940778029004200c4020800c804b0094400801c804b002c031802105ea00a41e38025004e00c4006802b840a3a0c0bd8dc2804b013c03c40078016009400340298042002c01880370056001c014402b807e0084005900f0d12229c01684b311f200f440f87cb00c60bd44c685c9005500fe0058021201e13ac015c00b00c600840f38031006e23e401e879d00720034001809e8053002c0108055005a229c2e1900f0d1200c401b88f900c6079c25480750a82187c27a8505008600ac014804f007e0232014c00b0062008401b84b300c6079c05088a7201e0bd401680290d121b1c025811b05de38ac7198e2d01a6161c036862b0c9a036c8c69089248e4d74182402b8086002c01088f900c6079c80782f500a6012c015808f0516172402880d3026a013407491d4809b145402691af238645fc11d91ac80a7002c0318031005300a49ca4051801600c4010803711f2403c03181e705ea003413b808d0b92034c0dd804d24b249fc922918b0b364a42026c51524864a0402d91888087002c0188021006e23e4807868900c6079c03a82f500ae0a4401a804f007f1e7419c80c2804f0084018800d0016018c0168027007e457c4d08045009a010c0ee8f0f016101360128fc703b23baa022c00b00c6008401d80c10179010e01f881700aa011400cc0210016018c4d0801922be2044018800d005a03bc1eb853301ce3c3c00d80af0f66) (q (ReplayFast.packedGroup 1 0x16000881b006202d40088005001e00240118001103620740058063006200b4075800d000e027a008c0011036026a007c4010001003600a81ad00e1) (ReplayFast.packedGroup 0 0x11800110362074005806300620024002800300a602d400680070069)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41614 : (runProg 6 (evenMask 217) (s41614,get4 s41614 0) p41614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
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
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h62 h79 h80 h84 h98 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s41614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u108 Z3084 108) 124),Z6396,(R u1 Z3 1)⟩,⟨(R u16 Z783 16),(R Z4029 u8 8),(R Z7360 u98 98),(R u16 Z783 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z4774 u8 8) u79 79),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5495 u56 56),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R Z163 u8 8),Z3337,Z6532,(R Z163 u8 8)⟩,⟨(R u84 Z1032 84),Z4170,(R Z7693 u98 98),(R u84 Z1032 84)⟩,⟨(R u16 Z1626 16),Z4920,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2497 49),Z5693,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z329,Z3589,Z6708,Z329⟩,⟨Z1180,Z4378,Z1180,Z1180⟩,⟨(R u109 Z1906 109),(R Z5072 u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R Z5992 u98 98),Z2660,Z2660⟩⟩,⟨⟨Z524,Z3813,Z7060,Z524⟩,⟨Z1335,Z4588,Z1335,Z1335⟩,⟨Z2076,(R Z5238 u79 79),Z2076,Z2076⟩,⟨Z2872,Z6170,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3147 93) 109),Z6432,(R u65 Z28 65)⟩,⟨Z883,Z4064,Z7493,Z883⟩,⟨(R u93 Z1490 93),(R Z4815 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z5546,Z2329,Z2329⟩⟩,⟨⟨(R u84 Z184 84),Z3422,(R Z6564 u98 98),(R u84 Z184 84)⟩,⟨(R u93 Z1077 93),(R Z4206 u79 79),(R Z7740 u98 98),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4957,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z5732,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z395,Z3647,Z6798,Z395⟩,⟨(R u84 Z1228 84),Z4436,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1948,(R Z5123 u56 56),Z1948,Z1948⟩,⟨Z2731,Z6028,Z2731,Z2731⟩⟩,⟨⟨(R Z560 u79 79),Z3866,Z7182,(R Z560 u79 79)⟩,⟨Z1360,(R Z4659 u56 56),Z1360,Z1360⟩,⟨(R Z2158 u44 44),(R Z5267 u79 79),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2889,Z6214,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3258,Z6460,(R u65 Z62 65)⟩,⟨Z934,Z4101,Z7577,Z934⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z4850 u8 8),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2364 109),Z5599,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z265,Z3489,Z6600,Z265⟩,⟨Z1118,(R Z4231 u79 79),Z7775,Z1118⟩,⟨(R u103 Z1808 103),Z5002,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),Z5782,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z465,Z3707,(R Z6847 u98 98),Z465⟩,⟨(R u84 Z1244 84),Z4496,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2016 103),(R Z5161 u56 56),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2784 u126 126),Z6080,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z589 u44 44),Z3922,(R Z7249 u98 98),(R Z589 u44 44)⟩,⟨Z1407,(R Z4733 u8 8),Z1407,Z1407⟩,⟨(R u108 Z2218 108),(R Z5298 u79 79),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z2975 124),Z6258,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3307 124),(R Z6494 u98 98),(R u1 Z103 1)⟩,⟨(R u84 Z1016 84),Z4134,(R Z7643 u98 98),(R u84 Z1016 84)⟩,⟨(R u29 Z1565 29),(R (R Z4890 u8 8) u56 56),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u16 Z2444 16),(R Z5649 u56 56),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z291,Z3545,Z6664,Z291⟩,⟨Z1144,Z4323,Z7848,Z1144⟩,⟨(R u108 Z1849 108),Z5042,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2604 113),Z5958,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z498,Z3756,Z6877,Z498⟩,⟨(R u93 Z1299 93),Z4535,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2057 103),(R Z5217 u79 79),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2821 103),Z6128,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3999 u8 8),Z7323,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1441 84),(R Z4754 u8 8),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2281 108),Z5443,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3028 124),Z6358,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 (R u108 Z3088 108) 124),Z6402,(R u1 Z8 1)⟩,⟨(R u16 Z790 16),(R (R Z4034 u8 8) u56 56),Z7369,(R u16 Z790 16)⟩,⟨(R u29 Z1470 29),(R (R Z4779 u8 8) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z5514,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3353,(R Z6537 u98 98),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1036 84),(R Z4175 u56 56),Z7699,(R u84 Z1036 84)⟩,⟨Z1654,(R Z4925 u79 79),Z1654,Z1654⟩,⟨(R u113 Z2506 113),(R Z5704 u56 56),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3613,Z6753,(R u103 Z336 103)⟩,⟨Z1193,Z4386,Z1193,Z1193⟩,⟨Z1925,Z5097,Z1925,Z1925⟩,⟨(R u84 Z2667 84),Z6000,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z533,Z3823,(R Z7118 u98 98),Z533⟩,⟨Z1344,Z4602,Z1344,Z1344⟩,⟨(R u45 Z2089 45),(R Z5248 u79 79),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2876,Z6184,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 (R Z3179 u61 61) 62),Z6440,(R u65 Z32 65)⟩,⟨(R Z905 u20 20),Z4074,Z7514,(R Z905 u20 20)⟩,⟨(R u93 Z1494 93),(R (R Z4822 u8 8) u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z5558,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z189,Z3430,Z6572,Z189⟩,⟨Z1091,(R Z4212 u79 79),(R Z7746 u98 98),Z1091⟩,⟨Z1734,Z4967,Z1734,Z1734⟩,⟨(R u49 Z2523 49),Z5738,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z402,Z3656,Z6823,Z402⟩,⟨(R u84 Z1232 84),Z4451,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1972 u98 98),Z5138,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u62 Z2752 62),Z6046,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z564 u79 79),Z3875,Z7187,(R Z564 u79 79)⟩,⟨Z1370,(R Z4678 u56 56),Z1370,Z1370⟩,⟨(R u108 Z2166 108),(R Z5272 u79 79),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2893,Z6224,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,Z6470,(R u65 Z67 65)⟩,⟨(R Z957 u20 20),(R Z4106 u56 56),(R Z7592 u98 98),(R Z957 u20 20)⟩,⟨(R u93 Z1527 93),(R (R Z4855 u8 8) u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),(R Z5604 u56 56),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z275,Z3498,Z6614,Z275⟩,⟨Z1122,(R Z4236 u79 79),Z7790,Z1122⟩,⟨Z1819,Z5007,Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R Z5807 u56 56),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z472,Z3713,Z6853,Z472⟩,⟨Z1254,Z4514,Z1254,Z1254⟩,⟨(R u103 Z2023 103),(R Z5179 u56 56),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2802,Z6090,Z2802,Z2802⟩⟩,⟨⟨(R u108 Z600 108),(R Z3976 u8 8),Z7257,(R u108 Z600 108)⟩,⟨Z1411,(R Z4738 u8 8),Z1411,Z1411⟩,⟨(R u108 Z2224 108),(R Z5306 u79 79),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z2988 124),Z6270,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3314 u126 126),Z6502,(R u65 Z117 65)⟩,⟨(R u84 Z1020 84),Z4143,(R Z7649 u98 98),(R u84 Z1020 84)⟩,⟨(R u29 Z1569 29),(R Z4904 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 Z2466 108),Z5657,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z295,Z3559,Z6674,Z295⟩,⟨Z1148,Z4331,Z1148,Z1148⟩,⟨(R u108 Z1853 108),(R Z5053 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2614 113),Z5966,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z503,Z3763,Z6924,Z503⟩,⟨Z1311,(R Z4540 u56 56),Z1311,Z1311⟩,⟨(R u103 Z2061 103),(R Z5223 u79 79),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2828,Z6136,Z2828,Z2828⟩⟩,⟨⟨Z715,(R Z4007 u8 8),Z7332,Z715⟩,⟨Z1445,(R Z4758 u8 8),Z1445,Z1445⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5457,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3032 124),Z6366,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R u108 Z3092 108) 124),(R Z6412 u98 98),(R u65 Z20 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4050,Z7374,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1480 29),(R Z4800 u8 8),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2320 109),Z5523,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3372,(R Z6548 u98 98),(R u84 Z175 84)⟩,⟨(R u84 Z1040 84),(R Z4194 u79 79),Z7718,(R u84 Z1040 84)⟩,⟨(R Z1658 u80 80),(R Z4930 u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2510 113),Z5712,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z380,Z3620,Z6759,Z380⟩,⟨Z1198,Z4418,Z1198,Z1198⟩,⟨Z1934,Z5108,Z1934,Z1934⟩,⟨(R u84 Z2673 84),Z6012,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z541,Z3849,Z7147,Z541⟩,⟨Z1349,(R Z4607 u56 56),Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R (R Z5254 u56 56) u79 79),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2881,(R Z6194 u98 98),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u62 (R Z3183 u61 61) 62),Z6448,(R u1 Z37 1)⟩,⟨(R u84 Z920 84),Z4079,Z7541,(R u84 Z920 84)⟩,⟨(R u93 Z1498 93),(R Z4833 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5580,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u1 Z206 1),Z3456,Z6584,(R u1 Z206 1)⟩,⟨Z1102,(R Z4216 u79 79),(R Z7761 u98 98),Z1102⟩,⟨Z1765,Z4979,Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z5746,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z406,Z3672,Z6833,Z406⟩,⟨Z1236,Z4472,Z1236,Z1236⟩,⟨(R Z1976 u98 98),Z5143,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2764,Z6056,Z2764,Z2764⟩⟩,⟨⟨Z568,Z3879,Z7233,Z568⟩,⟨Z1383,(R Z4693 u56 56),Z1383,Z1383⟩,⟨Z2189,(R Z5279 u79 79),Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z6238,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3274,Z6478,(R u1 Z89 1)⟩,⟨(R u84 Z967 84),Z4119,Z7611,(R u84 Z967 84)⟩,⟨(R u93 Z1532 93),(R Z4863 u8 8),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),Z5612,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z282,Z3505,Z6622,Z282⟩,⟨Z1133,(R (R Z4240 u56 56) u79 79),Z7807,Z1133⟩,⟨Z1825,Z5016,Z1825,Z1825⟩,⟨(R u49 Z2586 49),Z5846,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z479,Z3719,Z6858,Z479⟩,⟨(R u29 Z1266 29),Z4519,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2027 103),(R Z5208 u79 79),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6102,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z3982 u8 8) u79 79),Z7266,(R u108 Z607 108)⟩,⟨Z1416,(R Z4742 u8 8),Z1416,Z1416⟩,⟨Z2241,Z5422,Z2241,Z2241⟩,⟨Z3016,Z6278,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z6514,(R u65 Z127 65)⟩,⟨(R u84 Z1024 84),Z4150,Z7663,(R u84 Z1024 84)⟩,⟨(R u93 Z1590 93),Z4909,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2478 108),Z5666,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z299,Z3570,Z6682,Z299⟩,⟨Z1158,Z4347,Z1158,Z1158⟩,⟨(R u108 Z1864 108),(R Z5061 u79 79),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2626,Z5978,Z2626,Z2626⟩⟩,⟨⟨Z508,Z3774,(R Z6982 u98 98),Z508⟩,⟨Z1321,Z4554,Z1321,Z1321⟩,⟨(R u103 Z2065 103),(R Z5228 u79 79),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2832 103),Z6148,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4012 u8 8),Z7345,(R Z721 u80 80)⟩,⟨(R u124 Z1449 124),(R Z4763 u8 8),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2290 108),Z5463,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3038,Z6378,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3096 124),Z6420,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4055 u79 79),Z7384,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1486 93),(R Z4808 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z5536,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3382,(R Z6556 u98 98),(R u84 Z179 84)⟩,⟨(R u29 Z1050 29),(R Z4200 u79 79),(R Z7735 u98 98),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4936 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z5719,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z386,Z3639,Z6770,Z386⟩,⟨Z1203,Z4427,Z1203,Z1203⟩,⟨Z1940,Z5114,Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6020,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z548,Z3855,Z7177,Z548⟩,⟨Z1356,Z4651,Z1356,Z1356⟩,⟨Z2136,(R Z5261 u79 79),Z2136,Z2136⟩,⟨Z2885,Z6202,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3235 u61 61),(R Z6453 u98 98),(R u1 Z42 1)⟩,⟨(R u84 Z924 84),Z4088,Z7545,(R u84 Z924 84)⟩,⟨(R u29 Z1502 29),(R Z4840 u8 8),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5592,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z244,Z3467,Z6592,Z244⟩,⟨Z1111,(R Z4226 u79 79),Z7770,Z1111⟩,⟨Z1789,Z4991,Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z5769,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3689,(R Z6842 u98 98),(R u65 Z447 65)⟩,⟨(R u84 Z1240 84),Z4479,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2009 103),Z5152,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2776,Z6066,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z576 16),Z3883,Z7242,(R u16 Z576 16)⟩,⟨Z1394,Z4707,Z1394,Z1394⟩,⟨(R Z2210 u44 44),(R Z5292 u79 79),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 Z2952 62),Z6248,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3297 124),Z6488,(R u1 Z99 1)⟩,⟨(R u84 Z971 84),(R Z4124 u79 79),Z7638,(R u84 Z971 84)⟩,⟨(R u29 Z1555 29),(R Z4875 u8 8),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5634 u56 56),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z287,Z3530,Z6656,Z287⟩,⟨Z1139,Z4314,Z7817,Z1139⟩,⟨Z1834,Z5028,Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R Z5859 u56 56),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z491,Z3735,Z6869,Z491⟩,⟨(R u93 Z1286 93),Z4528,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z5212 u79 79),Z2041,Z2041⟩,⟨Z2817,Z6118,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z3992 u8 8),Z7285,(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z4747 u8 8) u56 56),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5434,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R Z3022 u60 60),Z6350,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨Z139,Z3325,Z6524,Z139⟩,⟨(R u84 Z1028 84),Z4162,(R Z7688 u98 98),(R u84 Z1028 84)⟩,⟨Z1606,Z4914,Z1606,Z1606⟩,⟨(R u49 Z2492 49),(R Z5676 u56 56),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3581,Z6694,(R Z321 u8 8)⟩,⟨Z1169,(R Z4355 u56 56),Z1169,Z1169⟩,⟨(R u45 Z1880 45),(R Z5066 u79 79),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2652 u20 20) u60 60),Z5986,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z512,Z3797,(R Z6993 u98 98),Z512⟩,⟨Z1329,Z4570,Z1329,Z1329⟩,⟨Z2071,(R Z5234 u79 79),Z2071,Z2071⟩,⟨Z2868,Z6158,Z2868,Z2868⟩⟩,⟨⟨Z750,(R Z4022 u8 8),(R Z7356 u98 98),Z750⟩,⟨(R u84 Z1453 84),(R (R Z4770 u8 8) u79 79),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2301 45),Z5474,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3080 124),Z6386,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3085 124),Z6397,(R u1 Z4 1)⟩,⟨(R u16 Z784 16),(R Z4030 u8 8),(R Z7361 u98 98),(R u16 Z784 16)⟩,⟨(R u124 Z1458 124),(R (R Z4775 u8 8) u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),(R Z5499 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3339,(R Z6533 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1033 84),Z4171,(R Z7694 u98 98),(R u84 Z1033 84)⟩,⟨Z1628,(R Z4922 u79 79),Z1628,Z1628⟩,⟨(R u49 Z2499 49),(R Z5694 u56 56),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3591,Z6712,(R u103 Z330 103)⟩,⟨Z1181,Z4380,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5089,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2661 84),Z5994,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z525,Z3816,Z7087,Z525⟩,⟨Z1336,Z4595,Z1336,Z1336⟩,⟨Z2082,(R Z5242 u79 79),Z2082,Z2082⟩,⟨Z2873,Z6178,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3150 93) 109),Z6434,(R u65 Z29 65)⟩,⟨Z900,Z4066,Z7500,Z900⟩,⟨(R u93 Z1491 93),(R Z4816 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R Z5547 u56 56),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z185,Z3424,(R Z6566 u98 98),Z185⟩,⟨(R u93 Z1082 93),(R Z4207 u79 79),(R Z7742 u98 98),(R u93 Z1082 93)⟩,⟨Z1723,Z4961,Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z5733,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z398,Z3649,Z6809,Z398⟩,⟨Z1229,Z4443,Z1229,Z1229⟩,⟨Z1949,Z5127,Z1949,Z1949⟩,⟨Z2734,Z6030,Z2734,Z2734⟩⟩,⟨⟨(R Z561 u79 79),Z3868,Z7183,(R Z561 u79 79)⟩,⟨Z1364,Z4671,Z1364,Z1364⟩,⟨(R Z2159 u44 44),(R Z5268 u79 79),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2890,Z6216,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3259,Z6461,(R u65 Z63 65)⟩,⟨Z936,Z4102,(R Z7578 u98 98),Z936⟩,⟨(R u29 Z1508 29),(R Z4852 u8 8),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2381 u126 126),Z5601,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z267,Z3491,Z6606,Z267⟩,⟨Z1119,(R Z4232 u79 79),Z7782,Z1119⟩,⟨(R u103 Z1809 103),Z5003,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),(R Z5785 u56 56),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z466,Z3708,Z6848,Z466⟩,⟨(R u84 Z1245 84),(R Z4498 u56 56),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2019 103),Z5173,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2785 u126 126),Z6082,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z593,(R Z3958 u56 56),(R Z7251 u98 98),Z593⟩,⟨Z1408,(R (R Z4734 u8 8) u79 79),Z1408,Z1408⟩,⟨(R u108 Z2219 108),(R (R Z5299 u56 56) u79 79),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z2976 124),Z6260,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3308 124),(R Z6496 u98 98),(R u1 Z104 1)⟩,⟨(R u84 Z1017 84),Z4136,(R Z7644 u98 98),(R u84 Z1017 84)⟩,⟨(R u29 Z1566 29),(R (R Z4894 u8 8) u56 56),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2451 16),Z5653,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z292,Z3546,Z6666,Z292⟩,⟨Z1145,Z4326,Z1145,Z1145⟩,⟨Z1850,(R Z5043 u56 56),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z5960,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z499,Z3758,Z6901,Z499⟩,⟨Z1304,Z4536,Z1304,Z1304⟩,⟨(R u103 Z2058 103),(R (R Z5218 u56 56) u79 79),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2822,(R Z6130 u98 98),Z2822,Z2822⟩⟩,⟨⟨Z671,(R Z4000 u8 8),Z7324,Z671⟩,⟨Z1442,(R Z4755 u8 8),Z1442,Z1442⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z5450 u56 56),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3029 124),Z6360,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3089 124),Z6404,(R u1 Z11 1)⟩,⟨(R u16 Z793 16),(R (R Z4036 u8 8) u56 56),Z7371,(R u16 Z793 16)⟩,⟨(R u29 Z1471 29),(R (R (R Z4780 u8 8) u56 56) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R Z5517 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z172,Z3355,(R Z6538 u98 98),Z172⟩,⟨(R u84 Z1037 84),(R Z4176 u56 56),Z7706,(R u84 Z1037 84)⟩,⟨(R Z1655 u80 80),(R Z4926 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),Z5708,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3614,(R Z6754 u98 98),(R u103 Z342 103)⟩,⟨Z1195,Z4388,Z1195,Z1195⟩,⟨Z1927,(R Z5098 u56 56),Z1927,Z1927⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6006,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z534,Z3825,Z7123,Z534⟩,⟨Z1345,Z4603,Z1345,Z1345⟩,⟨(R u109 Z2110 109),(R Z5249 u79 79),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,Z6186,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u62 (R Z3180 u61 61) 62),Z6442,(R u65 Z34 65)⟩,⟨(R Z906 u20 20),Z4075,(R Z7523 u98 98),(R Z906 u20 20)⟩,⟨(R u93 Z1495 93),(R Z4826 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R Z5568 u56 56),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3434,Z6578,Z194⟩,⟨Z1095,(R Z4213 u79 79),(R Z7747 u98 98),Z1095⟩,⟨Z1735,Z4968,Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R Z5739 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3665,(R Z6829 u98 98),(R Z403 u80 80)⟩,⟨(R u84 Z1233 84),Z4452,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z1973 u98 98),Z5139,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u62 Z2754 62),Z6048,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z565,Z3876,Z7207,Z565⟩,⟨Z1375,(R Z4679 u56 56),Z1375,Z1375⟩,⟨(R u108 Z2175 108),(R (R Z5273 u56 56) u79 79),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u49 Z2895 49),Z6228,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3264,Z6472,(R u65 Z69 65)⟩,⟨(R Z958 u20 20),(R Z4107 u56 56),Z7606,(R Z958 u20 20)⟩,⟨(R u93 Z1528 93),(R Z4858 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z5607,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z276,Z3500,Z6616,Z276⟩,⟨Z1127,(R (R Z4237 u56 56) u79 79),Z7803,Z1127⟩,⟨Z1821,(R Z5008 u56 56),Z1821,Z1821⟩,⟨(R u49 Z2577 49),(R Z5813 u56 56),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z475,Z3715,Z6854,Z475⟩,⟨(R u29 Z1255 29),Z4516,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2024 103),(R Z5183 u56 56),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2805,Z6094,Z2805,Z2805⟩⟩,⟨⟨(R u108 Z601 108),(R Z3978 u8 8),Z7259,(R u108 Z601 108)⟩,⟨Z1412,(R Z4739 u8 8),Z1412,Z1412⟩,⟨(R u108 Z2225 108),(R (R Z5309 u56 56) u79 79),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2997 u126 126),Z6272,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,Z6504,(R u65 Z118 65)⟩,⟨(R u84 Z1021 84),Z4146,(R Z7651 u98 98),(R u84 Z1021 84)⟩,⟨(R u93 Z1580 93),Z4906,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2467 108),Z5658,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z296,Z3563,Z6676,Z296⟩,⟨Z1152,Z4332,Z1152,Z1152⟩,⟨Z1854,(R Z5058 u79 79),Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z5968,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z504,Z3765,Z6951,Z504⟩,⟨Z1315,Z4551,Z1315,Z1315⟩,⟨(R u103 Z2062 103),(R Z5224 u79 79),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2829 103),Z6138,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4008 u8 8),Z7342,(R Z718 u80 80)⟩,⟨(R u124 Z1446 124),(R Z4759 u8 8),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2286 108),Z5458,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 Z3034 124),Z6368,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3093 124),Z6414,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4051,Z7375,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4802 u8 8),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),(R Z5528 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z176,Z3373,(R Z6550 u98 98),Z176⟩,⟨(R u84 Z1041 84),(R Z4195 u79 79),Z7725,(R u84 Z1041 84)⟩,⟨Z1659,(R Z4931 u79 79),Z1659,Z1659⟩,⟨(R u113 Z2511 113),(R Z5713 u56 56),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z382,Z3632,Z6766,Z382⟩,⟨Z1199,Z4422,Z1199,Z1199⟩,⟨Z1935,Z5109,Z1935,Z1935⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6014,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z542,Z3850,Z7148,Z542⟩,⟨Z1353,(R Z4608 u56 56),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R Z5257 u79 79),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2882,(R Z6196 u98 98),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3211,Z6449,(R u1 Z38 1)⟩,⟨(R u84 Z921 84),Z4080,Z7542,(R u84 Z921 84)⟩,⟨(R u93 Z1499 93),(R (R Z4834 u8 8) u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R Z5583 u56 56),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,Z6586,(R u65 Z221 65)⟩,⟨Z1105,(R Z4218 u79 79),(R Z7762 u98 98),Z1105⟩,⟨(R Z1786 u39 39),Z4980,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),(R Z5749 u56 56),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3674,Z6834,(R u1 Z408 1)⟩,⟨Z1237,Z4474,Z1237,Z1237⟩,⟨(R u103 Z2004 103),(R Z5144 u56 56),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2770,Z6058,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z570 16),Z3880,(R Z7238 u98 98),(R u16 Z570 16)⟩,⟨Z1384,(R Z4694 u56 56),Z1384,Z1384⟩,⟨Z2203,(R Z5280 u79 79),Z2203,Z2203⟩,⟨(R u113 Z2939 113),Z6242,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u62 Z3280 62),Z6482,(R u1 Z90 1)⟩,⟨(R u84 Z968 84),Z4120,Z7625,(R u84 Z968 84)⟩,⟨(R u93 Z1534 93),(R (R Z4864 u8 8) u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),(R Z5613 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z284,Z3506,Z6626,Z284⟩,⟨Z1134,(R Z4250 u79 79),Z7808,Z1134⟩,⟨Z1828,(R Z5017 u56 56),Z1828,Z1828⟩,⟨(R u49 Z2587 49),(R Z5849 u56 56),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z486,Z3722,Z6860,Z486⟩,⟨(R u29 Z1267 29),Z4520,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2028 103),(R Z5209 u79 79),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6106,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z3983 u8 8) u79 79),Z7269,(R u108 Z611 108)⟩,⟨Z1419,(R Z4744 u8 8),Z1419,Z1419⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z5427 u56 56),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3018,Z6280,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3321,Z6516,(R u65 Z128 65)⟩,⟨(R u84 Z1025 84),Z4152,Z7666,(R u84 Z1025 84)⟩,⟨(R u93 Z1592 93),Z4910,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2485 u80 80),Z5667,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z300,Z3572,Z6684,Z300⟩,⟨Z1160,Z4351,Z1160,Z1160⟩,⟨(R Z1867 u98 98),(R Z5062 u79 79),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2628,Z5980,Z2628,Z2628⟩⟩,⟨⟨Z509,Z3793,Z6984,Z509⟩,⟨Z1322,Z4556,Z1322,Z1322⟩,⟨(R u103 Z2066 103),(R Z5229 u79 79),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u103 Z2833 103),Z6150,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z722,(R Z4013 u8 8),Z7347,Z722⟩,⟨(R u84 Z1450 84),(R (R Z4764 u8 8) u56 56),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2297 45),Z5464,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,Z6380,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 (R u108 Z3097 108) 124),Z6426,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4056 u79 79),Z7386,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1487 93),(R (R Z4809 u8 8) u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5537,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z180,Z3385,(R Z6558 u98 98),Z180⟩,⟨(R u29 Z1051 29),(R Z4202 u79 79),(R Z7736 u98 98),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4952,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z5720,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z389,Z3641,Z6771,Z389⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4428,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1943,Z5116,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6022,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z554,Z3856,(R Z7178 u98 98),Z554⟩,⟨Z1357,Z4655,Z1357,Z1357⟩,⟨Z2145,(R Z5262 u79 79),Z2145,Z2145⟩,⟨Z2886,Z6204,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3237 u61 61),(R Z6454 u98 98),(R u1 Z43 1)⟩,⟨(R u84 Z925 84),Z4095,Z7559,(R u84 Z925 84)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z4844 u8 8),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2359 109),Z5593,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z247,Z3470,Z6594,Z247⟩,⟨Z1114,(R Z4227 u79 79),Z7771,Z1114⟩,⟨(R Z1791 u39 39),Z4992,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),(R Z5770 u56 56),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3691,(R Z6843 u98 98),Z455⟩,⟨Z1241,Z4487,Z1241,Z1241⟩,⟨(R u103 Z2010 103),(R Z5153 u56 56),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2781 u126 126),Z6068,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 Z577 16),Z3884,Z7243,(R u16 Z577 16)⟩,⟨Z1396,Z4708,Z1396,Z1396⟩,⟨(R Z2211 u44 44),(R Z5293 u79 79),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u62 Z2963 62),Z6252,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3298,Z6489,(R u1 Z100 1)⟩,⟨Z979,Z4130,Z7640,Z979⟩,⟨(R u29 Z1556 29),(R Z4884 u8 8),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z5637,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z288,Z3531,Z6658,Z288⟩,⟨Z1140,Z4316,Z7835,Z1140⟩,⟨Z1837,Z5037,Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z5865 u56 56),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z492,Z3737,Z6873,Z492⟩,⟨(R u93 Z1287 93),Z4531,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5213 u79 79),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2818,Z6120,Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z3994 u8 8),Z7286,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z4750 u8 8),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u108 Z2277 108),Z5436,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3023 u60 60),Z6352,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z141,Z3326,Z6528,Z141⟩,⟨(R u84 Z1029 84),Z4163,(R Z7689 u98 98),(R u84 Z1029 84)⟩,⟨(R u16 Z1623 16),Z4915,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2493 49),Z5679,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3582,Z6696,(R (R Z322 u8 8) u39 39)⟩,⟨Z1170,(R Z4356 u56 56),Z1170,Z1170⟩,⟨(R Z1894 u39 39),(R Z5067 u79 79),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z5988,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z518,Z3799,Z7011,Z518⟩,⟨Z1330,Z4571,Z1330,Z1330⟩,⟨Z2072,(R Z5235 u79 79),Z2072,Z2072⟩,⟨Z2869,Z6162,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z778 16),(R Z4023 u8 8),(R Z7357 u98 98),(R u16 Z778 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z4771 u8 8) u79 79),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2302 45),Z5476,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6390,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u108 Z3086 108) 124),Z6398,(R u1 Z5 1)⟩,⟨(R u16 Z787 16),(R Z4031 u8 8),Z7362,(R u16 Z787 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z4777 u8 8) u79 79),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2314 109),(R Z5505 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3351,(R Z6534 u98 98),(R Z165 u20 20)⟩,⟨(R u84 Z1034 84),Z4172,(R Z7696 u98 98),(R u84 Z1034 84)⟩,⟨Z1645,(R Z4923 u79 79),Z1645,Z1645⟩,⟨(R u49 Z2503 49),(R Z5698 u56 56),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z332,Z3594,Z6743,Z332⟩,⟨Z1183,Z4382,Z1183,Z1183⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5091,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z5996,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z530,Z3818,Z7099,Z530⟩,⟨Z1341,Z4596,Z1341,Z1341⟩,⟨Z2083,(R (R Z5243 u56 56) u79 79),Z2083,Z2083⟩,⟨Z2874,Z6180,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3151 93) 109),Z6436,(R u65 Z30 65)⟩,⟨Z901,Z4070,Z7501,Z901⟩,⟨(R u93 Z1492 93),(R Z4817 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z5554,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3427,(R Z6568 u98 98),(R u84 Z186 84)⟩,⟨(R u93 Z1083 93),(R Z4210 u79 79),(R Z7743 u98 98),(R u93 Z1083 93)⟩,⟨Z1729,(R Z4962 u56 56),Z1729,Z1729⟩,⟨(R u113 Z2521 113),(R Z5734 u56 56),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3651,(R Z6819 u98 98),(R Z400 u80 80)⟩,⟨Z1230,Z4444,Z1230,Z1230⟩,⟨Z1966,Z5133,Z1966,Z1966⟩,⟨(R u62 Z2742 62),Z6034,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z562,Z3873,Z7184,Z562⟩,⟨Z1368,Z4675,Z1368,Z1368⟩,⟨(R Z2160 u44 44),(R Z5270 u79 79),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2891,Z6218,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3260,Z6462,(R u65 Z64 65)⟩,⟨Z953,Z4103,Z7583,Z953⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z4853 u8 8),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2382,Z5602,Z2382,Z2382⟩⟩,⟨⟨(R Z268 u8 8),Z3495,Z6608,(R Z268 u8 8)⟩,⟨Z1120,(R Z4234 u79 79),Z7786,Z1120⟩,⟨Z1815,Z5005,Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R Z5798 u56 56),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z469,Z3710,Z6850,Z469⟩,⟨(R u84 Z1246 84),(R Z4500 u56 56),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u103 Z2021 103),(R Z5174 u56 56),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2786 u126 126),Z6084,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z594,(R Z3974 u8 8),(R Z7252 u98 98),Z594⟩,⟨Z1409,(R Z4736 u8 8),Z1409,Z1409⟩,⟨(R u108 Z2220 108),(R Z5302 u79 79),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z2986 124),Z6262,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3309 124),Z6498,(R u65 Z115 65)⟩,⟨(R u84 Z1018 84),Z4138,(R Z7646 u98 98),(R u84 Z1018 84)⟩,⟨(R u29 Z1567 29),(R Z4897 u8 8),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2455 16),Z5654,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z293,Z3547,Z6668,Z293⟩,⟨Z1146,Z4327,Z1146,Z1146⟩,⟨Z1851,(R Z5047 u56 56),Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z5962,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z3759,(R Z6922 u98 98),Z501⟩,⟨Z1307,(R Z4538 u56 56),Z1307,Z1307⟩,⟨(R u103 Z2059 103),(R Z5221 u79 79),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2823 103),(R Z6132 u98 98),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4002 u8 8),Z7326,(R u16 Z682 16)⟩,⟨(R u124 Z1443 124),(R Z4756 u8 8),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2283 108),Z5454,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 Z3030 124),(R Z6362 u98 98),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R u108 Z3090 108) 124),Z6408,(R u1 Z18 1)⟩,⟨(R u16 Z796 16),(R Z4047 u8 8),Z7372,(R u16 Z796 16)⟩,⟨(R u29 Z1473 29),(R (R Z4783 u8 8) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z5521,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3357,(R Z6540 u98 98),(R u84 Z173 84)⟩,⟨(R u84 Z1038 84),Z4187,Z7707,(R u84 Z1038 84)⟩,⟨(R Z1656 u80 80),(R Z4927 u79 79),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2508 113),Z5710,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3615,Z6755,(R u103 Z345 103)⟩,⟨Z1196,(R Z4406 u56 56),Z1196,Z1196⟩,⟨Z1928,Z5103,Z1928,Z1928⟩,⟨(R u124 Z2671 124),Z6008,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z536,Z3830,(R Z7129 u98 98),Z536⟩,⟨Z1347,Z4604,Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R Z5251 u79 79),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2878,Z6188,Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z35,(R u62 (R Z3181 u61 61) 62),Z6444,Z35⟩,⟨(R Z907 u20 20),Z4077,Z7531,(R Z907 u20 20)⟩,⟨(R u93 Z1496 93),(R Z4827 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5573 u56 56),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3452,Z6580,(R u1 Z195 1)⟩,⟨Z1096,(R Z4214 u79 79),(R Z7754 u98 98),Z1096⟩,⟨Z1736,Z4974,Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z5742,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3668,Z6830,(R Z404 u80 80)⟩,⟨(R u84 Z1234 84),(R Z4454 u56 56),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1974,Z5141,Z1974,Z1974⟩,⟨(R Z2757 u56 56),Z6050,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z566 16),Z3877,(R Z7217 u98 98),(R u16 Z566 16)⟩,⟨Z1380,(R Z4680 u56 56),Z1380,Z1380⟩,⟨(R u108 Z2178 108),(R Z5276 u79 79),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2921 113),Z6230,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u62 Z3267 62),Z6474,(R Z87 u98 98)⟩,⟨(R Z959 u20 20),(R Z4108 u56 56),Z7607,(R Z959 u20 20)⟩,⟨(R u93 Z1529 93),(R Z4859 u8 8),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z5608,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z277,Z3501,Z6618,Z277⟩,⟨Z1131,(R (R Z4238 u56 56) u79 79),Z7805,Z1131⟩,⟨Z1822,Z5011,Z1822,Z1822⟩,⟨(R u49 Z2578 49),(R Z5839 u56 56),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z477,Z3716,Z6855,Z477⟩,⟨(R u29 Z1260 29),Z4517,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2025 103),Z5186,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6098,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z605,(R Z3979 u8 8),Z7260,Z605⟩,⟨Z1413,(R Z4740 u8 8),Z1413,Z1413⟩,⟨Z2230,Z5418,Z2230,Z2230⟩,⟨Z2999,Z6274,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3318,Z6510,(R u65 Z125 65)⟩,⟨(R u84 Z1022 84),Z4147,Z7654,(R u84 Z1022 84)⟩,⟨(R u93 Z1581 93),Z4907,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2472 108),(R Z5659 u56 56),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z297,Z3566,Z6678,Z297⟩,⟨Z1154,Z4334,Z1154,Z1154⟩,⟨(R u108 Z1861 108),(R Z5059 u79 79),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2616 113),Z5974,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z506,Z3767,Z6971,Z506⟩,⟨Z1316,Z4552,Z1316,Z1316⟩,⟨(R u103 Z2063 103),(R Z5225 u79 79),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2830 103),Z6140,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4010 u8 8),(R Z7343 u98 98),(R Z719 u80 80)⟩,⟨(R u84 Z1447 84),(R Z4761 u8 8),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5459,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z3035 124),Z6370,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 (R u108 Z3094 108) 124),Z6416,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4052,Z7376,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),(R Z4803 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5532,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3375,(R Z6552 u98 98),(R u84 Z177 84)⟩,⟨Z1042,(R Z4196 u79 79),Z7726,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4932 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z5716,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z383,Z3633,Z6768,Z383⟩,⟨Z1200,Z4423,Z1200,Z1200⟩,⟨Z1936,Z5110,Z1936,Z1936⟩,⟨Z2681,Z6016,Z2681,Z2681⟩⟩,⟨⟨Z546,Z3853,Z7158,Z546⟩,⟨Z1354,Z4619,Z1354,Z1354⟩,⟨(R u109 Z2128 109),(R Z5258 u79 79),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2883,Z6198,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3216,Z6450,(R u1 Z39 1)⟩,⟨(R u84 Z922 84),Z4084,Z7543,(R u84 Z922 84)⟩,⟨Z1500,(R Z4838 u8 8),Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5587,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z226 65),Z3460,Z6588,(R u65 Z226 65)⟩,⟨Z1107,(R Z4219 u79 79),(R Z7766 u98 98),Z1107⟩,⟨(R Z1787 u39 39),Z4986,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),Z5756,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3675,(R Z6839 u98 98),(R u65 Z434 65)⟩,⟨(R u84 Z1238 84),Z4476,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2006 103),Z5147,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2772,(R Z6062 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z571 16),Z3881,Z7239,(R u16 Z571 16)⟩,⟨Z1385,(R Z4695 u56 56),Z1385,Z1385⟩,⟨Z2205,(R (R Z5281 u56 56) u79 79),Z2205,Z2205⟩,⟨Z2942,Z6244,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3295 124),Z6484,(R u1 Z91 1)⟩,⟨(R u84 Z969 84),(R Z4122 u79 79),(R Z7633 u98 98),(R u84 Z969 84)⟩,⟨Z1553,(R Z4871 u8 8),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5618,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z285,Z3527,Z6628,Z285⟩,⟨Z1136,(R Z4251 u79 79),Z7810,Z1136⟩,⟨Z1830,Z5024,Z1830,Z1830⟩,⟨(R u49 Z2588 49),(R Z5853 u56 56),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z488,Z3724,Z6861,Z488⟩,⟨Z1278,Z4526,Z1278,Z1278⟩,⟨(R u103 Z2029 103),(R Z5210 u79 79),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2815,Z6108,Z2815,Z2815⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z3984 u8 8) u79 79),Z7278,(R Z612 u80 80)⟩,⟨Z1425,(R Z4745 u8 8),Z1425,Z1425⟩,⟨(R u108 Z2272 108),Z5432,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3020 u60 60),Z6288,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3323,Z6518,(R u65 Z129 65)⟩,⟨(R u84 Z1026 84),Z4155,Z7680,(R u84 Z1026 84)⟩,⟨(R u93 Z1594 93),Z4911,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),(R Z5668 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z314,Z3575,Z6685,Z314⟩,⟨Z1165,Z4352,Z1165,Z1165⟩,⟨Z1871,(R Z5063 u79 79),Z1871,Z1871⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5982,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z510,Z3794,Z6987,Z510⟩,⟨Z1323,Z4568,Z1323,Z1323⟩,⟨Z2068,(R Z5230 u79 79),Z2068,Z2068⟩,⟨Z2835,Z6154,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z729 16),(R Z4015 u8 8),(R Z7353 u98 98),(R u16 Z729 16)⟩,⟨Z1451,(R Z4767 u8 8),Z1451,Z1451⟩,⟨(R u45 Z2298 45),Z5468,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3051,Z6382,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 (R u108 Z3098 108) 124),Z6428,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4062,Z7387,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1488 93),(R Z4812 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z5538 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3388,(R Z6560 u98 98),(R u84 Z181 84)⟩,⟨(R u93 Z1070 93),(R Z4203 u79 79),(R Z7738 u98 98),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5721 u56 56),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z391,Z3642,Z6773,Z391⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4432,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1945,Z5118,Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6024,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z558,Z3857,Z7179,Z558⟩,⟨Z1358,Z4656,Z1358,Z1358⟩,⟨Z2156,(R Z5263 u79 79),Z2156,Z2156⟩,⟨Z2887,Z6210,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3242,(R Z6456 u98 98),(R u1 Z44 1)⟩,⟨Z926,Z4096,Z7567,Z926⟩,⟨(R u29 Z1505 29),(R (R Z4845 u8 8) u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),(R Z5594 u56 56),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z255,Z3471,Z6596,Z255⟩,⟨Z1116,(R Z4228 u79 79),Z7773,Z1116⟩,⟨(R u103 Z1796 103),Z4997,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),Z5774,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3694,(R Z6845 u98 98),Z459⟩,⟨Z1242,Z4492,Z1242,Z1242⟩,⟨(R u103 Z2011 103),Z5158,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2782 u126 126),Z6070,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z579,Z3885,Z7247,Z579⟩,⟨Z1403,(R Z4718 u56 56),Z1403,Z1403⟩,⟨(R Z2212 u44 44),(R (R Z5294 u56 56) u79 79),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z2965 62),(R Z6254 u98 98),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3299,Z6490,(R u1 Z101 1)⟩,⟨Z980,Z4131,Z7641,Z980⟩,⟨(R u29 Z1557 29),(R (R Z4885 u8 8) u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5639 u56 56),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z289,Z3536,Z6660,Z289⟩,⟨Z1142,Z4320,Z7844,Z1142⟩,⟨(R Z1840 u44 44),(R Z5038 u56 56),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2602 113),Z5954,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z496,Z3738,Z6875,Z496⟩,⟨(R u93 Z1292 93),Z4532,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5215 u79 79),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2819 103),Z6122,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z3996 u8 8),Z7312,(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z4751 u8 8) u79 79),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5438,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R Z3024 u60 60),Z6354,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨Z150,Z3328,Z6529,Z150⟩,⟨(R u84 Z1030 84),Z4164,(R Z7691 u98 98),(R u84 Z1030 84)⟩,⟨Z1624,Z4916,Z1624,Z1624⟩,⟨(R u49 Z2495 49),(R Z5689 u56 56),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3585,Z6700,(R (R Z323 u8 8) u39 39)⟩,⟨Z1172,Z4367,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5068 u79 79),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z5989 u98 98),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z519,Z3800,Z7029,Z519⟩,⟨Z1332,Z4572,Z1332,Z1332⟩,⟨Z2073,(R Z5236 u79 79),Z2073,Z2073⟩,⟨Z2870,Z6164,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z780 16),(R Z4024 u8 8),(R Z7358 u98 98),(R u16 Z780 16)⟩,⟨(R u124 Z1455 124),(R (R Z4772 u8 8) u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2303 45),(R Z5477 u56 56),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3082 124),Z6392,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3087 124),Z6400,(R u1 Z6 1)⟩,⟨(R u16 Z789 16),(R Z4032 u8 8),Z7364,(R u16 Z789 16)⟩,⟨(R u29 Z1469 29),(R (R Z4778 u8 8) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z5510,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3352,(R Z6536 u98 98),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1035 84),(R Z4174 u56 56),Z7697,(R u84 Z1035 84)⟩,⟨(R Z1653 u80 80),(R Z4924 u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2505 49),Z5701,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3596,Z6748,(R u103 Z333 103)⟩,⟨Z1184,Z4384,Z1184,Z1184⟩,⟨Z1924,Z5093,Z1924,Z1924⟩,⟨(R u124 Z2665 124),Z5998,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z531,Z3821,Z7110,Z531⟩,⟨Z1342,Z4599,Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R Z5247 u79 79),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2875,Z6182,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 Z3169 62),Z6438,(R u65 Z31 65)⟩,⟨(R Z904 u20 20),Z4071,Z7504,(R Z904 u20 20)⟩,⟨(R u93 Z1493 93),(R Z4821 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5555 u56 56),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u84 Z187 84),Z3428,Z6570,(R u84 Z187 84)⟩,⟨(R u93 Z1088 93),(R Z4211 u79 79),(R Z7745 u98 98),(R u93 Z1088 93)⟩,⟨Z1733,Z4966,Z1733,Z1733⟩,⟨Z2522,Z5737,Z2522,Z2522⟩⟩,⟨⟨(R Z401 u80 80),Z3652,Z6820,(R Z401 u80 80)⟩,⟨Z1231,Z4447,Z1231,Z1231⟩,⟨(R Z1971 u98 98),(R Z5134 u56 56),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u62 Z2743 62),Z6038,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z563 u79 79),Z3874,Z7186,(R Z563 u79 79)⟩,⟨Z1369,Z4676,Z1369,Z1369⟩,⟨(R Z2162 u44 44),(R Z5271 u79 79),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2892,Z6222,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3261,Z6464,(R u65 Z66 65)⟩,⟨Z954,Z4104,(R Z7589 u98 98),Z954⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z4854 u8 8),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2383 45),Z5603,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3496,Z6610,(R Z270 u8 8)⟩,⟨Z1121,(R Z4235 u79 79),Z7789,Z1121⟩,⟨Z1818,Z5006,Z1818,Z1818⟩,⟨Z2575,(R Z5803 u56 56),Z2575,Z2575⟩⟩,⟨⟨Z471,Z3712,Z6851,Z471⟩,⟨Z1247,Z4511,Z1247,Z1247⟩,⟨(R u103 Z2022 103),Z5178,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,Z6086,Z2787,Z2787⟩⟩,⟨⟨(R u108 Z595 108),(R Z3975 u8 8),(R Z7254 u98 98),(R u108 Z595 108)⟩,⟨Z1410,(R Z4737 u8 8),Z1410,Z1410⟩,⟨(R u108 Z2223 108),(R (R Z5303 u56 56) u79 79),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z2987 124),Z6264,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3310,Z6500,(R u65 Z116 65)⟩,⟨(R u84 Z1019 84),Z4142,(R Z7647 u98 98),(R u84 Z1019 84)⟩,⟨(R u29 Z1568 29),(R (R Z4900 u8 8) u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2456 u44 44),Z5656,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z294,Z3550,Z6672,Z294⟩,⟨Z1147,Z4328,Z1147,Z1147⟩,⟨(R u108 Z1852 108),Z5050,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2613 113),Z5964,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,Z3762,Z6923,Z502⟩,⟨Z1309,(R Z4539 u56 56),Z1309,Z1309⟩,⟨(R u103 Z2060 103),(R Z5222 u79 79),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u103 Z2827 103),Z6134,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z696,(R Z4006 u8 8),Z7331,Z696⟩,⟨(R u84 Z1444 84),(R Z4757 u8 8),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5455,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3031 124),(R Z6364 u98 98),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3091 124),(R Z6410 u98 98),(R u65 Z19 65)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z4048 u8 8),Z7373,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1477 29),(R Z4799 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z5522,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z174,Z3359,(R Z6546 u98 98),Z174⟩,⟨(R u84 Z1039 84),Z4188,Z7711,(R u84 Z1039 84)⟩,⟨(R Z1657 u80 80),(R Z4928 u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2509 113),Z5711,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3619,Z6756,(R Z347 u79 79)⟩,⟨Z1197,(R Z4408 u56 56),Z1197,Z1197⟩,⟨Z1930,Z5104,Z1930,Z1930⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6010,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z537,Z3848,(R Z7132 u98 98),Z537⟩,⟨Z1348,(R Z4606 u56 56),Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R Z5253 u79 79),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2880,Z6192,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u62 (R Z3182 u61 61) 62),Z6445,(R u1 Z36 1)⟩,⟨Z908,Z4078,Z7540,Z908⟩,⟨(R u93 Z1497 93),(R Z4829 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R Z5577 u56 56),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3454,Z6582,(R u1 Z201 1)⟩,⟨Z1101,(R Z4215 u79 79),(R Z7758 u98 98),Z1101⟩,⟨Z1737,(R Z4975 u56 56),Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R Z5743 u56 56),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3671,Z6831,(R Z405 u80 80)⟩,⟨Z1235,Z4470,Z1235,Z1235⟩,⟨(R Z1975 u98 98),Z5142,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2763,Z6054,Z2763,Z2763⟩⟩,⟨⟨Z567,Z3878,(R Z7228 u98 98),Z567⟩,⟨Z1381,Z4691,Z1381,Z1381⟩,⟨(R Z2187 u98 98),(R Z5278 u79 79),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2927 113),Z6232,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z88,(R u62 Z3268 62),Z6476,Z88⟩,⟨(R Z960 u20 20),Z4118,Z7608,(R Z960 u20 20)⟩,⟨(R u93 Z1531 93),(R Z4862 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z5611,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z281,Z3503,Z6620,Z281⟩,⟨Z1132,(R (R Z4239 u56 56) u79 79),Z7806,Z1132⟩,⟨Z1824,Z5012,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R Z5843 u56 56),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z478,Z3718,Z6857,Z478⟩,⟨(R u29 Z1261 29),Z4518,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2026 103),(R Z5189 u56 56),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6100,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u108 Z606 108),(R Z3980 u8 8),Z7262,(R u108 Z606 108)⟩,⟨Z1414,(R Z4741 u8 8),Z1414,Z1414⟩,⟨Z2235,Z5420,Z2235,Z2235⟩,⟨Z3011,Z6276,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,Z6512,(R u65 Z126 65)⟩,⟨(R u84 Z1023 84),Z4148,Z7662,(R u84 Z1023 84)⟩,⟨(R u93 Z1583 93),Z4908,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 Z2473 108),Z5662,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z298,Z3569,Z6680,Z298⟩,⟨Z1155,Z4336,Z1155,Z1155⟩,⟨(R u108 Z1862 108),(R Z5060 u79 79),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2617 113),Z5976,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z507,Z3773,Z6976,Z507⟩,⟨Z1317,Z4553,Z1317,Z1317⟩,⟨(R u103 Z2064 103),(R Z5226 u79 79),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2831,Z6146,Z2831,Z2831⟩⟩,⟨⟨(R Z720 u80 80),(R Z4011 u8 8),Z7344,(R Z720 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4762 u8 8),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z5460 u56 56),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3037,Z6372,Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 (R u108 Z3095 108) 124),Z6418,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4054 u79 79),Z7383,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1485 93),(R Z4804 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5533,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z178,Z3378,(R Z6554 u98 98),Z178⟩,⟨(R u29 Z1044 29),(R Z4198 u79 79),(R Z7733 u98 98),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4933 u56 56) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z5718,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z385,Z3635,(R Z6769 u98 98),Z385⟩,⟨Z1201,Z4426,Z1201,Z1201⟩,⟨Z1937,(R Z5111 u56 56),Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6018,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z547,Z3854,Z7165,Z547⟩,⟨Z1355,Z4620,Z1355,Z1355⟩,⟨Z2133,(R Z5259 u79 79),Z2133,Z2133⟩,⟨Z2884,Z6200,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3234 u61 61),Z6452,(R u1 Z41 1)⟩,⟨(R u84 Z923 84),Z4087,Z7544,(R u84 Z923 84)⟩,⟨(R u29 Z1501 29),(R Z4839 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z5591,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,Z6590,(R u65 Z232 65)⟩,⟨Z1108,(R Z4220 u79 79),(R Z7768 u98 98),Z1108⟩,⟨(R Z1788 u39 39),(R Z4987 u56 56),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R Z5757 u56 56),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3677,(R Z6840 u98 98),(R u65 Z441 65)⟩,⟨(R u84 Z1239 84),Z4478,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2008 103),Z5148,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2773,Z6065,Z2773,Z2773⟩⟩,⟨⟨Z573,Z3882,Z7240,Z573⟩,⟨Z1386,(R Z4696 u56 56),Z1386,Z1386⟩,⟨Z2209,(R Z5284 u79 79),Z2209,Z2209⟩,⟨Z2946,Z6246,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3296 124),Z6486,(R u1 Z92 1)⟩,⟨(R u84 Z970 84),(R Z4123 u79 79),Z7635,(R u84 Z970 84)⟩,⟨(R u29 Z1554 29),(R (R Z4872 u8 8) u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R Z5621 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z286,Z3528,Z6654,Z286⟩,⟨Z1137,(R Z4252 u79 79),Z7811,Z1137⟩,⟨Z1831,(R Z5025 u56 56),Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z5856,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z489,Z3733,Z6862,Z489⟩,⟨(R u93 Z1281 93),Z4527,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,(R Z5211 u79 79),Z2030,Z2030⟩,⟨(R u103 Z2816 103),Z6114,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z618,(R Z3990 u8 8),Z7284,Z618⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4746 u8 8),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5433,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R Z3021 u60 60),Z6292,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3324,Z6520,(R u65 Z130 65)⟩,⟨(R u84 Z1027 84),Z4156,Z7681,(R u84 Z1027 84)⟩,⟨(R Z1604 u79 79),Z4912,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2491 49),Z5674,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z317,Z3578,Z6688,Z317⟩,⟨Z1167,(R Z4354 u56 56),Z1167,Z1167⟩,⟨(R u45 Z1879 45),(R Z5064 u79 79),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5984,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z511,Z3795,Z6991,Z511⟩,⟨Z1327,Z4569,Z1327,Z1327⟩,⟨Z2070,(R (R Z5231 u56 56) u79 79),Z2070,Z2070⟩,⟨Z2867,Z6156,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z732 16),(R Z4016 u8 8),(R Z7354 u98 98),(R u16 Z732 16)⟩,⟨(R u124 Z1452 124),(R (R Z4769 u8 8) u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),(R Z5469 u56 56),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3079 124),Z6384,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3100 124),Z6430,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4063,Z7390,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1489 93),(R Z4813 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5541,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3390,(R Z6562 u98 98),(R u84 Z183 84)⟩,⟨(R u93 Z1076 93),(R Z4204 u79 79),(R Z7739 u98 98),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4955,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z5724,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z392,Z3645,Z6774,Z392⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z4435,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1946,Z5122,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6026,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z559 u79 79),Z3861,Z7180,(R Z559 u79 79)⟩,⟨Z1359,(R Z4658 u56 56),Z1359,Z1359⟩,⟨(R Z2157 u44 44),(R (R Z5264 u56 56) u79 79),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2888,Z6212,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3246,Z6458,(R u1 Z45 1)⟩,⟨Z927,Z4099,Z7570,Z927⟩,⟨(R u29 Z1506 29),(R Z4849 u8 8),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z5598,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z264,Z3488,Z6598,Z264⟩,⟨Z1117,(R Z4230 u79 79),Z7774,Z1117⟩,⟨(R u103 Z1797 103),(R Z4998 u56 56),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2552 113),(R Z5779 u56 56),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z462,Z3696,(R Z6846 u98 98),Z462⟩,⟨Z1243,Z4495,Z1243,Z1243⟩,⟨(R u103 Z2013 103),Z5160,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2783,Z6078,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z582 16),Z3886,(R Z7248 u98 98),(R u16 Z582 16)⟩,⟨Z1406,(R Z4720 u56 56),Z1406,Z1406⟩,⟨(R u108 Z2217 108),(R Z5297 u79 79),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2970 u60 60),(R Z6256 u98 98),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3300,Z6492,(R u1 Z102 1)⟩,⟨Z988,Z4132,Z7642,Z988⟩,⟨(R u29 Z1564 29),(R Z4889 u8 8),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R Z5643 u56 56),Z2435,Z2435⟩⟩,⟨⟨Z290,Z3540,Z6662,Z290⟩,⟨Z1143,Z4322,Z7846,Z1143⟩,⟨(R Z1842 u44 44),Z5041,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2603 113),Z5956,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z497,Z3739,Z6876,Z497⟩,⟨(R u93 Z1293 93),Z4534,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5216 u79 79),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2820,Z6126,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z3998 u8 8),(R Z7322 u98 98),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,(R Z4753 u8 8),Z1440,Z1440⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z5439 u56 56),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3026 124),Z6356,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3333,Z6530,(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1031 84),Z4167,(R Z7692 u98 98),(R u84 Z1031 84)⟩,⟨(R u16 Z1625 16),(R Z4917 u56 56),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2496 49),Z5692,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3586,Z6706,(R (R Z325 u8 8) u39 39)⟩,⟨Z1174,Z4368,Z1174,Z1174⟩,⟨(R u109 Z1905 109),(R (R Z5069 u56 56) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2659 124),(R Z5990 u98 98),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z522,Z3811,(R Z7043 u98 98),Z522⟩,⟨Z1333,(R Z4576 u56 56),Z1333,Z1333⟩,⟨Z2075,(R Z5237 u79 79),Z2075,Z2075⟩,⟨Z2871,Z6168,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z781 16),(R Z4027 u8 8),(R Z7359 u98 98),(R u16 Z781 16)⟩,⟨(R u84 Z1456 84),(R (R Z4773 u8 8) u79 79),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2306 45),(R Z5490 u56 56),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3083 124),Z6394,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41614 ok41614)
