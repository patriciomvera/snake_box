import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s31528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 57349) (lf 57349)) (node (lf 119309428007049) (lf 6420178592157042720796) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466523) (lf 1153006726154289164) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 140753327095916) (lf 14832804045) (lf 14832804045))) (node (node (lf 1188963496839159814) (lf 3506491) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 126456052375686) (lf 94568603549726) (lf 126456052375686) (lf 126456052375686)) (node (lf 1630279) (lf 1098968479434702884) (lf 1630279) (lf 1630279)) (lf 15638257831)) (node (node (lf 10671497359) (lf 3457393) (lf 10671497359) (lf 10671497359)) (node (lf 8781442908838841073806) (lf 1753174) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 78074720927756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856946225)) (node (node (lf 117108525670547) (lf 6715425569931664982032) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 105565330604086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 96767089967126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781943))) (node (node (node (lf 1409359877) (lf 3277079) (lf 1409359877) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 131951865233436) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864795044384964764) (lf 10403086356) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 12987084341976316444752) (lf 8707745998485074772004) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 100066161770526) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638077639) (lf 972874286937866288) (lf 15638077639) (lf 15638077639)) (lf 1908967)) (node (node (lf 44533509398543) (lf 83572547584016) (lf 44533509398543) (lf 44533509398543)) (node (lf 11216124835161333661712) (lf 7896026213243641315372) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843418129) (lf 7305649320498383061004) (lf 62127843418129) (lf 62127843418129)) (lf 132507192107241)) (node (node (lf 7822230220957885309060) (lf 116557896908816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669479) (lf 8855401031261475225664) (lf 135802102669479) (lf 135802102669479)) (node (lf 972895731106496662) (lf 9076536757075279380502) (lf 972895731106496662) (lf 972895731106496662)) (lf 17248985273))) (node (node (node (lf 11074183301) (lf 3195173) (lf 11074183301) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 7822230220953321111580) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564847) (lf 936833944711200790) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 9445795912016963928112) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 3424599) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304812884133) (lf 98967589650476) (lf 130304812884133) (lf 130304812884133)) (node (lf 972891882010476680) (lf 1153029267149291588) (lf 972891882010476680) (lf 972891882010476680)) (lf 13429734148749316948012)) (node (node (lf 114910844559497) (lf 85771570872336) (lf 114910844559497) (lf 114910844559497)) (node (lf 1080969475564863632) (lf 98967723868206) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353741) (lf 129751902421006) (lf 132506252353741) (lf 132506252353741)) (lf 9445818464107209818288)) (node (node (lf 118207768879239) (lf 123155503644696) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 698136016694919176) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384921) (lf 114360350015526) (lf 14564384921) (lf 14564384921)) (lf 17249001711))) (node (node (node (lf 10134560903) (lf 3178801) (lf 10134560903) (lf 10134560903)) (node (lf 125356406571173) (lf 117658213859356) (lf 125356406571173) (lf 125356406571173)) (node (lf 1153027620096901296) (lf 15838961772) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16443547813)) (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 117659958689846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 1108016360619688046) (lf 59928820162573) (lf 59928820162573)) (lf 13503521126143666995246)) (node (node (lf 7748434236364146507923) (lf 131951059927056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 100067638165556) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 108861583835156) (lf 64327403610133) (lf 64327403610133)) (lf 16443547861)) (node (node (lf 48929945346069) (lf 100065759117336) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 698136016963354636) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 140749837434936) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195139)))) (node (node (node (node (lf 155655) (lf 3195149) (lf 155655) (lf 155655)) (node (lf 7969822186296669536392) (lf 7526983236581629083676) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575925) (lf 738675560569667598) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 140753863966836) (lf 6510338079) (lf 6510338079))) (node (node (lf 10268778631) (lf 3408193) (lf 10268778631) (lf 10268778631)) (node (lf 11745468587) (lf 7822203200455068467230) (lf 11745468587) (lf 11745468587)) (node (lf 1468229559387742214) (lf 882796796832153638) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16577781927)) (node (node (lf 11745222795) (lf 3228021) (lf 11745222795) (lf 11745222795)) (node (lf 1450033) (lf 7822203208151649861676) (lf 1450033) (lf 1450033)) (node (lf 14027382927) (lf 6051207673089068548108) (lf 14027382927) (lf 14027382927)) (lf 70926084202545)) (node (node (lf 117108525703317) (lf 7084369458605781860368) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772698647) (lf 116560447045686) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 118757322850326) (lf 65426915254343) (lf 65426915254343)) (lf 17249001717))) (node (node (node (lf 2483134469) (lf 3391773) (lf 2483134469) (lf 2483134469)) (node (lf 103914386137229) (lf 6715389547731715719196) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 828747553519894548) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 9445615761434799013924) (lf 876645) (lf 876645))) (node (node (lf 42333143965709) (lf 3293511) (lf 42333143965709) (lf 42333143965709)) (node (lf 90671650296583557193433100) (lf 8855301933377975222302) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15637995657) (lf 891813891691561016) (lf 15637995657) (lf 15637995657)) (lf 1925227)) (node (node (lf 44533509398537) (lf 7084234350616960499728) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751783057) (lf 7822284272944942678060) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513271052884082704) (lf 9445471633052583362572) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 132507192074417)) (node (node (lf 47832447000599) (lf 5829873772398985314328) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 8855392030659290234956) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 107763145932836) (lf 53332287348821) (lf 53332287348821)) (lf 17248887001))) (node (node (node (lf 1105927) (lf 3162407) (lf 1105927) (lf 1105927)) (node (lf 104464276209814) (lf 100066027552796) (lf 104464276209814) (lf 104464276209814)) (node (lf 11806208975238779568176) (lf 1153003976569872406) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 9445795924111591833670) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479126669) (lf 3277145) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 131952938975276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874766004360) (lf 1071965573368102982) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 130307900154029)) (node (node (lf 936845489248256140) (lf 6641539514444890226704) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16308936883) (lf 7527136368864564609070) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 6125057700878335901710) (lf 5839167571) (lf 5839167571)) (lf 111830139851395719213236274)) (node (node (lf 100615985488007) (lf 6641602569237720039448) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405158271937331224) (lf 738675560167014408) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14564368537) (lf 108863462883376) (lf 14564368537) (lf 14564368537)) (lf 17181819070))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 1459221259950268420) (lf 16509788278) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 7449944167)) (node (node (lf 25840603750411) (lf 3178857) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221931) (lf 117660629778496) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 78074452492296) (lf 112713566560397) (lf 112713566560397)) (lf 16175194343)) (node (node (lf 46731190509587) (lf 7084324422609508073488) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 8855301945472603127860) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 140747421515796) (lf 119311307530437) (lf 119311307530437)) (lf 2023543)) (node (node (lf 31337759285257) (lf 8265006119719660945432) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007677) (lf 738675560435449868) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 127556637229126) (lf 1728715) (lf 1728715)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 1138821) (lf 1138821)) (node (lf 237595) (lf 86871887822876) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 882790748645785614) (lf 4094074909) (lf 4094074909)) (node (lf 70925010313305) (lf 7969741127546529169444) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 10268844169) (lf 3522881) (lf 10268844169) (lf 10268844169)) (node (lf 15772016811) (lf 7084360459103108497438) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 1044926383417786406) (lf 14430036103) (lf 14430036103)) (lf 1621357445551800420)) (node (node (lf 11745353871) (lf 3309943) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622097) (lf 7084360466799689891884) (lf 35737416622097) (lf 35737416622097)) (node (lf 130855844004038) (lf 118756651761676) (lf 130855844004038) (lf 130855844004038)) (lf 70926084186161)) (node (node (lf 99516339626117) (lf 100065222246416) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 7896125303430559924288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 134150485868566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249001705))) (node (node (node (lf 4630814725) (lf 3522845) (lf 4630814725) (lf 4630814725)) (node (lf 990895282651873428) (lf 8855211860285916020764) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575607) (lf 972862741596012564) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 8781695104366632828964) (lf 1892581) (lf 1892581))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 112160789856286) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143173) (lf 1153022670079524920) (lf 15638143173) (lf 15638143173)) (lf 15906726059)) (node (node (lf 79724190736521) (lf 83572547584016) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607917) (lf 7822338316140471222316) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948557) (lf 90169483231246) (lf 16174948557) (lf 16174948557)) (lf 132507057856689)) (node (node (lf 84023517546404981246148614) (lf 7084261376612771282968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 131955086458956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346977364) (lf 127554355527716) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 1153056760913527000))) (node (node (node (lf 4764803079) (lf 3326247) (lf 4764803079) (lf 4764803079)) (node (lf 55528894341157) (lf 105563585773596) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664571351088) (lf 11812429872) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 15906709733)) (node (node (lf 112711552835717) (lf 3490139) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 131953073193006) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 972891879123910736) (lf 1925323) (lf 1925323)) (lf 130307497500845)) (node (node (lf 1543675923) (lf 8855148803294062952464) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 112161863598126) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 7969732108252646506510) (lf 16309215443) (lf 16309215443)) (lf 16577880243)) (node (node (lf 7895918115861830975622) (lf 94568200896536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 891797947497889800) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 129754184122416) (lf 761939) (lf 761939)) (lf 2105585))) (node (node (node (lf 13356032135) (lf 3522871) (lf 13356032135) (lf 13356032135)) (node (lf 1324114369164140550) (lf 6420241643651337650206) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 13758931077) (lf 792723704772952100) (lf 13758931077) (lf 13758931077)) (lf 7449927751)) (node (node (lf 9961448981879765196806) (lf 3309929) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 105015240155279) (lf 117661435084876) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 96766150443016) (lf 130306155323533) (lf 130306155323533)) (lf 1958123)) (node (node (lf 29139004465157) (lf 94567664025616) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025301) (lf 8855355988668131672116) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 7969732111551181389844) (lf 119311307415701) (lf 119311307415701)) (lf 1684411688424226870)) (node (node (lf 10330573028832560988180) (lf 8855355973274968883224) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564861) (lf 882790748511567884) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 130855843250256) (lf 1810525) (lf 1810525)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 3178773) (lf 1204363) (lf 1204363)) (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 1044920335231418382) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 8560118002699601379364) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 8855247890182446678046) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564253893) (lf 1153012774474874918) (lf 14564253893) (lf 14564253893)) (lf 197919610052710)) (node (node (lf 26939175854093) (lf 3416479) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446957) (lf 8855247897879028072492) (lf 62126769446957) (lf 62126769446957)) (node (lf 130855441318030) (lf 140746884644876) (lf 130855441318030) (lf 130855441318030)) (lf 70926083956785)) (node (node (lf 7822122132367603810436) (lf 105562780467216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 8265096213702441074752) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 6789140491931134230550) (lf 135804250415303) (lf 135804250415303)) (lf 16577798329))) (node (node (node (lf 13221568645) (lf 3473695) (lf 13221568645) (lf 13221568645)) (node (lf 34636696838159) (lf 7822203199355556839452) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292335) (lf 747682760361295894) (lf 12819292335) (lf 12819292335)) (node (lf 133056612319460) (lf 8707655927592038826022) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112709673787531) (lf 3244369) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 8855401012569777553438) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335753) (lf 1044942876092203076) (lf 14564335753) (lf 14564335753)) (lf 59930564993069)) (node (node (lf 114910844559503) (lf 6420169578360718196752) (lf 114910844559503) (lf 114910844559503)) (node (lf 1080969475564880044) (lf 116559775957036) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712273) (lf 108861181181966) (lf 1712273) (lf 1712273)) (lf 141303419117745)) (node (node (lf 87421443301511) (lf 100065759117336) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 85221547401228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384981) (lf 135250937036836) (lf 14564384981) (lf 14564384981)) (lf 1153056760108089528))) (node (node (node (lf 2617434119) (lf 3506477) (lf 2617434119) (lf 2617434119)) (node (lf 99517413499013) (lf 112160655638556) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 13288824902) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16443613413)) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 116560312827956) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 1153035864219058256) (lf 42336231399437) (lf 42336231399437)) (lf 1080994218401956012)) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 8855401021365870575662) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369477) (lf 6051207677487115059220) (lf 48933972369477) (lf 48933972369477)) (lf 1675403390463148084)) (node (node (lf 7896026205551422750854) (lf 7527082313574408159256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 1071941932593037320) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007711) (lf 108863999754296) (lf 1007711) (lf 1007711)) (lf 17248952545))) (node (node (node (lf 9739988966106397196292) (lf 3359035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338427527) (lf 7527046288075924013086) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377247941) (lf 972867689868099620) (lf 125908377247941) (lf 125908377247941)) (lf 6912794663)) (node (node (lf 87420906365063) (lf 3162479) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 131955623329876) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 135249057988616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023)) (node (node (lf 86321931657363) (lf 7822203192758487072784) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 8855401024664405458996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 9076536755975767752724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023655)) (node (node (lf 101715094462601) (lf 117657945423896) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 1044920335097200652) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 140751984918616) (lf 6241820749) (lf 6241820749)) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 90117) (lf 90117)) (node (lf 828746454143238280) (lf 6641539521041959993372) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 698139315632504846) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 135255903092846) (lf 14832803997) (lf 14832803997))) (node (node (lf 1188963496839159812) (lf 3522875) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1035927981531652230) (lf 6715398556030482104350) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179227241136199) (lf 1107975678689460260) (lf 179227241136199) (lf 179227241136199)) (lf 16040911047)) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651726) (lf 1835104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 6051171644292049518604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856913489)) (node (node (lf 117110136283283) (lf 7084360451406527102992) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 7822338321638029361206) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 101165136543766) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577650871))) (node (node (node (lf 2483101701) (lf 3424537) (lf 2483101701) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 1277980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 738675560972320788) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 8781532974780047196196) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 7527136360068471586846) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027382921) (lf 1044931880975925296) (lf 14027382921) (lf 14027382921)) (lf 16175145189)) (node (node (lf 26939175837705) (lf 6346364587667236257808) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751783085) (lf 8855256905078282829868) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192721) (lf 7969732107153134878732) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107217)) (node (node (lf 1237015) (lf 8855401004873196158992) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 117660629778496) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068054) (lf 91270471270436) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16443580633))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 105014031999119) (lf 8855247889082935050268) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564831) (lf 1044920335768289302) (lf 1564831) (lf 1564831)) (node (lf 7047258149) (lf 7969930289725995352120) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 3490135) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476048404616) (lf 936857584546742342) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 13429734148748914294828)) (node (node (lf 792713258540826760) (lf 86871082516496) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691421747) (lf 7084369475098456277038) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579089) (lf 130851414065166) (lf 132505178579089) (lf 132505178579089)) (lf 9445818464106941382832)) (node (node (lf 118209782161559) (lf 131951596797976) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 698139315229851656) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384921) (lf 135251071254566) (lf 14564384921) (lf 14564384921)) (lf 17181884654))) (node (node (node (lf 11208302727) (lf 3211569) (lf 11208302727) (lf 11208302727)) (node (lf 125355869642884) (lf 131951865233436) (lf 125355869642884) (lf 125355869642884)) (node (lf 1613893) (lf 15973179502) (lf 1613893) (lf 1613893)) (lf 15369543845)) (node (node (lf 25839664226315) (lf 3162467) (lf 25839664226315) (lf 25839664226315)) (node (lf 91277957943850287122169870) (lf 1490998) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 1153052356893474926) (lf 59928551661581) (lf 59928551661581)) (lf 16175194347)) (node (node (lf 1220629) (lf 1179664) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 7527136372163099492404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 118757188632596) (lf 64327135043605) (lf 64327135043605)) (lf 16443547829)) (node (node (lf 31337759301641) (lf 7527136356769936703512) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 698139315498287116) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 135253084520516) (lf 1810643) (lf 1810643)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 3244301) (lf 155659) (lf 155659)) (node (lf 972878684850667656) (lf 7822131141761518780444) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575917) (lf 747682759824424974) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 140753998184566) (lf 6376054815) (lf 6376054815))) (node (node (lf 84122371432581) (lf 3440961) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 8855220868584682405918) (lf 11611234443) (lf 11611234443)) (node (lf 1468229559387742214) (lf 891803996086911014) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 15503777959)) (node (node (lf 96217938911367) (lf 3277173) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622125) (lf 8855220876281263800364) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730767) (lf 90169349013516) (lf 16040730767) (lf 16040730767)) (lf 62129856716849)) (node (node (lf 99516071190661) (lf 7527091316375616405520) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 127553416003606) (lf 48934106488855) (lf 48934106488855)) (lf 16577896681))) (node (node (node (lf 4630618117) (lf 3440925) (lf 4630618117) (lf 4630618117)) (node (lf 121506572181645) (lf 7527046286976412385308) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 882790749048438804) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 8560181053094384680996) (lf 942181) (lf 942181))) (node (node (lf 42334217707533) (lf 3342663) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 105563719991326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564335813) (lf 936849887965347896) (lf 14564335813) (lf 14564335813)) (lf 7449976939)) (node (node (lf 10035389073414974177288) (lf 7526956208386795044880) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 132504104607919) (lf 7896071249239915102252) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756624) (lf 9445705820233207054348) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 141303419363505)) (node (node (lf 30238650327059) (lf 85772107743256) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642742935) (lf 116561923440716) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603545) (lf 108862657576996) (lf 48934106603545) (lf 48934106603545)) (lf 17248886969))) (node (node (node (lf 1006706695) (lf 3211559) (lf 1006706695) (lf 1006706695)) (node (lf 104464276209806) (lf 7822284264148849655836) (lf 104464276209806) (lf 104464276209806)) (node (lf 11806492703664705601592) (lf 11007123492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 9445795929609149972560) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552868493) (lf 3293529) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 1409068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679563) (lf 1098987171132375110) (lf 1679563) (lf 1679563)) (lf 132507057823949)) (node (node (lf 936845489248256136) (lf 7084261372214724771856) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282388627) (lf 7896071250339426730030) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 6789140487533087719438) (lf 14430150867) (lf 14430150867)) (lf 16577896691)) (node (node (lf 118208171532423) (lf 6715389545532692463640) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405158271937314840) (lf 747682759421771784) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1843417) (lf 114361021104176) (lf 1843417) (lf 1843417)) (lf 16510730430))) (node (node (node (lf 13355835527) (lf 3408183) (lf 13355835527) (lf 13355835527)) (node (lf 56628540203047) (lf 112160789856286) (lf 56628540203047) (lf 56628540203047)) (node (lf 1459221260487139332) (lf 17181139072) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 7986815079)) (node (node (lf 81604190059559036492267526) (lf 3211625) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 123158187999296) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 81372987424776) (lf 121510062301381) (lf 121510062301381)) (lf 1974511)) (node (node (lf 29139004497941) (lf 7527046280379342618640) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 6125057704176870785044) (lf 134704470319301) (lf 134704470319301)) (lf 1684411689229664342)) (node (node (lf 48929945329673) (lf 8855301930079440338968) (lf 48929945329673) (lf 48929945329673)) (node (lf 516147) (lf 747682759690207244) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 135253218738246) (lf 1728667) (lf 1728667)) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 1204357) (lf 1204357)) (node (lf 253979) (lf 94568469331996) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 891797947900542990) (lf 4094009373) (lf 4094009373)) (node (lf 70925010313297) (lf 7305703376888051138596) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 684626317392527492) (lf 3547567) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053937981860438154) (lf 7527082316872943042590) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15503909063) (lf 1071947981182058534) (lf 15503909063) (lf 15503909063)) (lf 1621357445551800420)) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62126769446959) (lf 7527082324569524437036) (lf 62126769446959) (lf 62126769446959)) (node (lf 114362766901390) (lf 129751768203276) (lf 114362766901390) (lf 114362766901390)) (lf 70926084153425)) (node (node (lf 117108525670533) (lf 7527136352371890192400) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 8855355995265201438784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 135249997512726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17249001689))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9463472261) (lf 9463472261)) (node (lf 990895282651873420) (lf 94568469331996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 1071941933398343700) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 9076843009546522525732) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 7896161313535881281566) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564237449) (lf 891820488761327684) (lf 14564237449) (lf 14564237449)) (lf 16040943787)) (node (node (lf 97316511015053) (lf 5829873768000938803216) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030833297) (lf 112161729380396) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432081) (lf 91268994875406) (lf 14027432081) (lf 14027432081)) (lf 141303419347121)) (node (node (lf 87421443301523) (lf 8855148807692109463576) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 117661971955796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549287205854937112) (lf 129753378816036) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 1153056760913526968))) (node (node (node (lf 1543626759) (lf 3375405) (lf 1543626759) (lf 1543626759)) (node (lf 1315106069726666756) (lf 7822338307344378200092) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 106115557171377) (lf 11812167728) (lf 106115557171377) (lf 106115557171377)) (lf 16443580645)) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189316623) (lf 1425454) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 1044949473161969744) (lf 1663115) (lf 1663115)) (lf 1080994218402152652)) (node (node (lf 82814444134824463330082835) (lf 86871082516496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579237) (lf 7896161322331974303790) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 8560027918612425900046) (lf 14430134419) (lf 14430134419)) (lf 16309182643)) (node (node (lf 7896026205551489900690) (lf 7084333434206809341976) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 936833943771676680) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 134152230699056) (lf 1007709) (lf 1007709)) (lf 2105569))) (node (node (node (lf 7305658333200028598407) (lf 3178809) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144912193109417990) (lf 6641602572536254922782) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369674949) (lf 828752501791981604) (lf 15369674949) (lf 15369674949)) (lf 7449927719)) (node (node (lf 87420906365067) (lf 3342697) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458762415) (lf 131955086458956) (lf 131404458762415) (lf 131404458762415)) (node (lf 121509793800333) (lf 101164197019656) (lf 121509793800333) (lf 121509793800333)) (lf 16040943791)) (node (node (lf 46731190509573) (lf 6715398548333900709904) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996881045) (lf 112162266251316) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 8560027921910960783380) (lf 134705007206597) (lf 134705007206597)) (lf 2023667)) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 891797947766325260) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 135253889826896) (lf 6510321749) (lf 6510321749)) (lf 3482023)))) (node (node (node (node (lf 80273610948740) (lf 3195157) (lf 80273610948740) (lf 80273610948740)) (node (lf 1269907) (lf 112160655638556) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 1071941932995690510) (lf 12685058221) (lf 12685058221)) (node (lf 12987084341976450695256) (lf 9076626836764408348708) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11476770955) (lf 3260741) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 98966650126366) (lf 59926403964965) (lf 59926403964965)) (node (lf 15637995717) (lf 882802294390292528) (lf 15637995717) (lf 15637995717)) (lf 197919610052708)) (node (node (lf 44531361898509) (lf 3383707) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695672337) (lf 98967589650476) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 6125057699778824273932) (lf 1712209) (lf 1712209)) (lf 111225898279995991999184944)) (node (node (lf 7822230220957885309074) (lf 8855355968876922372112) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957911) (lf 8855392024062220468288) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 7231862349700968775702) (lf 119311441649815) (lf 119311441649815)) (lf 16577667257))) (node (node (node (lf 10000375941) (lf 3490079) (lf 10000375941) (lf 10000375941)) (node (lf 52228882882575) (lf 8855220867485170778140) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292319) (lf 792718756635082774) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 8707691961886615994416) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 3293521) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577765) (lf 117658348077086) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077577) (lf 1071964473856475204) (lf 15638077577) (lf 15638077577)) (lf 62129722662957)) (node (node (lf 97316510998665) (lf 6641530507245635469328) (lf 97316510998665) (lf 97316510998665)) (node (lf 1080961229026328720) (lf 8855401020266358947884) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948497) (lf 114358739402766) (lf 16174948497) (lf 16174948497)) (lf 9445818464107210014928)) (node (node (lf 100615985504407) (lf 112160387203096) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 96767426125872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 140748495257636) (lf 14564384981) (lf 14564384981)) (lf 1153055660596461752))) (node (node (node (lf 4764917767) (lf 3522861) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 8855392004271011168284) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 13959913552) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906676933)) (node (node (lf 7527046286980976582794) (lf 3473761) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34637770711055) (lf 131953475846196) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140421) (lf 1071975468972752984) (lf 51132727140421) (lf 51132727140421)) (lf 1067481769849749676)) (node (node (lf 12013723795) (lf 112159850332176) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 90169885884436) (lf 48933972369429) (lf 48933972369429)) (lf 1675403389523623988)) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 1098963530357309448) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 114361557975096) (lf 778267) (lf 778267)) (lf 17248952513))) (node (node (node (lf 9739988966106397196292) (lf 3391803) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100067236438150) (lf 7822194193255813709854) (lf 100067236438150) (lf 100067236438150)) (node (lf 117111747289221) (lf 972867687720615972) (lf 117111747289221) (lf 117111747289221)) (lf 16040927463)) (node (node (lf 96216999387271) (lf 3244399) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 1736788) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 140746616209416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040911023)) (node (node (lf 99516071190675) (lf 7895990169053459496976) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 117659824472116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 8707655917696434176020) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023639)) (node (node (lf 119307280507017) (lf 131951596797976) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 1071941932861472780) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 135255500439656) (lf 6241820701) (lf 6241820701)) (lf 3178761))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 155653) (lf 155653)) (node (lf 972861642219094152) (lf 6715326497336932417564) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855787295240175770) (lf 698140415144149006) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832738461) (lf 140753461313646) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 7084333437505344225310) (lf 1400875) (lf 1400875)) (node (lf 179226167271430) (lf 1153011674963247140) (lf 179226167271430) (lf 179226167271430)) (lf 16040911015)) (node (node (lf 96217938911371) (lf 3539315) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 1966192) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415751) (lf 81373255860236) (lf 14027415751) (lf 14027415751)) (lf 62129856913457)) (node (node (lf 86321931657349) (lf 8855247882485865283600) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796967) (lf 8855355989767643299894) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 108861718052886) (lf 1761367) (lf 1761367)) (lf 16577880247))) (node (node (node (lf 4630585349) (lf 3490073) (lf 4630585349) (lf 4630585349)) (node (lf 10478164998020038606868) (lf 6420241642551826022428) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 747682760227078164) (lf 4362592311) (lf 4362592311)) (node (lf 140752589619408) (lf 9002893903664964468772) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 24740957888523) (lf 3227975) (lf 24740957888523) (lf 24740957888523)) (node (lf 59927477723173) (lf 7822284265248361283614) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638143175) (lf 1071953478740197424) (lf 15638143175) (lf 15638143175)) (lf 1908965)) (node (node (lf 44531361882121) (lf 6641512492847125954576) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524526737) (lf 100067101294636) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513271053890756684) (lf 8560027917512914272268) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 132507192107185)) (node (node (lf 30238650343447) (lf 117657408552976) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 8855446067257749012544) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270018969750) (lf 96768029491236) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16443580601))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (node (lf 855771350710796430) (lf 98966515908636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1071941933532561430) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 9445705844422462865464) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787525) (lf 3539287) (lf 112709673787525) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 116559775957036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874094915720) (lf 972886381565771846) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 132507057873101)) (node (node (lf 936828446616682632) (lf 6346391609265000529936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282405043) (lf 8855256906177794457646) (lf 12282405043) (lf 12282405043)) (node (lf 16174948497) (lf 135249460641806) (lf 16174948497) (lf 16174948497)) (lf 7986913395)) (node (node (lf 100615985488019) (lf 1245208) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542169) (lf 698140414741495816) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777877) (lf 140748629475366) (lf 1777877) (lf 1777877)) (lf 140753999085758))) (node (node (node (lf 13355786375) (lf 3244337) (lf 13355786375) (lf 13355786375)) (node (lf 125356406513796) (lf 94568603549726) (lf 125356406513796) (lf 125356406513796)) (node (lf 1459221260487196741) (lf 16509747227) (lf 1459221260487196741) (lf 1459221260487196741)) (lf 9003074085041038983332)) (node (node (lf 25839664226311) (lf 3309923) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318524510375) (lf 112163071557696) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 76974940848136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175194347)) (node (node (lf 15944596496403) (lf 6420241635954756255760) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740197) (lf 7822284277342989189172) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 127553281785876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443416757)) (node (node (lf 48929945346057) (lf 7822284261949826400280) (lf 48929945346057) (lf 48929945346057)) (node (lf 499763) (lf 698140415009931276) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 140750642741316) (lf 1810635) (lf 1810635)) (lf 3227907)))) (node (node (node (node (lf 1161938600137375748) (lf 3162383) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 972878684850651272) (lf 7895918118056491204636) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575901) (lf 792718756098211854) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 6789149506826970382372) (lf 1843297) (lf 1843297))) (node (node (lf 9731907717) (lf 3473729) (lf 9731907717) (lf 9731907717)) (node (lf 15772000427) (lf 95668115193886) (lf 15772000427) (lf 15772000427)) (node (lf 1761479) (lf 936839992360697894) (lf 1761479) (lf 1761479)) (lf 9076870068535266164902)) (node (node (lf 10671480967) (lf 3252619) (lf 10671480967) (lf 10671480967)) (node (lf 26941189365777) (lf 95669054717996) (lf 26941189365777) (lf 26941189365777)) (node (lf 13624729743) (lf 96766418878476) (lf 13624729743) (lf 13624729743)) (lf 62129722695761)) (node (node (lf 117108257235077) (lf 7822239221555506102288) (lf 117108257235077) (lf 117108257235077)) (node (lf 30239992635415) (lf 131953610063926) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 129752439291926) (lf 65426915254295) (lf 65426915254295)) (lf 16577896665))) (node (node (node (lf 2483200005) (lf 3473693) (lf 2483200005) (lf 2483200005)) (node (lf 846763051944411276) (lf 7822194192156302082076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 891797948303196180) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 8560262117887677497380) (lf 942183) (lf 942183))) (node (node (lf 24740957888517) (lf 3391821) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238059478307651596) (lf 7896125284738862252062) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077637) (lf 972878684984377400) (lf 15638077637) (lf 15638077637)) (lf 16040960235)) (node (node (lf 10035389090457605750796) (lf 7895891089861657165840) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132503030849681) (lf 8855301941074556616748) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716473473078755344) (lf 81373390077966) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 141303419347177)) (node (node (lf 47830836371475) (lf 85772107743256) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322663) (lf 117661435084876) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348761) (lf 114360215797796) (lf 53332287348761) (lf 53332287348761)) (lf 17248755897))) (node (node (node (lf 1543577607) (lf 3227943) (lf 1543577607) (lf 1543577607)) (node (lf 1351717) (lf 7896071240443822080028) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601584) (lf 11141341222) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852564517) (lf 9445795934007196483672) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3359067) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 105564793733166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 1107994370387132486) (lf 15772262603) (lf 15772262603)) (lf 132507057823917)) (node (node (lf 936845489248239752) (lf 7526983229984559317008) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308953267) (lf 8855301942174068244526) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 7231862345302922264590) (lf 16309199059) (lf 16309199059)) (lf 16443662515)) (node (node (lf 118209782210711) (lf 7084324427007554584600) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 828747552714588168) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777817) (lf 118759067680816) (lf 1777817) (lf 1777817)) (lf 2105473))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 1324087980348203014) (lf 116558836432926) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14295867589) (lf 17180917883) (lf 14295867589) (lf 14295867589)) (lf 7047274567)) (node (node (lf 9961376916589078724614) (lf 3228009) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524477583) (lf 1572928) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 82472499068936) (lf 130306155323589) (lf 130306155323589)) (lf 16175194287)) (node (node (lf 46731190542357) (lf 7822194185559232315408) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 7822338320538517733428) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 6789140490831622602772) (lf 117112149942421) (lf 117112149942421)) (lf 1684411689229533238)) (node (node (lf 48932092846101) (lf 105563317338136) (lf 48932092846101) (lf 48932092846101)) (node (lf 516139) (lf 792718755963994124) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 140750776959046) (lf 1663131) (lf 1663131)) (lf 3326211)))) (node (node (node (node (lf 1138823) (lf 3358995) (lf 1138823) (lf 1138823)) (node (lf 221203) (lf 95667980976156) (lf 221203) (lf 221203)) (node (lf 12953559221) (lf 936833944174329870) (lf 12953559221) (lf 12953559221)) (node (lf 70925010280529) (lf 7231952429390097743908) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1138699) (lf 3178821) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 7822230222052832739358) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 1098969578946330662) (lf 14430036103) (lf 14430036103)) (lf 1621357445551800420)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 7822230229749414133804) (lf 62125695688721) (lf 62125695688721)) (node (lf 130855844003982) (lf 134149814779916) (lf 130855844003982) (lf 130855844003982)) (lf 70926084153393)) (node (node (lf 117110136348821) (lf 7822284257551779889168) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 112163071557696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 140747555733526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249001657))) (node (node (node (lf 10000343173) (lf 3408159) (lf 10000343173) (lf 10000343173)) (node (lf 8117414155484147122316) (lf 7084333436405832597532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 10403102742) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 9003074047650059616292) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 3178833) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125925) (lf 8855392005370522796062) (lf 130303739125925) (lf 130303739125925)) (node (lf 15637979273) (lf 936856485035114564) (lf 15637979273) (lf 15637979273)) (lf 1071986469458493610)) (node (node (lf 114908697059469) (lf 85771570872336) (lf 114908697059469) (lf 114908697059469)) (node (lf 132504104607889) (lf 7896161321232462676012) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843409) (lf 96766553096206) (lf 1843409) (lf 1843409)) (lf 141303419314353)) (node (node (lf 100615582834835) (lf 86871619387416) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 131955623329876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054346977304) (lf 130852890460196) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 1153056760913395896))) (node (node (node (lf 2617368583) (lf 3391789) (lf 2617368583) (lf 2617368583)) (node (lf 1315106070263537668) (lf 7896125283639350624284) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 141300197695665) (lf 12349300792) (lf 141300197695665) (lf 141300197695665)) (lf 15638241477)) (node (node (lf 6346382602072256233604) (lf 3375457) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060967) (lf 105565196386356) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1071971070926241872) (lf 1679437) (lf 1679437)) (lf 1080994218402152620)) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 8855392014166615818286) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089988771796639890) (lf 9076536752677232869390) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1108019665060905138)) (node (node (lf 7896026202252887867526) (lf 95667712540696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 972862740790706184) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 135251742343216) (lf 761883) (lf 761883)) (lf 2105537))) (node (node (node (lf 1122313) (lf 3211577) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 6715389548831227346974) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295801989) (lf 882795697320525860) (lf 14295801989) (lf 14295801989)) (lf 7986798663)) (node (node (lf 96216999387275) (lf 3195245) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221903) (lf 1671244) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 118756383326216) (lf 130305886822541) (lf 130305886822541)) (lf 16040943791)) (node (node (lf 46732801187861) (lf 7084333429808762830864) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 8855392017465150701620) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 8707601874500905631764) (lf 121510330671253) (lf 121510330671253)) (lf 16577880279)) (node (node (lf 101715094462613) (lf 116558433779736) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 936833944040112140) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 140751448047696) (lf 6510321741) (lf 6510321741)) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 1269899) (lf 116558702215196) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 1107970730014720014) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450695248) (lf 7969876235535350530084) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 11476787339) (lf 3293509) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350181) (lf 7084369466302363254814) (lf 33538393350181) (lf 33538393350181)) (node (lf 13356277897) (lf 891809493645049904) (lf 13356277897) (lf 13356277897)) (lf 16175145191)) (node (node (lf 26939175854089) (lf 5756068777307456864272) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446929) (lf 7084369473998944649260) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 6789140486433576091660) (lf 62128917192781) (lf 62128917192781)) (lf 111225898279995991998988336)) (node (node (lf 7822230218758660702340) (lf 112159850332176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 116561118134336) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 7305649325995941199894) (lf 118211661586583) (lf 118211661586583)) (lf 17248985321))) (node (node (node (lf 11074117765) (lf 3522847) (lf 11074117765) (lf 11074117765)) (node (lf 10551960965571011592206) (lf 95667980976156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564855) (lf 882790749182656534) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 8707836077074692112432) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 3391829) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915728511117) (lf 131951999451166) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143113) (lf 1098986071620747332) (lf 15638143113) (lf 15638143113)) (lf 62129722466349)) (node (node (lf 114908697043081) (lf 7084252365015470014480) (lf 114908697043081) (lf 114908697043081)) (node (lf 8855301943827497320592) (lf 117659287601196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948557) (lf 118756785979406) (lf 16174948557) (lf 16174948557)) (lf 9445818464107210014896)) (node (node (lf 118208171548823) (lf 116558433779736) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 107762542403652) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 96768163708966) (lf 119311441764505) (lf 119311441764505)) (lf 1007731))) (node (node (node (lf 4765048839) (lf 3359023) (lf 4765048839) (lf 4765048839)) (node (lf 125905692565637) (lf 116558702215196) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151792) (lf 14496784472) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906676901)) (node (node (lf 7527046286980775231620) (lf 3490145) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61027123585063) (lf 1474612) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162629) (lf 1071984265065775208) (lf 59928820162629) (lf 59928820162629)) (lf 1080994217999302828)) (node (node (lf 14161207443) (lf 116557896908816) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 131953073193006) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 96766955749396) (lf 64327403610181) (lf 64327403610181)) (lf 16443662549)) (node (node (lf 13745439023113) (lf 7084369463003828371480) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 1107970729612066824) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 118759604551736) (lf 680011) (lf 680011)) (lf 3162371))) (node (node (node (lf 1188959098322862084) (lf 3440955) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 126456052433063) (lf 7895981169550786134046) (lf 126456052433063) (lf 126456052433063)) (node (lf 125907840311429) (lf 1044925283906158628) (lf 125907840311429) (lf 125907840311429)) (lf 16577798375)) (node (node (lf 9731956871) (lf 3285391) (lf 9731956871) (lf 9731956871)) (node (lf 7010555477762724118670) (lf 123159664394326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 8707655911099364409352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958063)) (node (node (lf 117108257235091) (lf 8855220860888101011472) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 131953475846196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 90170020102166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023607)) (node (node (lf 101715094446217) (lf 86871887822876) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564827) (lf 1098963530625744908) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 140753058660456) (lf 6241755165) (lf 6241755165)) (lf 3211529))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 90119) (lf 90119)) (node (lf 972878684850667668) (lf 7084261378811794538524) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548349) (lf 10403037198) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 135256305746036) (lf 6510338135) (lf 6510338135))) (node (node (lf 9731907719) (lf 3375425) (lf 9731907719) (lf 9731907719)) (node (lf 3154485291) (lf 7527055295275178770462) (lf 3154485291) (lf 3154485291)) (node (lf 179227241013254) (lf 792724804284579878) (lf 179227241013254) (lf 179227241013254)) (lf 16577781959)) (node (node (lf 10671480971) (lf 3195253) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959233624260750) (lf 7084333445201925619756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730823) (lf 6051198665889813790732) (lf 16040730823) (lf 16040730823)) (lf 70926084202577)) (node (node (lf 99516339658901) (lf 98965710602256) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638441930791) (lf 112162400469046) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587207) (lf 114359276273686) (lf 48934106587207) (lf 48934106587207)) (lf 16577650871))) (node (node (node (lf 1409392645) (lf 3375389) (lf 1409392645) (lf 1409392645)) (node (lf 10478164998020038606860) (lf 6641602571436743295004) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 792718756500865044) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 9076680879959936892964) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 3260743) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 7896071241543333707806) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564253833) (lf 882806692436803640) (lf 14564253833) (lf 14564253833)) (lf 1974505)) (node (node (lf 44533509398541) (lf 6715299469142098378768) (lf 44533509398541) (lf 44533509398541)) (node (lf 132503030849709) (lf 7527136367765052981292) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513262256791060496) (lf 9076536751577721241612) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 141303419363561)) (node (node (lf 47830836387863) (lf 131951059927056) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418983) (lf 131954281152576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 101166076067876) (lf 1777753) (lf 1777753)) (lf 16443449529))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 87421510402190) (lf 7084369465202851627036) (lf 87421510402190) (lf 87421510402190)) (node (lf 70922862534705) (lf 1098963531296833558) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315693637) (lf 9445795923012080205892) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293082253) (lf 3211609) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 117659287601196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874766020744) (lf 1044943975603830854) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 132507057873069)) (node (node (lf 7674638247921714299016) (lf 6420178585559972954128) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12148170899) (lf 100067235512366) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 140747018862606) (lf 1728595) (lf 1728595)) (lf 7852679219)) (node (node (lf 118208171532435) (lf 6420241640352802766872) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405154423445291032) (lf 10402988040) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14564368537) (lf 101166881374256) (lf 14564368537) (lf 14564368537)) (lf 17181884606))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682631049348) (lf 95668115193886) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1459212463857246212) (lf 16510050422) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1892455)) (node (node (lf 25840603766799) (lf 3342691) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510351) (lf 116561118134336) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 9076428662987640897544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175194343)) (node (node (lf 29139004465171) (lf 6641602564839673528336) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 7896071253637961613364) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 135249863294996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1103514964915290292)) (node (node (lf 48932092846103) (lf 7896071238244798824472) (lf 48932092846103) (lf 48932092846103)) (node (lf 499755) (lf 10403020812) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 114362497499206) (lf 1810587) (lf 1810587)) (lf 3260675)))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 1106053) (lf 1106053)) (node (lf 1269787) (lf 8855148809891132719132) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 828747553117241358) (lf 4094074925) (lf 4094074925)) (node (lf 70925010329681) (lf 7231871364596804927524) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 10268778629) (lf 3506497) (lf 10268778629) (lf 10268778629)) (node (lf 11745452171) (lf 6715425577628246376478) (lf 11745452171) (lf 11745452171)) (node (lf 1630343) (lf 972868789379727398) (lf 1630343) (lf 1630343)) (lf 1908841)) (node (node (lf 11745222791) (lf 3277175) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688749) (lf 6715425585324827770924) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040648847) (lf 114358605185036) (lf 16040648847) (lf 16040648847)) (lf 62129722695729)) (node (node (lf 117110136316053) (lf 7896026197850478526480) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 7822338327135587500096) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 130851950936086) (lf 65426780905495) (lf 65426780905495)) (lf 16577896633))) (node (node (node (lf 4630683653) (lf 3490077) (lf 4630683653) (lf 4630683653)) (node (lf 990878240020267148) (lf 7895981168451274506268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 936833944576983060) (lf 4228243487) (lf 4228243487)) (node (lf 1594336947366314084) (lf 9445705833427346587684) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 42334217805837) (lf 3457357) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 8855355976573503766558) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027366537) (lf 1071957876786708536) (lf 14027366537) (lf 14027366537)) (lf 15906726091)) (node (node (lf 10035389090457605734408) (lf 8855121781696298680336) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751766673) (lf 105564659515436) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712333) (lf 6051207674188580175886) (lf 1712333) (lf 1712333)) (lf 132507057856721)) (node (node (lf 47832447049751) (lf 6715326495137909162008) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 8855446073854818779212) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 118758262374436) (lf 53332287332377) (lf 53332287332377)) (lf 15638143161))) (node (node (node (lf 2617319431) (lf 3309863) (lf 2617319431) (lf 2617319431)) (node (lf 29140078338053) (lf 8855301932278463594524) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806492703664705568816) (lf 11811553307) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6778560549) (lf 9445795942803289505896) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 3440987) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 112161863598126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 1153030366660919366) (lf 13758980235) (lf 13758980235)) (lf 132507057627309)) (node (node (lf 1204243) (lf 7822131135164449013776) (lf 1204243) (lf 1204243)) (node (lf 1089971177462849682) (lf 105564793733166) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14295916691) (lf 7305649321597894688782) (lf 14295916691) (lf 14295916691)) (lf 16577880275)) (node (node (lf 6715326495144419672198) (lf 8855211858086892765208) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 882790748243132424) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 127555160834096) (lf 778333) (lf 778333)) (lf 70926084087873))) (node (node (node (lf 13355901063) (lf 3506487) (lf 13355901063) (lf 13355901063)) (node (lf 1324114368627269638) (lf 1294366) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15369609413) (lf 747687708499165220) (lf 15369609413) (lf 15369609413)) (lf 7047274535)) (node (node (lf 9961448974183116652550) (lf 3260777) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 116561923440716) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 90169080578056) (lf 114912724033677) (lf 114912724033677)) (lf 16175194287)) (node (node (lf 46732801155093) (lf 8855211853688846254096) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 7896125296833490157620) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 7231862348601457147924) (lf 134704738771141) (lf 134704738771141)) (lf 13798700558169410289718)) (node (node (lf 48932092846089) (lf 7822338305145354944536) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558540946620442) (lf 828747552983023628) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 120960373571738) (lf 127557308317776) (lf 120960373571738) (lf 120960373571738)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3490067) (lf 1204359) (lf 1204359)) (node (lf 1286299) (lf 98966515908636) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 972862741193359374) (lf 12953559213) (lf 12953559213)) (node (lf 106390194929471084095537232) (lf 7969822192339821985828) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1006739467) (lf 3195205) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 7896017198347805163550) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027382981) (lf 1107976778201088038) (lf 14027382981) (lf 14027382981)) (lf 197919140266084)) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 7896017206044386557996) (lf 35737416605713) (lf 35737416605713)) (node (lf 130855843971214) (lf 135249326424076) (lf 130855843971214) (lf 130855843971214)) (lf 62129454063665)) (node (node (lf 6641530511650192507012) (lf 8855301925681393827856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407757334) (lf 7896161332227578953792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 6125057705276382412822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577798361))) (node (node (node (lf 11074084997) (lf 3440927) (lf 11074084997) (lf 11074084997)) (node (lf 1302559) (lf 7527055294175667142684) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 738675561106538518) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 9445795905419894161444) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3211601) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511141) (lf 116558836432926) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638143185) (lf 972885282054144068) (lf 15638143185) (lf 15638143185)) (lf 1941613)) (node (node (lf 97316511015049) (lf 6346382602065745772560) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446912544912) (lf 8855392013067104190508) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1974481) (lf 107761669537806) (lf 1974481) (lf 1974481)) (lf 132506789224625)) (node (node (lf 118207768879251) (lf 98966247473176) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 131955757547606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054346960920) (lf 134151425392676) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 1108019664322756792))) (node (node (node (lf 4764852231) (lf 3457325) (lf 4764852231) (lf 4764852231)) (node (lf 10773348927599370608644) (lf 8855355975473992138780) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 869299194305118384) (lf 13154607172) (lf 869299194305118384) (lf 869299194305118384)) (lf 15638241445)) (node (node (lf 7526974222789667537028) (lf 3408225) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026184060943) (lf 112162266251316) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388921925) (lf 1098992668690514000) (lf 44535388921925) (lf 44535388921925)) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 116559910174766) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 82473304375316) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 7896026205551489900678) (lf 7084360455804573614104) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 1044920334828765192) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 140749300564016) (lf 778315) (lf 778315)) (lf 17248952513))) (node (node (node (lf 13745036271623) (lf 3277113) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875364007) (lf 7084324430306089467934) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369543813) (lf 891802896575283236) (lf 15369543813) (lf 15369543813)) (lf 7986798631)) (node (node (lf 9731956875) (lf 3244397) (lf 9731956875) (lf 9731956875)) (node (lf 96218744414351) (lf 123159530176596) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629901) (lf 134149546344456) (lf 130306960629901) (lf 130306960629901)) (lf 1958119)) (node (node (lf 83418980840614172431630340) (lf 7527055287578597376016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 116560312827956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 9002749779680795328532) (lf 134704470204565) (lf 134704470204565)) (lf 16577880247)) (node (node (lf 119307280507029) (lf 8855401009271242670104) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548443) (lf 972862741059141644) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 135254426697816) (lf 6510321693) (lf 6510321693)) (lf 3547567)))) (node (node (node (node (lf 872488965) (lf 3162391) (lf 872488965) (lf 872488965)) (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 698140415546802196) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450662480) (lf 8560172045895129923620) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 13624270987) (lf 3342661) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 8855256897381701435422) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335815) (lf 936845489918836784) (lf 14564335815) (lf 14564335815)) (lf 16175145191)) (node (node (lf 44531361898505) (lf 5829855753602429288464) (lf 44531361898505) (lf 44531361898505)) (node (lf 11216124826914795126800) (lf 7822239236948668891180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395921) (lf 7231862344203410636812) (lf 53331750395921) (lf 53331750395921)) (lf 111225898279995991730552880)) (node (node (lf 7822230220957683957892) (lf 8855391997673941401616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 8265105220901695832128) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068102) (lf 8560027923010472411158) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17248985305))) (node (node (node (lf 13221601413) (lf 3178789) (lf 13221601413) (lf 13221601413)) (node (lf 10551960982613777399830) (lf 6715425576528734748700) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 891797948437413910) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 9003074054247129382960) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3359063) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577741) (lf 95669054717996) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874766020804) (lf 1107993270875504708) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 13429734148749317144652)) (node (node (lf 114910844559501) (lf 7822122127965194256400) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080969475564880016) (lf 131952938975276) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14027432081) (lf 127552879132686) (lf 14027432081) (lf 14027432081)) (lf 8892402629997261095088)) (node (node (lf 100615582834823) (lf 117657945423896) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 698134917183275016) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777879) (lf 108862791794726) (lf 1777879) (lf 1777879)) (lf 1007723))) (node (node (node (lf 9597689991) (lf 3457327) (lf 9597689991) (lf 9597689991)) (node (lf 98967590576260) (lf 8855401011470265925660) (lf 98967590576260) (lf 98967590576260)) (node (lf 1153027620231119024) (lf 15570526312) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16443547845)) (node (node (lf 7527046286980976582788) (lf 3514795) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 105565330604086) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 1099009161364930670) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 14161436819) (lf 117657408552976) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 7084369478396991160372) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 101165002326036) (lf 48933972254741) (lf 48933972254741)) (lf 16443662517)) (node (node (lf 31337759301653) (lf 7896026202248525037592) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 1153006725885853704) (lf 12953526425) (lf 12953526425)) (node (lf 1007699) (lf 135252279214136) (lf 1007699) (lf 1007699)) (lf 3187075))) (node (node (node (lf 1188963496369373188) (lf 3473723) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 126455515504774) (lf 8855211861385427648542) (lf 126455515504774) (lf 126455515504774)) (node (lf 1026937276964839556) (lf 1071946881670430756) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638257863)) (node (node (lf 96217938927759) (lf 3309935) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 131955757547606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 9445795890026731372552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1974385)) (node (node (lf 99516339626131) (lf 95667175669776) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 7896071254737473241142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 91269531746326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781975)) (node (node (lf 119307280490633) (lf 6346391615862070296604) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 1107970729880502284) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 135255768875116) (lf 15101305037) (lf 15101305037)) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p31528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb541374f718c9615742354f6f8b7a3db62a585a29eb7157c23548f3871e3d6a349c88511e61a4a7b5c6750b1e12227b4cf4b00a223c4401c07f0773234c40143b7876e0fe41dc4f67806604c47964f65909a3d8e486880e9ec3004c00781ce9ebf003c0e84f5d84de3c2c03f4f5b8cde0164138482191fa20821c0c77b0efa074a1bec38107e60df27acc48d0b3d3a3e0388e8e9eaf0624301857c9eab1bac3e14e9788823a5a7a9cb6b19ef10242058b1a83af00cc049801501b1074e0eb801703a515ce3be857299df33ac67b836119dd3d4621486091bb13d3e26585129ac73d3c6b18ddd03be36227a7cf4f1abe079c6ab4f4f83da07846c146dd82aa065a36cc019017a399a319c6dd0c661b6242bc90310ad3d3628b8511013e044a42dc89310b53d2e33686969e930a1c1714f478cc6099a2b6c56d0bdd3d1604c80d49e87041c00d4f41887610fc1414f3f88720ec279ec15503a13cee44288f29e73196c73e4f378cde017434b8f358fbe23a2799c029054e094a798c15503393cbe04c81129e5b026406c4e73843239cc2f74f2b8d120a0a794c5e50a21220e1f78893110521b6489886c9e4f0b1c167828b01ad092e21f824a8467085c1194f258132035a791c21d042e035a790c54d0ea9241e48b89069e3f0a2c00d4efb80a23bea78ec38b04e13c6e21984569e331fec3efc7df1142121a78bc679090d3c5602e8488921723f44854f13868a1012788c3f708060b12787c6850c713c361388f0b9cc61fea784c68500c609fa673c1270252339a783c07d10832104782c9170ff93c0e4768865921a2192780c6951dff09bc77ece6311d122ee46988ba90c324544304efb890e3be603e8ef7914224543fd4ef580be144a779c6390e9e17ba778c40d08953bbe33584829ddb24544504eeb8bce17b427d4927925a249c0d7891e9dd319042344ee79016210a772c4cb09f53b8e1ad8643005a0952770c6410d2d21ce1e38849122a21ca76fc289013a044a762c1550331037e22187c881b7036c00880de9ccb10ec7324dd99bb2186a759c60108da13ea74ec7870f8d3a6e109842d034a08fa741c4370ee637c63ea87c69bd318746ecc44d1b7f237446f888e849308641244d43886e1f220d0c5950fe220da0cdc19b002606826a0c00b000a137c0584d3f806e1186330836f04c9117e23083f108bd1f8e3fe87e1801a1f8c3f04d398ee61f1a411c913104521d622087ca908f1c143348698874b013402780510096045403b812502463b144238de71a7236146e48dbf00920bb476a8de904f60e7c1d583a51bb214dc62c8001067e0cec2228295082e0f242028875055e1f8c6d588411a77190c1294847824a014402588471a7e34ec74e8df09a7f211c02585090a0e350a423c123024a013c0258049108e372c69d8dc105da34ce345827e908f013c02580491d36211c6998d411daa142469f4d4185da128469f48479d36012c28488469a6f0e7c1404847893e125c69e8d37108e3a0c7598d3109c634b46a08edd80823b6e15d8ed98cba098a76bc3d70f7115ce21e87c48ad715ac2b985ee9dab1a0413f4ed3869a1012768c60109fd3b3e3b287b69d9b0d141d94ecb80860672764ceb710e9232648a88e88fd31fa446485b29d8f05540ea487791fa21da762cec50706048c02780510096012469c8dc91b7e0bb413d4ec5824a013c0258ec51b8234ce2848d329d8b01241c18e8e9d37048c092805100963a6a761c04500353b062a585ee9d7f155c2d94ebd8c0217ba47cceb90d2d206e48b881a8b3b245447c45058a0a16742f74ebb983617ba75cceb711d52276469889c9d6f245c4204eb580820dd40ce48478cd219040008e830d2e02ac47982530fdf1fbc42340a1843a0282759c55f1d650bae17582e508093ace00086410cd21a5c758ce7f08d53abe47e88c89d4f1a0c34582fe8fef20f430e87f711c120ce75388329d5b0a0c34286890f953aae34482809d5305540e74ea792362352752c1930302006a751c17d031a006a750cc9f0a123272118c60304613a7e300857a9d3b142c2878de69d37372c69a85091b913a662978dca84970864088824a9d13085c7444e978dfa1f2274ac68b05053a4e20c845c901724344054e838cd23a0a40ec8fd103923de48688f69d23245c44b4e8f8d160a0245fc91b117d3a3641488d690ab246442a48c391be230a3f8c7f111813a2e46188df10dd3a26302841904653a1e44e88d310893a1644b8917118d20be302882e9d070004740c64108d21a5c73fc897122e23aa73ec6ad0da9240614482fe8fe71fcc4804e5787b2395a73dc3e5072539e614482ca8ff31fe443483929cef1fcc409812c9ceb2224414c919105139ce0ae82489ce315242ca4e6f868a39b6144841b080939ae0b181f09cd310740c384509ccf08cc117841d0339399610c81bb0491398e48a884891231fdc44848e38fbe238c317485f9206217a42ec91b10b939860aa801a9cbf08641254e5d8a9615f272dc8871cb3246c419483b91be20ea72bc41508ad20be10b80d3083e08ca3fac427081a0844185844d014e223c11387f5105d204610880a7044e04b44148919102108c610b81890461114610b8230889f11441f1844e9cab08442fb840d044918861098609085208fa30fc6210b9e187a729c3c3084a113a728c4d10a21) (ReplayFast.packedGroup 6 0x3fe444a88990fba202c0b28d409ad707b46b58d071ae63a063378e809c1f1904167480f9c3e383c68f80550cde09c408d8097101d41063898615117714ac45d8698a07f356c6d381ed1b5d40f60c18160a07718fc34b4ff980563fe27c0c38f1f0140e6325846aa06f1f94077503582423692715c66f0cf238aa733c2d31ccd40ce20c8450a063229c75785b49c2f38546b68e191ffe385a3f2cf630fc93c262bd8da18bd213ea6cfc2ef1e11366643f88989b2f367c6cc8d9b1b42365c320805511c91a6e47486998d36189c34c502f9b5636bc2c58d7ca05b196c27f502b899e0282814cc770bdd409e1c4838b1b4140963f5884ea047137c2344f8b9f1611a2810c013121d407e698811b1a15404e73f8ffca00b3bf47fe480f901e2132758cffd0c8200bc7584fe380aa3f8a801c66f04dd22ee45d88f09ffb190434a4e318e2e1c2c7184ff989be3ba27ebcdbb0f1236da7d9c0270abe137c2334f5d80ae3d7248dc91b1e2d3e3e01387e09ed7055448748f58bd2144a35fc8f50d7d3d9605a801a9ebb3c5c33c82d312353a0626f802b1d011f4e3e986249ccf03bc7b2826e923722ac424826e9233145c48bc2ef122b1a1413f49138886397a487c1d103aa10ec72f490d83c23eca482c04f1eb9240e10b8e669023104c40848fd8cde400a473c63d1fad23963378ffc91bf08647fc44f380ba13ca46ec0332025234e02f9004919b012c7f1435f809e0d7a463c04f1f1d22e602e8f6a91270174463422584220892120c2130481089e10882268443084411042238422088a11fc213047d08f6109823c90e3224c438483d912620f2418c89310611f9e46f87e69163237c46e488591be22c2412c8df10491fb644287ec900b221440247eb91a61faa454c8d3115122be48188ae9027240c40948679226219a40ac919102922b648c88ac8bc3246c2f041539236054a434c91b10d1220647e890e90ff243445c4809922e20223eec9150fb91d2648287488c5f239c317487d91ca18ba2f0c8cd0bc10fbe44083ee90f721f41f7481790fe0fba40ac87b07dd054e40a81528fcf205c0a9400d8fce00323f2c7e500191f763ee800c8fd71fac00647ed8fda00327dac2171f690b9e02b82e69f2301747c84f338c923cca78bc05d1e2d058610d8160845b085c116422f842e08ba11ac2170469091e10c8246848b08641224eab80da3aaa69bc06d1a6d3df60348f7c9d3b10f474e4e9580e23a5280ec66f1ffd406e02b805d1a9140661ff83fb0765405e3368f77090540560d9801aa02704ec049501181e6006a167c66f1ff609c2164c2c907ea0b3a807c5e50a2940360b18206a0173dc474285b6a00b04dc04948d18bc20fbc80288d0a01300bc7f8500782060522479c66b1ff623ca464c039097d1226336848911923d2a737c4391cdd401646f888091430d440ce485180c63e6a424c88510a1122642488a104e212241c1858503a90e661cc8404901f243440780ec9dff211c16a8efe89ff132c27f500385aa1c1478050018cda3cd27ffc02f1dc239fc7f84ffd9e3a3fee77e86969d570ebc7554ff99e8209127fbcf750d293fd6140827f07320baa36cc6050db13fce46b88bd923222f27f8c6411eb53ec602786971e763fa22bac4d10da515b62ba856c8d6319bc7d842b38d620aca7f7c66d1e313fb608b807c9fd719b42434fe9804207ac03f41098212006a7f3c58b0911233e2c888c18bc2230448988ce9fcb0e7c7474fe38cde3e3a7f0c6410cd21c1434a4fdf824601f27eec63f1e953e6e3448f9a9fb71ab436946938d26201279dcf3b10093f6637e88749faf1c3c34a4fd58ee201fa7e9c15103c206c27e8cf0b00f13f3e300857c8017002c0774873888e0f221afc1e906be21ca47ac91711e93f3626585ee9f9708dc0e84873871621cc78e480d922a203247dc90d11f52186430831e9f9302540774879923621e41f74fc7886e1f5c22e4fc582a207842af802f02ed3f0e7db82e69f83232c03d44f38b1613ca7dfc6510d5a1c8436b4f8b8c4e121a465c805110a22ac24244f38cf213cc463c3891f21225e0f688968b0701747c58f908aff15fc2f18582912f157c01785b3118e232c48b88d3112e2444235862b0edd3ef63bb86389f5b01747d64f8b9f1621427ddc7830b4913ce27984889f73121c7dbc0ef1ec622927dac603045d3e7e44b891700ba3e7a430c86110913ece017855f02a211ac0d88895103f245440f4fb1871209c27d7c5e90b3d3eb67c384f31e393eae26585149f530dc40cd4f7d85da3b527b5c38f1ed63e44279cf7d115113a627984e90bdd3e9e33886e085cf19c424342b385ce0acc04e82929f4b014424343ad8ee618e21d3c3a7075a10127d1c6271df53e863b8807a9f3f228c78b4f8d9f1a01ea7cec01901b93c7633b8f1c81071ab436b4081810200040414f9b87420a02763c1f51d8d3e6633c8efa9f2f20a441a4f05852210123b8cf05112d1db6114819e8c5b1dc4316876c9f2b00947b84f938cee0e3c1384f918cf209c269bc6811a6d3c360f183891e1a02027c7c2d304dd3e364028f8b910a22ac78b4f8980763b127c3c6750b1212227c2c2ef1da93e0e22182489f031d143b742bd91e21a5a158c2bd056210127bfce9111453df6469884e9ef70afc27a80d89ef318f434b4f778d2e3dd677688e89ee7)) (q (ReplayFast.packedGroup 6 0x1ac60788063122e1ac44078516925b36ac407c4a91b611ac60788063122e1ac44078053121f36ac24e8db51b5235f4334864103e6356c80488499cfe1a42407cdad01e2018c48b86b10f17023c04880631b5612743458db51b5209fc334864105a21a4447588e911da3a44406887f1ff2402407785291a16356c04a84d5003605e406b46b19b5a1c0c6da4165886a1172078cd311b4605947ae80f11b4905966d181650d611cd621a8e5e8d6303c46d68da50d3636c22d8c4dd1dd1163e774838b9b3214a2078c0f11a6108062db8e8508cd03c66d180f107160802293c55f08cd0e2e25e8daf1b5a015478b88a71d5e163c3c588a310123a4425484bd0a4e0e2c046813b1a161ac404b802b09be02c43f08467043e053c2ab81988a4f407c01988dd002e01846be902f0a4e16d42d881e703c2155c2ae8da71ab606741b88db68a4f18542918dbb0e6a27dc0f387ab1b4d0e2e6d68f17114a21fc2c7878b0cf212a425e838b0a4e135426f84dd1a1636cc0ebc2bf03ad0e2e1c58d971afa40bc6d381e712591e2e25e8daf1e2e229c75788a31d22076c3c581f31afa162c2d985b50aba18546db879d1b751e2e40785b70b6a15742af85891aee1e2c6bc480f8c2a356c6dd802f1ee21e746db46b19ab63ecc685458f896a36a21c5c061071508060788165895236aa078cdad02ca243c0788d491aa635446a78e2b203612cc6a685cd040109ce21e8404840319047cf8ff91a063d2c4748e631dda122c46e80611a5e1ac42c78d4b0f363552078c90f02ca36b46ac84bf1b4638ac6d58f171dda23a457080f1022a407c6d88da91a3a19046d98691057e1bfc389880f068103c67158f17114622ac4528f631dda23a46838db104023c5c77688e9114a3d8c4518e9100aa38ac68e8d1b027609cc07880ed05a20b7c00188490c823ba434884d50dfe1c4c0eb833f057e115471b48499c42388c15f8725067509ce09d8f171dda23a410088ab1092015468f8da91afa19040d381a50d22263c13986ff07aa349a68fc92d0f3635f42c78db89a373c5c77688e911463a447158da91ff2346a683c2011092015403088dd203e349468380ed012e347c68dc6410d221c4c3d68d289a0f3a4402a823703a2074c79e814f070609cc07487e11a36347c0178d069a373fe40138d6e95c3346c6d88f17115621247158da700aa2b843588d9a9a373c5c4528f631156015403081fb11ba407c6928d411a351cae22a872b067d2b86320869711d623a47488ae11ff201840fd88dd1a3535662598dae921f243c6984d219f0e1624818490f9b4605942d384bf1c56243c6908db09a4b018446e8d25012e03b411b81d11e7a053c6b980270fd9349e168833e9a4334846d68d270072045480f80931b56005478b8f7b1dda36cc4748d1c9a4f36b46908d590072169c6cb8dab1e2e2294453887f1d5e14ac293870d09aa40bc6d98d270b61365e2d38dad1b5618548178d7d1e2e36ec45388811b2d36764148e549b2f1e543d08db91f0236da6acc06111ba407c6d58f17114622947b18d589aeb155c23f865b0cbe35d42b08e349ab30154685809701da08dc0e88f3d029e3e3c6ad4d278cb6155c23f4d2183f207f46904d238c7e1a42690c1db00aa169c6d68dab1ab640bc6be8f17114e20847578fd30b6a0e3c30a8db90f2a36ea487c90f1b61347631e870d0d21342632d847e921f05944874ae180aa398c77686b11e2e3672487cdad1b56369c78b8eed1f5a23a46dc86991fba1c4c7eb41659b460594698439b87360752479c0590d61203e22a8dba871740840494165893a01942538dad02ca0e2c46e880f1c5a38747408d22901f019446e880f1b5236c43378ee111d63a447fc8d0911e6349c3ca901f208234a2407c06511ba01546d4880f1a4a046c04b802b09be243c44a88b508ce149c4dcc5a90b5e26fa487c80d0fba03b40a78fca901f19bc3208ee11ffe0b3c47583831d223b1c407438b893a129c0fe8e171b5d05962538daf1b5a127402a84a715c20e2c0b2890f027636c43378e0d11d623a47488e6304e226e47fc8d09071234724dccd9b07123852487c1650716019402a8093006a36c43378d591dfa38320b2c0650716059409d8f6b1b6219bc70688eb1d2236a47ff880f9ff2341a1c5c38b1b2e0edc4078e151c363864479c64111e5203e81381e713710e2e032805502ca04ec7b58d210716387c7198d25121e3c7404b802b029e40921c5c66f00aa3484487814f101e383c7ff838b1af1203e02a8e271ade347c78e8097004e40920b2c05500ca024c0098033006a07440ea82370706203c70781651a4a046c4904ae180aa12746d68ae11c5236c43378e0d11d2398c6d386b11af935663378d210d62366c7ff8d589c5307cc70bcdb10cde36a47ff8d5a95c3015424e8ae11c3638cc713866f1c1e3ffc81381f31af12b8624e8e171b2e0edc1c7858d15c1385e33b8055093a129c0f98e17071636a47078db09c4b3f8c38b90048d373f8c38b8e630d35384624387031fed383634b86990c7e19043898e250f1238a26b8c8e91adb3bb478b4d6b8cda121c3208f769a4338643378e169a37348468d8d1f1e2e190477688e91e95350602a809702363c5c2c188a507063d8c0e9823701d905960b28d6b1c1a386480e8d6c82cb38446b88d231c5a0154013811b012e) (ReplayFast.packedGroup 6 0x1142833c43308b941961a18878a0c7031c11942618cae0982830c43107a6116a82fc04f0cf201fc77b848a9b57193c6d5505d83e63cf282dc657006e098a82cc04b023a01e282bc1e91b52210404050558062389c7438f709cc3019c730505382520202828c67904dd413e6d581231e0d41361dc8080a097055c1a7498f80d2263a824c64300461ff43fd8eb71cc634ec12a9003081e0a1c82150478046048c7838ff6a08b07bc1d2c07f074a0202821c66f009e400c13883430856205e171885f102d410633786431b6940fe01281ef1fab3f547b8503980423fa43b88ff0a06b05344ad50318ac640e248cc069123140be337869690a706ac3f042d98c86008c337804b0ffa1fec75b8e631a760954466900304e20d0c20782d905b621e442982aca04f00847ad50258cc20982296c6150a59408e326836100f2408642082549c67010471948a18c9e228280fc14b01b5407622383ca8edb00ec3b6501b8cc601146a7425f80820dcc12f841f0db9404e020866106ea0992467c6070a92233a808c11d1df5401601081e91ed13fde3218daa9feb198c022847e9fdb01f47f3c3b91af10c7e432831e9faf19b40118fd38c861a4a359c01f1df50a4e35982929f97009403f4fbd8c8619a43828d7d1b553ece00f804b1fd93e9e0aa836d03393e3e00f8669024a3e2e38186938d2601f215ec3b905793e060f780809c2319a47084f7f8c9e3d6a7b9c64f08d2094c26a82951e593c760228d509e07009477d4ec9853e0c7a742c50d0bdd3a063398f729c6f14a443f87fe9c6b0a7c0594e338cae38b61b682649c4f0d747134e2b89aa38a632784689c2719cc00f81171c25389e32682549c4b193c8114e238ce2007c0928efa9c43133435a4e1f868a0ed270ecec9078d386e2af8d529c3319cc1374e179ada1fea70ac673009e047c709c2df1c1f01f4785826e8e6f04fc39b834086d701b46a842eb856e3fd4318826504c60d9415782eb080a0e7413d42b7856e0dac12f4e0d855e10126dbc04b05ce3bdc03d4db58e2e1a526d9c87f0a5136c67fb84869b5f13542438f7f08d1212642484689b5700a414f82529b5300bc6d3c35b04a9368e69488ea9b370c7c781869882c306dc0b04d99806e018c6a84d978cae098a6beceb711d61a526bcc8f10d3135de30084fe9aeb00c43278f5b06b635ce44f87ef04a935be03080929ab335b441f4d5583e6024a6a9c64f04a63a1c2354d518d02195c6a7c28104fe099473782629a9b198c1314d4b8572098a3f4c8ef0b161fa44534d4980c207e40494d41806e097a698cee30c8623e2697c063012534a675b825493bf0edc0f3838913bd349e02f80929a4b061c690c41d0c0a114268fc0310c861a544758e911d6e11a412984d5052a3d9a68dc6430d2d342e45488f11a0f19bc77048a1806211ac12a85571141340e3378e248a07013c7f444fd89fa17942814ae18cf2017416a891a8a4f00bc29349f78d16040c13f473f8d9e1cfa4c7c2fb0d0a0a0a496c15520223cf248cc2fb1229243e8098ff891df016c7f3476f8e8a3dc43b78881113500160028d3091bb135436948bb8056137c29488b7116a3a447768f8a90a3015c17382d71f6d203e1a283768f430d34790478b852218e2399c5e90a291ac673f869881e317b4289400581e2001402b8daf097a12cc6d88d6b1b5114960318918874f15dc23f40f1800a120407880630b4e0e9c23184bf0d020a041c1852510a21ac46dc452581e200142408dad00c6169c1d38463097e1a04140827f00ae1ccc3c585251b711e2e6d385a71a42076c0f3903f1ed635f2399c0630d020a041c186151b761ac43c88db88d63015c7c38589114e220431645258a2e1bd43528fbc874f0e9c6d484b51b610e9e2d3800500ae36b424080f100c61a3c33684bf090e00e445288a71dda21fc75788e91a3a149442883a7022a407c0498db31b7213d40ed81fd0b1235d42d943a79b5a19b41d386910a5618fc30a8db70f4236ea1d3c0f100c636b438b83a70902145a292c66d00ae121c77688e91a3a229c75780390b4e018c2928115206a407c0498db309ea0afc06d81db0cb611fc0c48557040e16cc75585891b71149602b866d090e3bb447485250e2e1a62292c66d00ae121c77688e91a3a229447d887f00c6149438186910a5214ac314863b09aa18547d38db31b4a36ec168873304fe18d4369452580c636d41d3c9171b49001600283a71b55026e359809b052500164968dab1b5a001438b812101e2149445d849d0d16018c747827f08720e0c38b8121061236a437e864105a2203c6da8303006619a41478691003623ac474814f1d22203440f90091ab63dac6be805301de000c23585af131d149607880630d1636b4002827f01221c5c09085250dde2582292c90f00a61e2a002c00501e2018c1d389191c250e9e2538dae85cb0afc3998632800b03c40318dad0d62045481a901f189636ac48b88dd095212743458e8f1b6a076c6d88da904fe0e0c33487030c820b44172869111d623a447688ef1d22167443f8eaf20121b846ad86ab03e636cc6be82bf00a6001429285b509aa163406d8db904520e9a002c51f0c8223ac4748e91103e3ba42328005131f16a40d846b19b4a1ac449680f100c623746d680f100c6245c407cdab093a36d46d48d0b0e060e2e7fc84df0715))) (q (q (ReplayFast.packedGroup 6 0x143c6025133a2561bfc5fb912d22622fa40118715077223c437f86988e2b1c5403e81db009a44ca898d12d0436087432e8ec300362fc400e804117c644c438a807903b644ce2cd8be4a2631ff41dc8e9111e240c47f08ffd17fa2fec335866f0d5a2ffc5f5874b1e1d44b610d821d17e644b433680511d862fc401290f9a1f23ff2895c12902462fd2890cbc718a24484895812317cd44ae15187230dfe31442f685e70bd644ac896912f20523ef4664512f803e43ba896cbe917e63f5e0288fd6a2570a8c3918c5104360874761912b17e22fec5f980251fc2014487c512b843a086c76186ff225a32ec664866d225544b600f821d04363b0c37f866922563bec659512b803e3ff447883b9224f01f40288c58a2430dc424f8c5ca23b04740918be0a1fb17b428850e980ba23f27dcc097023221427d4c50f028d315602b8fb886e3314410d821d06e231545df8bcf1d862f247fb8fbd1d6e2f64475821d04363b0c5e486430d323d2c8904c5598aa315a64cc5071965315662882a30806086c1fb8217043a3b0c1628c5517d2190c0118c9911d623c475b83b904aa1c541a881db03ca07ac5f28be30dbb010c36e4c99843a086c7618be90c861a644238f4b0e2e2fec5f9850717e9315632d8c550246087410d8ec30cb632641dc88f10d32211c38b8c7f1b5a338627680829933007c10d8219074a01f40ed81ef03ca013c6398c3721fa31ba38ad0e90e293156091801f053e3fdc8238fbd1086211475b800700a2202c1dc88eb01661a6426a86ff0e2e1b5c62a86ad1991311e5ff8c83208e3ef4028804b19c233342878c1c8e2b02041d2812917e90dc6628837105450e86028848a86e30dc43fe83b91d2223c434c87151dc10dc68938c990c820dc474888eb0d323f84770911d1e961c5c3378c4718aa2fcc6648ccd19163ecc1d0898f1825315662a8bf519aa3ecc2878c1498ab141c2848bfb1f66306a623ccaf1952141c6554371804a1904804846b1ee2155c62a837102460e9403e81db188e013c10b8c951f523092623cc4706e3085c5f18bfd06e2066c0ed81f500fe01345f24c47842e086409183a500fa076c0f28051225642840cd8371188d44ae6168fe5183d44a610d821700820662893cc99177e2f34893866b0cde2f747cd8bcaa24f00ac320821b042e1a5c7ff88eb17863a4475b846b1ee236ac2ab8bdb17920dc4020819e9933190410d821719321a5c7ff88eb11e23a4475b83b9208a2efc5e1802b1b5611ac7b88bc90aae2f6c020912586ea067a64cc6690cda44943fe88eb1932411434c912197a21c5c8905125843608747488eb720121c5434c88f1077241145df8bc31b562f24020801aa08b00940f78081074a04a48748bf499332f645fd802520891c56337866d0cd619a432086ff0e2e1c5464c8bd917a244862838bd2993300947ca846909aa448464c8cdf0a0e335a64cc65919323f6c6704c998cb21d2c3c48ce31932448e3568f0ea243333466787891995166e10d82190b36074288fc6410c86326c0228c70a23b19ac34b511b84b20b1288cc051222f07bc03f51158e423f6a889c57b0abe2bba885d10b1e650a8e1518c5092d7049c26f896a85470a8c6304079809a077403c5111812e046405942a385462f9a887c1290a162fd2886c39f1951138e2718468a21721141dc83a4a21311a4883c77100f90a8e15183f708060b2c5655105806e312a431ceb710c5440e1cf8f60a203142466a50ff843608640ed81e903ba31cc61b90fd873e073a87dc609219543e679d807ca1ef087410c8539022543d687a82d705a6324a87ac5ed0bce17ac60582d51d751f7e3ef883ea1e73c2c03e50f18852112a877c66d1df543b66be8d3aa1d7086c10e801aa1d301fc82c805117c214245f950e7834e08f280dc68b00e2406a872c0af044d1b2e36286cb0c71438e32d86590af14386436888aa1bf17dc83750dd838e072c00d50bd86ea42f286dc28f0605436621d81cd0491435e2fb90c4a1ab10ec0dd8244a1a706f412450d18bee4314746861aa19f17dc8628e8d0c3943360678234a1970904864c8330c35431e2988faaa18b104c053822681071c8c04150c38a9216ac2b350c18efa10f43e350af88160c2c85750bf8a663b9285ec66104cd42ee24a8518a1731104182c77b0f8d0c0618283fb060142de0db85c30b4542d60c48fb4a147107485150b38fa21dec7aa50b18ef63f62857c287055942963c390a4a15b06242bd50ab819208ba84bc3df212d42a620a83d908b5429e7478516a14b070c1da50a3830e08b272bc4331cad1d3e3a78554a1430e7c0368ea8a13f0f6c22d509d8efa1f1a84dc41920e142663ea8e968c2f139c2eb8616a12f106422d4e8981923a2272bc3291cad4256143830f0559424e26584f8a11b1f443768572a0ef134c8464f3f84ea3cfa363c6cd0d8e18e27e3c7db20ed0cc61988fc6a11f030c847509185120c9408186fd08820c0a847c0b70035423607b80a09d173a2c1c9508b831e15f2844c86d106d421e376844105fe01a41815083a1060b12842c4370faa105c1ef845aa10719741325067882e0c8c83350818a96168283fc3df08bd41f60c7837aa0f7058c1bd507980d2006a83bc3db08bd41d621b90738faa1172838c43107aa116a837c16b044941b61ff82c6a0d7175c2735069832a) (ReplayFast.packedGroup 6 0x2bce3ff8865042e0c842238cc109be2bca190ca4f172602bc1904ba58bce188c5fa8bfb17de2fdc600870b088e18545d2438b9336129424d821d0436006c00e8c5107162fbc5f88bf7208a1ff47488f710f3a2ff21c5c99b094a126c10e821b003600742cc8c51071632d46558cd1208a1ff47488f710f3a335a1c5cc510b32266c89584a50bda179c24d84fb043a086c3d4801b178632ec385838b13ee25825e1cc5109be2f0c66d870b15e52f0e26f801d18a22bcc3858caf208a1ff47488e250a4e31fc0208c32933717b42cc85e7093613ec3d48c51177e2f4c5ec8bcf024e1c2c26f86a7133627dc0a34897986207bc61447a98b32225c5e98bbf0f5217b410d85e70bd608745e28ec3003613ec5e7804109be2f0c252911317a92f1615187a9178a1c8435685990ca217b420183f70bce0b1424d84fb0dad2f1644b8bcb0b321ea4628840307fa0bfc5ec82d509362f4c5df85ed0bce13ec5e784df159d233e32884010bd61ab431c87a50f321d5244bcc510b3244ac3d482a30ca217b42f388cf17d6013c44b84fb221a01f43fd8e631d0244545fd4bc1996a31d43858ec896a7013c7e88e80919f31442cc912b0f520a8c32885ed0bce225c27d9115003e086c10e88cf003601045a9804f00fa1ff43fd8e911cc63a0466a8cbb1866137c818852719be1e8c66d4b53919e087410d801b008232346498c89184a1c2c26f8e37010207ac2528c8e919f007c4678c8d191231bc4becdab1d0e3892467c01f009e01f43fe87fb1d6e398c7408c7f1b5632ea44bc49b0f5316641b88c510806086c1fb821d17f22f5c6698c9102461ea466e889719723b0c1628c7d053e3ea44aa48978f5233740278123003e137c03e87fd0ff63a4473184690c4e231c46747a9809e048c3b7c01f21e63a02397c14312ad16661b88c5f0b323144151840307ee1cbc6d882c512fa2efc3d484a117a22f64338821d04363b0c5e7802b08060fdc1fe84b71f722f545e090f705fe0a041c1876f17ba3aac3c887990f062f145ef8459179a162c384844717411dbe2c4876f17b61e948098bcd112e2f0a3d4cbd9043a086c761840307fa1a0433f867d21d62f2c17f804105aa2d4c3d787a9188d2d4e5e18bdd17a22f3c2f385eb17aa167c2bd855f0b122d4a4bec97d0b3212844ba510f97d6324c6458fb91815443600f802517e125f6284821d04360fdc2018db1058a3b0c2cc8c5118ae31645f3802500a2048c77c8c630a1231643388fa492eb17b428c496592ca25bc4b4830f132d25be185831312dd25964b2897512f942f6397863292eb0c644ba4ee78ce23bea6d8c2a30e5e14bc3194ce19dce02ca623cbcd07ee0ff45ef84590e12111c5a6491587a20dea2ccc2a30d5a1c8c2cc89150ca21b52568c023003e2fa248ac37118bd233e2878c188e2b010485e43a18b0a0e822ccc2a30d5a1c8c1fb8403058a197429786d2871732ec20183fd0606304416b8ad086e331441b88bc70716166438a801f0246233c62390ef1229311e4678bc718a20dc41c585990e2a087410d8ec30246142462383b911e2127c66d8fe1196d305e025849f182d311e00f83a51f6601f40ed8c17009a166c60249158246007c10e821b1d8608646648cb31fc2190447588f11d220ee423583a500fa155c0ed804f009a44a46458c3f185a073c0f4910c919f2f1c62883710716166438a8123119e142c2838c13012e012c7d987fb1cc6203446680ef19160b4448a48cf978e31441b8838b0b321c54091912e8e2b087410d8ec318a22fdc5f888cf0e2a2fea5dccef90741233e10e821b1d862fc462886691fc2127c4748bf31dda3e9238ac025119d16661c58c51178e1664382871517d22fec01188cf8a0e2fcc46790ee93472fc432d8ce0919f443c88e471598a21664382838b178e007c09191450a0e318a2ccc38b18a22f1c1b88599003e048c38a9143093e44ec63c47158cda01447eb807d18f20ee44788ffd095631d22cccbf717d2190c24f8bf30cda01446d8438ba24231445e383710546083c895838b17722fdc5fa8717225a44c42408be90c86008c38a87fd0ffe0ee4748887f11e21a54334866b17f6311c2cc84990a1e2fc42958529028e11ac2f984d7119e268a1c5d133227e17b42f3821d043644cc76184fb054619748908fdb043a086c8998ec30d1e13246288371178e44ac899838b0e2e44e289ac59b18790e2e10e821b1d86334466a8cb50e0a0e2a899cc51178e44ac1b8912f2286312c89b913aa24331445e38371054644848959133003e44d489f9145a1de450e2f685e70bd640a48238fbd009e012c6648c8b1232304a8a0ccb31fae31d289fc68f0436087489ecec3098544d65e382a318a20dc489091330d1e086c10e9135227631e476184c8a277411c7de804b19b6143c60b5135854631441b88bc7224244cc89b8c4b22420a8c6288bc706e244cc89a86ff225644e689b821b043a3b0c00d8041071632ec6158847003e23ac4788e9107720e9403c81db0b3644e21c5c01f071623ac4788e91077244ec7fc83a500f2076c2cd8c4087173f841c58cd4a26b1bfc8958fe7226944ee10d821d1d86006c0208c2f1ff230aa89cc21b043a30dc6208ec31ff230f289ac01f074a3ecc03e81db009a166c89a5137803e3fdc8238fbd108a012c02683b9074a076c2cd8c45226b)) (q (ReplayFast.packedGroup 6 0x7ac7b44bcf9cc609ba0d5c1ab0ff52f2616981e307124164785826c978b00fc2778f2297873e7c7144bc184360874038801a977f193c0188baf9e0e094a567c1e3010106ae4068e6304da03ac0d587dc92ef19bc7e9496b85a625da4adc63d0d29239e87c8cb491770ff43e448b7993e33547408c8c913b396c225486380e234ca430c6431f1d210e42b888c8f5317b428a47099e76239a2f0c4471801163e16a88611d01136626c85e0863f07942c5905e849b02346288be70232048c603805f178d0236126808d095e0c7a1b8c0310c9e0dc46d5456380aa399a18fc24d21d600d400e831f011a31448828be718ae30847fb8845113a3fc425c8c5c863f317c04684bb04990236126821b043a1ea40468bf518a222dc18f8919182a04641268bc30bda179c27d840307ee085c1628bc486e33a1c23442a39fee190c6be408d98a217b42f3824d178613ec04681270806086c1fb821d003600dc162821712b5023645b831f054617b448c808d17f21c24289408d98a222dc18f8919049a086c10e87a90e2e2f84090821b043a006c5e18bf1006a2f8c0468f9b17fe19ac75885630abe2ff43d38bf6811b00d45f18be907ee10045f7837706b602344ac431f975e17b42f3824d116e2f0c27d8c510806086c1fb8217043a0dc42c78bf519aa334c38290fd1a66006c1688037058a36b47fb8a131586210c054831e8b1f093410d821d0f52314412688b7175e0dc42f685e7178613ec20183f707fa0b14875803521fa34cc16883030b1e049c431810312d5218e65c8c7519762f044318ff68b1f2efc5f8437186e22b3c5e188bb043608741908bd10036007401a8bbf024e0a7c26f8c7d1c62163a5dfcbf917f62f8c38b86691d62157c2538bf6975f17b412684a90a212b3e5fa829f1b5922ee45d8bf0800f137c00348b7849a100c1fb83fd116e0b145df8baf05fe086c10e8abf003617b410b85e7007213ec50a8acf015e2f9a5d7cbc9175e2f3a5e8c5ed0bce17ac5f9829f20512efe5e48baf116e316c1268c5117a62efc5e88c5097a72f3c5e98bd518de0b5463f4bd597862f546488fbd19252f5616a8cbb19ba1c5c337890e97a72fac16a8bfa97a3313416a8c62979f143c62c4bcd98de0b4c6044bcb98de3f8c63e4bc9849a2f0c62d8c511792049c20183f7116e0b1412685ed0436085c2f3821d09f6256c00d4bc988060fdc45b82c518b6093462882a30bda086c2f3821d17d62f8428a801b007213ec5f88fbf1a062fe25d7c3f7080622dc1628c5b049a314415185ed0bce2ebc5e184fb024e085c5e2d0eb12b7023449a895b015e25525e1c03921d52efe15186ad07ee100c45b82c50ca22f125d7c4810bda2fac5f4899b17f226ec288499b9ae2410245dc29f18e922de1b8824c8f5300dc00d459988060ff410e82190226143c17f4371806e43aa190c48121f909362cc824d17a60c8466188bb18a244ac2f685110a263e6448c8c8c849b0a8c62883710b320c843d485ed0806086c1fb821d049a135445b912b117614442898fbf058a3b0c48c899b09be32cc5d2cf991911266e5f98f9917d522ee10d821d15a23b0c88648b7849a135462883710b320c843d482a30bda100c10d83f7043a2efc26f8bcf1d860b145d7424d854631441b8859906421ea432885ed0436179c10e899b049a2f2476184fb222a43f2003c02b0a5222ec45b8007101202ca126c3210b3217b428883f7080609341628c5105460dc42cc83210f5226ee3288bca933731442cc912b06e20c843d4899b17e6014410d821d13762fa4761910d17e22bbe03e87fd1d223e8c23449bb80a20a8c3288c5108060fdc1268023058a01f43ff887f15e62f2c5fd499b98a20dc42cc83210f520a8c2f6840307ee179c00f89bb049a25f4162899b09f632cc7df8e231975266e4cd89bb07ee100c12682c51586086c10e8ad788e2006a4ddcc510b320dc419087a9054617b420183f70bce17ac4dd82c5205219447118bcc9377266c2cc83210bda086c2f3821d1d8613ec5d2821d04363b0c10b8ac31436130400d804104b230b456b816b02ea26ec2e38aee974b166400f8c512256014477c80510b32087410d8ec3003e3144895807d0ffa3a442f685990bce13ec190895b028e17b478b84870c4e1444234891919112bce38585289337266c3fe8c51053e0a5400f859905460dc419087a90ca22bcc5d28e2317862f3663f8bcb8d5a2f1639086d497870a542f6821b0bce087476184fb175f3efc2884ba59d220a7c14a85ed0436085c2f3821d18ee3b0c27d8cb308d2192c6658715185a286c052846695e731442cc912b064217b410d85e7043a014463b8ec309f640d24cdcc51053e1664895837106421ea44cd8051009e01346458c77187e43ac69b8041195230b40f480809337314400f8599225601f2432cc7f195e38cc61944679d221f840b484668f532fe45eb8cc72256086c10e87a9227a31f23d4c051003e3e8c827432186e2317c2cc82a306421c2632886ad0e4217b42f3849b09f61b4a190c7a906423e6c1fe87ca86431a9c190438b888e1854575432198a216644cd912b094a17b42f3849b09f60fdc1fe838b08b2188c5d28321195632bc6538cb1195a137c3858615175d0c86190808103de3172190c2170ffe21945798cd519b21c24223832095e72bcc385871919c5) (ReplayFast.packedGroup 6 0x13c337858f00fa31fc3fd83b91cc623c44668ffd0edd1a6e35980eb18c2085c10e8001003a0094011872f178204a438b86d709ea037414a82c318de163c4d1869b0edf143c4aa46d797b231d2359c0eb00ea3184359876f0dae00740128023004223743ef851b179613d462b4bcb842e087406e82c318ea308c32d847f0ae2131a3efc07518c2085c10e8a6517ce03741618dad18ea308c32d847f095615dc5ed8c8117963bf47ee46d798c2085c10e86d717d22fb408a80d717ae03545fe82950586227c3ef8dac97db2fa436b90ef17d92ff626a8ee914c92fb66308217043a330c2788bd7026a037460982950586012c63b807d108234ea5f4c6d702522fa43fe912697d304a463085ed042e179c2f5821d1d223adc5f48c571dd2135406e8295058634ec877902897d304a428d807518c217b410b85e70bd6087432d84f508fe0374263856f052a0b0c69d902919020144336863f00fa3cec6da46d798c21ab4007803f007a2fb436b84d5018a2fa47488ee91966299463a8bf982521c5c7eb4bed807a003c14a80c317d23adc69d8c4a97d32fa44518feb18b12fa610e821900a2013c0258c8b18260bec08946d7807a00ec01f82170432036c08a86d70ffa01f40408051009e01340ed8cb3185a31dc6458c3f0c82415c8818ca88daf318475b8be91856450463a86ff0c86095436b83610cb232f25f4ce910c8243bc6168c7720ae40c48048ca919961e9c662476f98c2085c10e8c9d00a21dbc397807d0ffa0ee47488eb711e221445e280dd223e3d2a5e2c4d509ea3ba464d485198c20a541618d3b18e11cbe10b821d0e5d1dbe0288c61042e087408a876f003a009406b84f519351dbe08a8c61042e08743b780d701aa135427a82950586326c7748c71113e1f7e3f78d3a8edf04543368217007a31c43ef803f1936447c3368dae8d6703ac63086b3022a1dbc64e8ca500a22f1400e8850978b17b45eb851090a319b46308217007a447c6388e11193e13c43efc0db052a1f7a3b7c11518c2085c094876f00a219b44288cd509e22f5c06d801d007a0a5463f87df8fbe34ea428c66d18c2085c382885114ca3c8c06d801d007e00f414a8c750c8643b2428c66d00a23cd47f0476f98c2085c6648cc309e22f5c5e280db003a00f4659829518ee3f8475c8d3a8d6703ac10d821704321acc3b7885121de3324334870517d23f8432088eb11e23a441dc846b00fa02042ab8049009a076c61f81cf073e32a40f48f8918592fa6630821b043a32cc01f801b11ba01247e94be794ca085c10e895501ae037409a8bd1858636b2532c4f109ea32d2428cc610436087400e8003004a008c4d188dd10a241e44aa48dd8bda085c2f385eb043a40a446e8cb29347085c10e8cbb11ba31fa4aac217043a304446e8c088edf03ac6308217043a2554397c01d13451ace0758c61042e0874359866f0e5e32743b78efb134700940118c9b18e2237627a88b985860372397c72f0d651dbe00e8efa8e5f318c337804f1dfd1ace0758c61190e322c64987051fae2f6463740eb811a09340248c3101d601a403386b30e5e1dbc6438beb191630e4649801f0cda388c03e8c8d0ff60ee477688f111de31042558c8e8edf023407580690d6630c4397806700920934337876f003e2fb45f98be511722fec8748f0d0c7e2fbc3c78bfc8edf19bc0468049049a01f43fd8e6320061dbc16a8efb19391dbe337824d1df63322397c08d009209346518bf919221dbc66e46b381d6142c04680eb00d230c412686b3198e2fe4648801f1f311ace3978c610d5a0234024824d0d6619b477d8487221a007c452865b17da2fd443f871711ba14a2359cc31011a01241268c9d19861c5c35948b997ca2fac45c8bfe8e5f1cbc00f8be68e5f09340468049186203ac03486ff0d66268c7cc8c908d67331c5f9801f1fd903ae618808d0092093407586b3193a304c5f98097003e3ecc3fe87fb1012203407782d71992318432e808d0d5a003c126826301e20a5439188dd01651ace0468049049a1cbc33686b30cda2f8478c8c46934719b41268efa92eb19e4463472f98c2328c60c8bf91f723374075865d186217b439787230a251cbe35681ad8bda30a2075cc31011a0124126840307fa08647888ad100fa1ff43fd8eb71dda25d439782d105fa0c0c03680eb194631f45fc8c191886413c14f80970fc2189c53281ad091503ae126808d00922b4403e87fb101a3bb4788866d0916268c6048be9186e025c07581ad0fb9268e126808d009201f43fd8eed0cda122c40687fd134630345f68c3b012e1f840d680ea93473f5c3368c61208e1c5c78189a317e925d66638c9d17a234ec63b472f98621cbc4ba496198120b9c63f4955993a328c65286691df51cbe6188ad1049a1cbc64e90ef19451cbe03a8c3101e23184391824d0e5e3c441268075028625541878960988332446498fe1191106ae60a8c4117ea3234623801f012e0b4c0d54c479f662f9a618c48f011930a6369852f0a252fc68878c8697b300f45ec4bdf808a3b6a5eec2bb04c1002e00581b097b7196c63c85ed0436179c2f5821d00862f0400d902900da19b461b81e50b1623bc4538eaf1d7e11fc27684c697b31974161826297af13c479148d1806e3b6a11dc7711fd108e611c823b11a12f3e44a82d1179d2f562bb912497a7)))) (q (q (q (ReplayFast.packedGroup 6 0xb643408599041e0c0c13f459b8d6607a44018844841f085c007808d007e00ec107859918c2166c39785ed0a2213c406d8295007a007462e8c211896386c62b472f8bda04d4288459b81d6083c2cc85ed096e14422cccc610e5e03aa16cc59b041e003c0468c6101d616640078c8b003a324c16c86712022302a397c00f0b3202322cdc20f001e023463080eb0b32166a33bc6791235166e134801d001e0b642cd8c1315c2306a2cdc04f023a01f43fd8e631dda3a0478b8cc885b3100c1fe82ff011a087410c90fd026a044a107c00f011a03ac16c84a1094a013c33f803d007600fc00e800f18c21944107859b184630bc094807d177e1ff43fd82951d22398c7148e8109aa3efc619459b809e00f400e8c610b361ff43fd8e911cc63a0433b81290e5e409c2348c7919b613545df82951f7d1cbe01e8c610c9e166463f46779b5a3dfc668459b80fa3fa40948cd08b33194435687210da6034436a420f809e31846158c75196a32dc10781291fd22d4c81187fb197632f473186ad0c721d2c65f8677118e143c60842d981d61284075867f001e023401e803b007e31841fe84a50b3204a416c88cf0f561f222ccc0eb001e023401e8c4d094a00fc00e85990b361cbc0f580810ffa20047488eb710ee1dbc6538f7f18e51dbe007808d007e00ec01e82d90bd6179c2bd801d0ede31d42af903119021e741fb83fd0bce11643118c85088e18545cc476f86b61acc7138cbd0f3a4074660472f996e31e465686d78c9e415a359c64f1b511a6e34d892502da24ea34dc17502de24722cdc5eb0bce003c046803f007615ec33f8c610806085c1fe88cf1d1e218c18189f712ba24d40b6817512420f3c4ac4599801e023401d8c2085b332d46178dad195635d4668420f83d632dc0ed81dd226903ae62f80eb18c2085c10e86b30d36083c00e80250046299436b80dd092e2f42107c69b0d6603ac2cd820f11ce12045e0803f193232d2107c0eb0d661a6c2cd820f178200fc01d803d196a326c65d870511ba04742848c10841f03ac359869b0b36083c10d821d05b23b0c24b8dad19aa327c64686430edd0b6664d8c890b32013c64d8c11023a01f464d90f50fbd083e6308a650146083c10b821d001e0124038806b01ba3c8c46682c3022a125c63a807d177a322416c8c108b371a6c35980eb18c2085c10e84630b361cbc007804900d62334278850717ae037408a8295058601f45df8c71179a1f7a466cc9f119a3232397c59b0d361acc39788e78a0e323402789770a0e143c466cc15023a43cc466472f8b361904231869b0d6603ac3978c87193e013c875803b184e40e424f8ca08e5f166487a872f00961f7c44bc11d00f91f7e3fd83b91cc623c48018c408e5f302c397876f809e23f22ccc0e10b321cbc08a81350cd21c14646804f11cd166e34d86b301d62f0401d859b18a204743b78c2f0a12300a3b7c897022a2f0401e80710c82318410b811d0e5e1f7c334870511d623c47588e911d6e0ee42af895517fa01fc06d876f052a142469d8dac912f143c2838c9f10a3047460a459b81d61acc5e0803d0076190434d859b10a2309c6178fe10a0e30ca428c6b3178203ac01d803d0c82166c34d807518c2085c42887fd1d223adc5fe88970a1e141c6d68d3b052a407a4bbc507193d225e20183fd112e0c0c4314897890203843978fe11d4121465e0803b007a19042cd807d0102012c0f5876f0a1e1f7e3978fe118a11dbe0258c1718291cbe2f685e70bd6440475d469b8d6603ac34d872f007e00ec01e876f0fbe314438b88510a1e237432086990b37003c10c88eb11e23a4475b83b908d601f4040804d03b6255460f91030b36225a4aac95521fd237610c8c751856190c65d86690d2a23ac4788eb707723b8c0408079194e076c8818c3c90a31c5c01f87df007a00ec63088dd18ea30ac6088643009601f43fe83b91d6e23c412a869506c219ac3348cbd197e214465d48dd8e2e00fc3ef803d0076146c03a8c61042e25dc77484d50296036c14a89a30ffa0ee475b88f11a763f847fe8c230cd640c446e49a380fa012c60349778432227c748880511d601f40408ffd009601340ed866b180a30741d78f6092ab05bc12a48dd98fe320c64088518d5a1d2c32c8f0e8fbf318410b81150252047c64d8c0d0a1e329433487031ffa23ac7488eb7178a214406d476f8e5e003c359876f022a04a408f859918191dbe075872f0076003c34d86b30ede01f4040804f009a076c6128c390b3607ac647476f81d61cbc01e803b007e1a6c35980a3077223c43b788dd009e1f7a46ec3b911e21ff47488c61190e32246208c250e2e1ab434190311ffa32543358659192e1d2c31c47df8c861ff475b82551a76103c1dc88f10ff6398c107904112ee400c5dd8703050e0b64821476f98ea31c463786410e2e19bc34a472f8d361acc0758c61043608745e0872f09aa13d446e876f0fbe01f43fe87fb1d22398c5e28ee91912233400d806b12a91f7e10d821d0092006a3b7c0eb0d361cbc46e86b317821f7c3b748dd98c2085c10e8115025203544288e8717891f7e63084f509aa1ff41dc8e9111e22f14774904119111cbe3598bc10d3603ac10b821d01ba3c8c14a81150e5e34ec42283b90edf01f40278c4c8e5f3c8c08a8c61043a085c06e82c3052a2f046388c6f0e2e) (ReplayFast.packedGroup 6 0x1df47ec4bf18b8e42b25f7c60b04812fb62978eb297d714bc27f4be9887610125f3c03d1a951c0620e870097cb06bc305823e97c717a427c4be1831e15fa5edc5c5032a1e025ebc46f0cc91e06236857e84ef18e4374827707651dde1ff82cc8dd31ddc3c086388dcb1b94374863897a314dc3a14bcd891a16922dbc02d0b6d256e337895a9797013c88b4bc98052442a5e3c0571f852f163368db49787015470946d980221b622ffc7650bfd2476265891c90a310d442848038c0e200a190c64d064125be188896e92fb008c4be4bbd887a42925ddc553216d2e9630590e680f3008403c4b53882241ba1d2c01f07492bce0148e2495df00c46a94ae1805e3d6a1cdc15b07351f9e01f8f7a842b08543f34153842a054a3a4c7bd0e912b46209895694cb00c471449f780ba41424d1c02f2061262e0fa90a092ef018482e496b883e418a380c60320d10b5e380867105ae1aac3704961883208c2133c65d04cd0e9e32f83a692bf01146a6495d808a3d1a4acc5f50a3a18724abc5fd21c925562fe844b1cea439248ac451046602647524623832608d22ffc345032a24522a0c5ff0a82188a4a6c40b062e112233bc5fd0ced24ee21f81110489247681684fa9237032485a48e7834a188246ec77d0769233e30385f70c35233637687d101bd06860d0823e9173182c0d3823e916f16b430f48659cf61122429c31b10212146197845c909b040472f48038b5239c23f0c4430f8d1f7e3b2908a8f831bac06f47a985fe0c0c04c90788edf106c83683788edb1bdc3bc87c28e971dec3da472f8ef61f0a2f6c5ed0a291c8630282328e331bc431c46b38a6213fa33bc0a9044d17b6797806b0a21179e22086ed0f890eb63bc83ac872f110c06f87c70dce0eb2133c03d0586099a1cac39707d60e522f0c0230c863da22dbc56106c205da2ccc03b04523e743b6458f809e400a296ce911d6e22821d3c043074d1006018864f08d50f2e30084cb1d810e26030815503e60752190c36104a9093602e8e10841f1c4c34c41ab8a5e3d3a075c389059d023630a8afc800b03ac5e38005010e02348754005811a43ac046820f18c217ac03280630112017c03085a1079609340d58f230a5a13d4190800487970ff420182fd0432255c490894312be069c61d8c3905a63012190c21d042e035414a8f2309aa3184296832107960b6632782d885f7193c01882fa841f1004253820e8803083c25c8401011b003c019808c8a5b085c10e82c301a910062f68ef521d50f2e6598c891eba30421e3c05d0ced0b6601882d8864331c464d80310b310bee81883611ae5083e0758bc6835b00c43278252835704545eb824c81d703ac0d584a1035906ae0d581ad85f631620d5c20f043a086c00d81ab01d6318424d820f17823144024806b06422f640d643218cfe194419041ad8e5e0f1c0d68cb5116e009487943c7842e087463f8cbb00462efc03e82950ffa03747488e2a835b085c10e870b035a0a5406e84d5078e3a046d9884c878f31bc6448023220e38a20d6c58f18de2efc64441ab878e083c62882fb011a09340d581ad00923184075865117e6007c03e87fb1cc603c40348c8b1d02445466443c7841e314417d808d049a06ac0d6804901d601d420183fd0cfe2f04037806b09360bf40a3910d00fa1ff42db83c717d62f945f08bc917dd0f1e20083fd076208641e38c891872302c26f8097129a214c4c543c78a5a0f1c61e83cb180916de63088cf0f5114b66538c0f0797137c4b543c787fa10041de838917920ec460884df131506ae0248cc3178201bc03581aa86431ab43598638835b3bac26a808d0092093417d8c5101d6318424d84b117e6331400f807d0ff61ffc731887f064206b40348067191630fc1e38ccf0f823e4c66643c78e3214b2190caf319910bee628820f01d6318410d821700a20bec00f802106420f1c126910d15a22f8c5fa84b11c662fdc5f781ef01021fec3ff88011dda21fc43b8f8717fe16dc7fa819f09aa0d445798bfb0f8217841e545b781d60f1c17d801f00422f8c88684b117ee01441268ad11c662fbc0f780810ff63bb47c38bff10023abc7318c61041e0c845fa808d18a2155c2d985b70b1618545f28c0100ce01b43e0874a878f0bec0118c4b17b23182190c023004a085c10e84ad221a31d427888b885f7014410780eb18c2085c10e83c705f60c8425684f117ae04d406e8115052a0b0c03e87fb1dda25845df8c1105ce32ea190c32105f70f1c2408c5118c203ac32886ad0e421b4c36a84d509e213d414a82c30196179c7a782fb0ede04a46468bc314c91dbe0288bbf17490bee10e821905f601a4089472f825221422f3c0511b5a31d40948aee878f023463080eb09020f1c0d6806700d21944356872100a2093403e87fb1dda1b4c028850b1f3212147758c390b1612c464741ad8ca21ab439081ac878f0144126807d100221dc3fd8eed1cc61ff40468c51041e318407586510bda100c1fe85e70bd61cbc181874b0d0201b477d86270ce22fec75d8c45209e025c4b087e104ca054413e835110ca0e0c0f183c68e9712045f890f520a11cbe028824d00fa1fec731808d00d2318c7408c4c8d670ff420085eb0ee61f1c3ce87548b33318410b821d01ae035426a8295058631c432782d988d23a1c129420f98a2003c075840307fa)) (q (ReplayFast.packedGroup 6 0x11661a1842d08b108be3028185045d40a63b2907c9867107c61946238c06107c0668622a04710d4124501f882e41c280ec91d0da90d8e2048362845f033c1174ef3857e0cf23bac7750aa2167a706cc811c1a006a343c6871de5405641b886d198d4026143840f1029059620c8164998f0d0c1e08cc6a0070f1460f8b5287230d0c2128f2321c20e42609c3bf18253ff621e8fd30de21f2a7cec77b1f393fc63be87ca991f10f46474fed87820e4a7ebc42b20c93f4e31c86e90dee1f2a7b7c7871edd3f463a98553069d3f0e3e690669f7b0d341d94c2b881a30aa7d4c3c51c4a2d4a7d1c34b07693e762dd8f6c9f371e1c7ec4f93834e07c2482c67912093e3e06f82f51225054e0b381528d8710f43614c7187e60ed24abd09518e2255a1abc35705513e2672d8be49f0f10f43be8df09cef39dc4154f7f8fa2333217cc4251299027617c809c9ef709a41704f618b8a1eea7adc27505f93d1e1a68f218eba3c827a1c03704c91d0675f85e91d651bbe37787409e7f1d843dd4f35882217ec0ba82249e4b20a44448f23884a112a5f2c42d17c93c66414822488b306bc3058393211208fa195c32b086611623adc7610c710dde01e803b06ed1d663ad862b0eb10aae20582aa99a33c3466880d89e23123428c4f0f86f601041bc4f0d802a003c06c4f078b9a1322781cbfd006e0dda77fc2ef0ae504460888efd89961bf477cc52f0a293bd632b865306f93b7e2468cc09db7196436d4301a14e0c02764c5b90a963afe2368e9e9d77196436a4bfd86ee39cc13146f58dea2ff20e4c54b0b7218042368578838b07240e2801a8df71bec03682fc9d73180472e4ead807600f41be46fb8df60c0a149c6011d81027604e82928323181420e81909d43154c2f74e878816113273dc8371cef208c0f84cc9887633220cac7650c060652739c3770cc20dea6e8c6331ba12fa61a28be89b53182c2d58da8832b065472e483b90760fba738cc7105592fee3e68bfa9aef14c46bb4e6d87861122733c067039d19f621b867c9cbb16ec72e4e378bba1652718c4370faa42a2715cf2f001e3d12714c4dd14c913e630084f88fc71f8c03f4cb78a6e32da33ec7d7195119ee33d867c9c4b39d42254e218a92068630581a09b6717ec6d94e1b9e5e003c7924e139a721f22706c1b9048d23b647b88ec9b6b17ec2068db382da089237dc6fb05020bf26b9c1bf1e7d0d9620d83651ae536c621a845a9b5f02a411147418a621d026d6c5510eea1d7c3aa46b58d8e1ad431c4da98a9206826cbc0df0f2a30026bec5c30b490ec61a283b09ae70ad42024d6f8492019c72f4d53990209126a6c061039d15d62898f4f0ae919f633e87ca9a973b7c79782ca9a6712342884ce380be024c008811299bf3d846b74cdd8dbe350a3e4c76d0e321f2266dc36708093366434882699af058c1044cb1849232c472f4cd5868a1df41d94cd380da245a3b7c25b0edd334600981d4999f018c1404cb5888232d2666c77d0fc1332e231856499931e0c0e683b4998f06941c94bd18dd62f425ffc60317fd33163758c888d8310f43c386c09987034c27fc60509fd330647a85a0997f1f4465446c38f0e1f2a360c6eb0f9518a636186290d8132f635385cd0f7532ee3b2818f06f932e62e6820c996f1a9c2634cb58df21bcc61b4cb38886428c1248e5f019a32c60d98c80872f037c3718396995f1d946024c2d985a1682656c48d098130ae62c86768d1330ac34482fe988f110c6234cab8ed23d52654c6eb0f91329e2068676994b1bac2f64ca38382124624885a49943178c2f48500993f17341044c9d90520c5c64dc88908992406193828908821bb42f38c2b0d12240264cc6ed01bd30fe37e8c3e992f17c47344c95851a1012649c41b04b61d8c1bc4c9183724052647c7cd213932366408e5e9867034c6194c8b84b61d8c1be4c898fa215ca643c77d1801321673b883899070cdc3a04c81821a3d0a63fc7d11ea931f63e68f5498f316f42a58f56821f10bc1204109821e042263bc21b068e39b2085c6a50ec61eda082c10b020931d612c818b06f906460c890cc97df039c2178bee98e742bc638c85710591cfe29e873e98df3cbc0078f2c98c71f447aa87730a6e1bac630c6a70e761db436342cd88361b3412d82cc98bf01b413f4c5b82fe064400d4c39887a0d1435387d11a7215cc3be8c390dc63c3c1d94c599cea113262bc1bb127531463008c06989b396c2264c4b9cb60902623cead00d2397a622c5bf1799310e1ff83f506f10416082801a9883092473981d48eab0d243aa4825904a223a61fc44118020a24088893b1d560c1a61ec77b10e91ad626886b498770d1c00d4c398ec61eca61bce6d069218e25f1c60108da2f8c2bc4c338c0a08d2618c18f180930be2a38594985b17a42884c2b85fe308c1814c29851e0c1a613c03f099130862288c2104651e2e3c58404984b00f46cb4c2380d20a02610c03b01b1307e73a844e983b1f443e04c1b869210123bbc77706fd30660368eac982f096c1644c15913a3a6a609ce5b0891304620d83651c19303e01f847e981b00640ea4c0b80c609ea604c7cd1d2d301e23684f8980b11b4601c5c70afd300622187ca97ff065411a4bfd8df218e23c0c7650f012456301891497f71df47aa4bf78fa23a5a5fac28d1c411e062e2878097e7) (ReplayFast.packedGroup 6 0x14d62e58534a25744ac1fb42a185420b628ccc0a30291465e26f84dd1a2546562149132a327109c226512fa25e187a4abc41312ad46162fb9184a3233bc472d90f0a28b10348a2518f8bee10348a0518d88ae3cd28c5c1af1c41425e21b9096a313037c3c98c00a12f1f5484b48338b5a20cc77851838882460a6dfcdbf08953ef67de88d6a30f110c18248118bee204289fc16f227d461630c8e8d07ed20ce4198618a26b10bc89a4be18eca17245f04fc7866a3f1a8c1c6ed0605460630280c9046945fe3d2857ea2fb110c86950ab8c0a42aa46ec345087a23728bdc435213d452e568912b9d1a187a88bc5230c39335621e8cd4984f024488b47d383461882095c1a303ba0914070812a8a6b14d43e946498c92452a198c41706612b66304842d22550cae20a832a88bb105422e439d8066309a1ccc39d073128760b7816b143926de56c8a1702da26da8bcc04b023e01f28bac04d22e92ebe0288023175d45de3218694a2eb008c0f1807e99eb025c08b8bc68b1b373467a811d1a790dc626f837089c7191c271458b9b12361c30a8d948b1316246c2858d1bd516262c585891b253e7e7cf8e28a2e7190c5e25171806211aa5e0c0451782406a476c63d0d2223b43144f3b8cde04a438b8f3a9aab01846aa516f809e3c028b6c2d50b1d383e091804f1c1d39fe7b88e7f1dc145ae02b8fea89c700ac27147e983ce1fa28b4c3830b0a0e228b3c66d1f494596028802103d201fa8b1cf9f1345239602e88e49c5b01047165161809a078c7e5515f9fce02028aec0250b61456e465807e86eb0dd41334fa780823e9a800d0011fb945664548fea9e771a5479d91389c2f385c7f45157807a0ae48aac1331e59454e31e8f6897ab01145ea5151803e049403e514f8efe167a8a6c1ed0b651916322855d09ba11928a5c2a104a51f6e02a82d31e010cae3ed83db065545264d386bd1339451e3208f4a9b4318046d085809e0319bc780514582da39dc6d95143884e0c4c22683e705c5450621486091bd137c621b8df0a27f069474d83c11cf53af62658ebc84af00b43268256908321047134fdf803e3f7a89ec02300f944ee0f2858b0b6544e6027807c984b0ae461248178856205a78ac5850f3319e478a47918f221e646f04c5998b2395289bc5e90bca15e26d8cdb108be105c19d500b8aba402a22bce8d0c3110c621883d508ad41060d2842d216d0046008800f011e410289acb531f2e22e2899c3191d0d44be38e87f311b544666df861e8f8b11043e250df8dee144266ac3d119a936be2fe8dae98730f4461c4bf18c062fc25edc76517b53dce01191188db3085c36c4851881a44ba2ffc41d0bfd0c8601683208807105c42843f78822437a002c403000a1adc1fb82ca891301742444239842608e252ac0311ee524b6033892c94a729542d48a52a263104c1134fbb83863eea897c413165d32ee1ee8cba82c305ec0b0507d81ce41f2778c429117125ee2148ef0928f25ec4a3512d81ce043a895d0c90c3944a65ab85a916b5449e5ce85a91745340655d8cf18b522ada674c609104e20a472c88d70482048430e4ce599e2339467481231a01303e27a8c0e8ccb1d8c12d86648d6b18e414686b4a24b10346f451218bd217942be511f8826089288ec4d30a250de61fc83f106f1445e0c3820c8a333ebc28c51158c3e444e6df844ea21f1734263510d8bea2bd278dc4151e35442e2fb894097ff10745ff503d8a9e40f25f4c21917d1255620989548eef03443bb84fca20f316c22851058146440e2068226a20301446b54ead9d5a3cb287fc9290b5e26520b0c55302c143f62f98b9c972f102c54049e79cb63a1a4f2c9e713ca16b45cb49e78b5e16a44f349b9937227d487cc5ad176543de2d489f8a1eb17dc2fa85f314a51dde0228776a1e7068c85b50ef815227fa11ec6090fee08f2062c0c5003540f61a3903c959b10bc5664161868e05824bdc97317ca25ea876c5f70bea2962875c5f5133943a6008800f0225439e2fb85f314b943961f887caa1c32e045f28ba29f7b20a45684c0f8cb6303a3c2c43d0f0a3ef2672c11d02323392866c40d081628ca865c1af216d4326419823ea16f1824864823ea15b02ac0538a0884e70d1413950a7831605ec6404777883600fc0218776a13b251484e43b180ce01a41d850a58bea2ac2850c5f5172930ee61d8404a13b29dc542830d1295330e36785311985299e4a18a690622299a390c0c90e41251684e8a710622251284ec30b062e251a845c6090852422630e8833048141f621790faa0f3109c7438a80a0df17d42f98baaa0db182421490caa0d317a428c5065881625c24e3c311062e271a2c8c6070b21303600a8c0c92d7180c4b550639e6a3e5c5f2505d802e003c0cf475b8eba1d6a82bc4cb019614cc7684e7595a239d474350518202244a4abc0af0d7a255a822c19b1ab941062e48ea304190ac61e9845e82cb0ac40b25035886a213280ac42d202940c63288e7c8b3700942cd4e678c0608ca0adc15b080934d600c8e66902f0a1c40b43a9819a0e8e0c2822c82b70ea40ad42b18fc210646d8844304920e8c6b7891301be085c0ad8405013a0ac411683051d8d33c66868cf1022e34d200cc019002e044a6a1c50f0a1612fa3b3c65f0ecd1d462838d4282b7056c3a8502d870a205a3a8c751069d))) (q (q (ReplayFast.packedGroup 6 0x86c84780049edf0fdc74690229e8710346ec4af78eca32f23ecc7d10b9232241eb877d0dc61b9c3ad87b48723103444388891cb220a431081e1044903ae204839080b3016407545198c0214622e5c7d90b9511c630284708bf7102457b42238bf6088a775c41522f5390e0278fde9bbb070c7b74d6f809e3a026aac0351aa923761e888dc99a307d47d3425786c2095a663c6571e852fd63648bf4988335bc6204c99809e4122233c02f08cd0e461df8390981b30346684c8d883a441a35ac6e50d69258621e8fd2805300a482747df8b921f7a48dc3dd2051184e2168cc6872f1f441cb40f18a660f2c078821d04361254062801b08f63baa2e7c18918650f8621491a88397258458081cb14de246c4b183e10be62bec88685f7144617442e78c8d138a16b464c87d50c2532664e28a6f15da10a477887011cb22b74443844a991b425c0c48aed186610a4565840b062e31342268ad3110e39645f28bf315c531e621b87d5060925862f98afb0bee288c10b83cb2219246e0e58a6f07c217cc57d910d0bee288c2e780c91d12246c5ff8aed138a2b744a6c42908120f1444e8af703463e7458041cb8bee288c2f98afb221a072c4b190ab0e42064c0c083f11919072e2f98afb0bee288c0e58aed083225320e5d10d0bee288c22181cb138a08bc65841cb87c23074582831d03962384448844f1ca60f1457191b515b9072e2fb8a23221a17cc57d83e1183a2c1429182170be2187c45b85a716023e742a581cb1d7e17bc308c4cf1d490f86306861115da0f848db46118c221f342f98afb0bee288c2e88612929b10d448a461392c227143098a6f0e020592309c437060a2c040d3861321822b8a309c437060a2c0421681a10bab1da46f843e1a21a17dc51183e1105e2b2a1f0c4450f9a17cc57d910d0bee288c2ea85d30816430430983e107ba32645808c790e5e1d743b086e487c3111438083e08c271f348608ae3084a102c30886130be62bec88685f7144637744e283c30e022b748f58449129a0c24185896315a6150c37685e71c861e5c3a151eb868610942ea85d3110e222472c900911ce2b4c4668a6e9bbb17240c48c3321822b8c6ee8add197732ec4af8be09bbb0efc6ee4c9995da2b8c2128add07c20ef41eb891b15c6258c1a1831705f2304c4448a6f201232645694dbf9b7e186a566c429159947a6220840499c300a46708252982710a46098be4a3cf1da41814c4b881a10a4304918f089a046c6254c59881a05d462c51e5881a31628f1c82911ae25628f0c4110ced46fe24691bea3bf10248e94c85a392039c64245fd881a17f411251dd8ef647122a0c7d90a81476e14f8aeea3b3182474d51c3861611228a4c79b0fc13fee2d78ffa980f109c6ec45198a7a301a282c5050a31448e30581a723853ea62088fa89c3b0d6c77181ed1c393fb61a18fec86070efc22c42fda29225c206bc30322460bf200ac015001e035a0d5c48d0355227644e823ea3af0d141e7837aa3ab109c1858e74989b10a41888c4d2259474e2fa851f228147460d385ad216d473e0808246848b10fc07f8244a39b16b430d49159cbe35bc48a51cb8c0e3fea0e3c553038e168a811c5ad119d1cd681191bb0e694726304912c993b10340538c9d22613fce1e291c29df312342d045678b52152430c8ff30acd2e7e14482fd1cf22e7c16246dd89963be22bec57d0dba15e28e3ce590c4147162a58f58968b3a5c5a251c3885239ee73d823e9b53069c6d447198dee1c62160c39f18150ad615a82c108092ee60118129177147060478089003546fe47a8f588f071e0c0e18d7ca37b00ac2355109804a013c88451bb813200ec73051b99cbe0fc411951b7960618de57686318f9e2c1213bc63507a20d1431b863104ed46d621d877d19aa1f2c48c8912983f0c5c60f90c49d631ab436d4d29805a1a5475888eb02de34a28b8c64f0abe45c244bc04b112d1dc63278f650ee245c28d9c6ad0d0618e2864cdf31a8a047c67c45cb8b961a9c3d84ed78efa3b5a7fdc5f30c3511c623880cf09f53cb630490c90c3113463e790b687331344378851484fb1a14177839904f9368e09a8f2c857b19bc027864300463fec13882bd00fe0f046d1902e857b190c15e4ffb8cde190c7fd5155857e45528d8c04f209233a28d7c11f1df546460208d50a2bf01b412183ab1d5144f638b812922bd19ae3358d22847708ec81350f9826608ca87bc05b1c213d96011804d00fd3d7e0aa81f3006a14b27adc03b14a93c061df8f22920b2dcc58d86bd16f91cb60f789048dab194439686d49abf197c3db4cf395e61dc48a84ce9809e44f216fc2df00aa3c0264dd00911112f1e336917695fb10a420685f7044e20a46748c9a95ef0f148c8422382da088a1d8c31d0a4637a21bbc43905120d147378c77043a00141bb801b07623d6a50ec097178d031605c80c493d303047b249c19b0633cc0ee8d5e937b28744db45ab937a16ac87c8af68b5716bc2d58afc937b26f487b89c093cb27944f44b9f8cba448a001cc5500063bea5ccc0131ebd27a65cc8b9f0b5627a28d6c539099146ae0fc87b8a3530c5c74351a781fe435288ac523063a44528d2c5230c3d36766ce88d6a3470a241928302889710241e2844aa343370c70182df1a89466e2a2919aa33f069456c519d882636ca8cdc6a70e85) (ReplayFast.packedGroup 6 0x352408a87171b360b4416088619e2e370a391cecf04c901e624e80038006351402f8d6719f2008403c87231bd6142467c8dc3009e37ec6f9812900fa1fec731916d19c11c8e67c80791b86359c010872322f637ca391c7231ace008402f8dfb09562f4c6fb472380be37ec0018d450c9236e46b3802100f2370c4308e030cc618f46ff84ed0e463f6a430c66f009e011416a88fd1c1e18f468b8dff09ea0b0c6d14079800635144cd805f1bf61c147f38d6700f237cc24b84ab1bd637dc0288fe880f300840948ee700f202046f58d9303d23f946ef46498006351402f8dfb1ace00b416986431b86218467c86491bfe196c47b88eb1d6e3fdc69d8ee31a2e0a546ef803f09ea368c7588df30d26380a47bcdfb11ee37ac8b98bc71be61c1479b48f79bf6143c47b464985a6370c6fd802d0e1e192475b88eb22ee19a44cd48619bf6218475b88eb0c8612bc6f98bc50ac521867fb8d3b0c92345c14a8dff09ea3d9a001c05f1bf6000c6dc864310c233e424e84af1bd637cc8b58f75178921860018db900be37ec6b3802d0096225c82388610ffa0ee468b8dff1d6e23c432d84f51a760a5475888f79c0619a4382917690c3000c6dc8d67005a47bc32442d78a0e37aa001c05f1bf6359c0018001004e008468b8cf910c2198c0228c6700c62f045ec8d4f1bd637fc3428e0305ae456447f40038cc6011402f8dfb18ce000c67c88f700c62f046a78deb0d0a015c7018feb1f72229468b88fb17b20b5c6ff48f7800633e402f8dfb10c3370c7f1884f115212748b58dea890f12bc6f9400380be37ec6b3811d00e607a40ee8ddf1b26000c6e18fe3109e0ee489c4003873e3f94036827b050237ac1688667000501ce0398deb092e44f46f94073a0b21fec776804b1fd5017e78588d300be351402b80731baa359c09084868c531d6431488f71211121e2408c67096a12c467c8df700423e640f58dc300f61ff43fd8eb71dda121c24286270b1201b469b8f1d1bbe369c6dc4073896201ca3f3cdb71c0501ce03984b519f101ce6fb805f1ace00840f58073095a351403a90c91e160936025807b0ff63bb478b8db71b863e1470140739ace37dc0f5802100be3514025807500e6364c037806d1bd6370c25690c91f1901ce6b38df703d6008402f81a300ea37dc126849b00e509366a2804b00ea01c42568deb0b1243247e0405f9ace0934033805f00d601a46c98cf91bd6370c0108860849b1f9c24d8deb12b636e425a8cf918ce3c746e1824d1acd256e4ad88d2977f1e946ef495b92b6370c6b38f7d1baa00b425a849b19f237ac0948ee713372464701495b85ea234e2568df290f747cc6ef4861863e1f9e2588df685eb01746fd84b519f2008c2588df7009e0bd43fd915100fe3f7c68b42f580ba37ec24d82a59ada37aa126c04f1c2d01761698dd500ba345c04c81330fce37fc386824d19f219bc321869511d235b42b1424d80ba345c1698dd5026602643f38dff0e1a19bc32180e118ca31a4027802312b645bc47588e911e23adc73183b91a760954138807f054a0a6c1a1842b10f6410c436824d1fda37ac0f2808d893237da02ec0e105a63194634805d19f2013c09288612361017632182d31baa04dc01c849d1bd601747088e0305ea12cc4698df71bd601743218e111c06146c1698dd51336377c0fc872b0b4a162470586250119266e33784f31a62359c0f98d928ac712746f542d385a633e44cd8deb0ac612746f145638ac62efc6f945638ac635144cd8deb19c2158c6a282d319f2266c6f586730e160dc468b8d1f095237ea670c50f1c052efe2b18d451336212e2848dea8ac7266c6f582d319f2158c09084a31be5158e01885631be6340c6fd899b1bd60b4c2548cf88ac70b4c67c8bbf1a2e00cc02a899b1bd6141c09e8e030ce63a044258eb70c9206b46ff829509e2036404a8562977f0154327899b1bd60a7c6d58119012e20fc6708e6309be3a048f642d3a3e237ec7ae8de30c9e008c027899b1bd60b4c6a285091be604a48869109177e380c26a84dd052a3efc6ff42d3823a0b4a8f8cf5d1bc6193c011804f133637ac47e8f3b23db47b47014f5d809e266c6f591f11bf619bc7ae8e811fc6380c2878d44a3e3266c785c49b1bd50b4e169864f23de19240d68dff052a47c48fa8dfb1f7e3c2c70151f5809e19bc2c78f5d9cc63d728f9c7af1bed47c626a9108a3df21141dc8896a3db141c6f951eb8a0e380a85ece270f46381a79bc50b1c05266e79b90bd19f2266c8dac4bb1be542f68da90bd1be546d6011917b82523e6285ec0231e6e12b46f1864f1ada20fc44a864904a629946ff829509aa42f279bcf371bf53d7601186430ff620fc474807d04a60c6c34a4f378c863cda4cdcf5d133637ea8b4cd7117893d767ae8d4522f6345c0198d6d026220fc44a8a5522d145ee1b89169896a378a151c7170545451e33c805d1ebe212c451827122d21e62886c1291e153a16011822b1a8a02646338069003605647738e851bd53c2e6748f0b1add1a4e382866902523b9c3498deb009a441e7f28d92a09f04dc7ffc66d228e3ffc4748d671dda35544778d92a09333cc2cd90299a2e46ec6b34fdf83d607946b391bb1b253cfe2a68ebc829f1a9479f4009804a053c004852d0ffa01fa7eac571181d3f4e0128fd483ab004c00781d49f4f)) (q (ReplayFast.packedGroup 6 0x2fe46ea4017800612ac27784ed1bee345c6ff80171b722f240ed81e5011a364a00bc4eb09de12ac237846d0042370c03a800300860114716801700da082c48181988043000c337805900421ff43fd8eb71dda01cc23682430956125c27784ed1bee37ac68b8dff11de3ccc6c98cd11b71090e039846f00b2000c1218e2d1b71090e6f9807300421fec731858f05a20ee447887fd1d6e0164337807505a6008c69d917700ba375414a86ff0e261c347058dff08aa13d40a2833c80e700841dc88f100060e9c703863f205d00860278075000600846dc802319d201fc0ed80730956125c6fb8deb03ca364c04683a72002381a046c155008611b427784eb12063b12039cdf300ba4322010c0590042000a02cc66f0006377c03982bd1baa36e413d82431a2e0ae44ae87151c0e18fc81d805911d2364c77691bb011a13bc09f8ff50e02036a046c07521923c5c0408deb03de023213dc66f00061fec1dc8e6311e223cc81d8d931c0e05541d38715105e2f52121c01f009e45445e582ea80e7377c00182431a2e01cc6e1866f057a390c6dc83b9202609ea039c01f00be37ac02890471b720114034806d1a8a364c0f180728487000c13e824300bf01c402f427d9bbe370c15e8db920262f647038dff0c7e1c3c02c87db1b2646ec6a242439bd6377c121804500d201b46a28d93023a078c13e82b71bed090e6f58ddf0486380c3368db9004624646a2811d235e09f4175cdf3095637da022c0791baa017c6f5866d0006198c7168ddf008a345c00f81231df501166f5866d00ea1a3c0228d9303c60adc6fb84c709de1fa42ab8ff4856f19b400184ab1faa37cc6ff870920a50116001804302aa46ec00d8d45023a09f46fb857103ee01147fa427d9bd619b403a868f0006169c0f784c7010213bc1dc83a704f723c481d8e06848719b4001827d1bee07bc42388e911e23bb41dc88ef05ce0e946c982431a8901e603c89171c0501e602f8deb0cda01d434780030086319c13e8df7098e01e46ef82eb1b720adc68b827b1b2607944778ef71ec909ee001804302aa262c1cf827b05a2041467a8d44856f09f46fb800309de0e9c7038fdd0bc223a47ef8eed055f0b9c6a2427d80a2000c2b884ab1be63844711863d1a2e303c6ff4079800607bc2f08db90cc62f9c76e8d171bfe007c8a9405f98ce125c6f9805f1c0619a438180791baa406c6dc802322ee23c41dc91791a8a0bb44314243a376345a03cc4971be6017c24c8df70d160c2489e8003008607bc0f28ddf1b2605544c5839f00363d04141810521b5017e24b8df3093237dc3458003122e375489e81ef03ca377c6c9898b073e3d044c78e5e808b1b6476240218cc638b2001c0211bd6000c6ef807900be37ec6b384b319f201442704021893201e2001c0031baa017c6fd8021005b19b42b18dea804301e40018dd51ace319c0168dc3096633e412180211b72011433182b720360bac5f382631bd601a40368d17055e35146c9827d022e07743f3424380f2090c3d38e068487359c1908eb711d6017c68d8dfa805b359c1218db908c233e4027802d007e345c2438e07064220fc42283b922a23ecc6f98d451ada212a243c7a700f100b61218db900be37ec2308cf9009e359c01680790006319463484871a2e12642558deb1be6388c8d78c9922a1121e1218db900be37ec2308cf90c86359c2438e0711f20c82243c05f1bf6359c01680790cbe15bc23f84ef093237cc6f5805d235e3512230c4b300f1090e0018dd5008a198c1318c6704ca30445f38d1708c2381c03c805f1bf6359c12184b319f1090e31f804f004e1a5c16788e911e20e0c73183b904de01fc03e8fb305a2076c0ee81151a8a364c1218d3480f3000c6ea805f1bf6359c6338df700f233e42438deb0a06377c2b185ab1b720114230901b1c0e370c31f8fb08b57017c6fd80031baa121c6f585631bee01e467c8d670c8616ac7d88dc28b57017c6fd807919f2190c0018dd5090e37ac2818ddf0ac6359c0108fe500e2364c48b8863009a380c24b82ed1be643247c545638cde19a46e18e030a8301c448b4503890e37ac02f8dfb1bee01e467c80031baa359c2818db9057a34c470e8dc30cd20e0c70182ef1d29140e02f8dfb1bee01e467c84871bd6000c6ea8d6718ce406c6e1866f0a060ee44788f790d3237fc37f82bb092e37cc3818f391c05121e6b3807919f2017c6fd8051090e377c270cfef22c9121e02f8dfb1ace37dc03c8cf903d600842438db9008a1184703863f1ed1121e0f585e080f337dc03c8db9093a37ac02f8dfb0cda190c6b38d311bbe3ddc02f8dfb0cda00e40018dd511de364c6a48137058345ac6a240798ac6000c6ea88d11bfe198c5f38d1700f200e4131829500be37ec2578df30e1a19b4476407989c2121a001c05f1bf6000c03c8deb0cda0b042c284af1be61c5c24188a91af10b0600184b300f2000c3248db90cc6011402f84af1be60b047fa8dfb0e2e37ac6fb866d1ace15046c9858911de078445488f11a46381c69f8207137d150613282631bf61c5c2a08d4906121edc3af8b050dca1cfa2a0cdf70122172c6ef81ed0b5615044e145cb812234fc703856115f2172c2d542c180be37ec00184af1be61c5c03c8deb1bee19b43248db90cc601143918d3f04c6381c14a863f0d2223a477688ef1b26) (ReplayFast.packedGroup 6 0x36646dc864f00c63b543408ccf08720e0c0048d67006601147be891905ee04c43d484a9012637ac25e81b51bee364c02d8058808b3514022805f00e312a46f5405f9b26014c0018de318ce36646dc864f0d02333c1c180091ace120402c805d897a37da02cc589121901166338d991b7200246b38d371bbe000c6f1801f897a35d46fb40179b3e380a004c6810012161400b8cf9097a018c6678035095237dc76a84390b1207cc6aa8977125a397a00bc0451be6000c6f18c6700ea009402c8d93009a005c6dc8e332322404c6ef80691c0e078c864864b00f61ff4748846909ba137c6ff8bd91a2d005e02c8d93008a37cc004801f002e377a00fc0031bc6193c026802518ca31a40f1801f22ea1dc46798e070ffa1fec3ff85491a2e3a4475b8eed10fe38a423482531bfe135426d84d7052a1e747df8e0b1c061c1c02e811f05ce14ac30786151182164202ec0031bc600943278253052a11a426a8e291bfe3efc701803b1a8a295404c81151d0a037202cc0451be61a040018de318ce055469b806d18be377c8c882d11b7201646f584a51bee07bc02e8d451efa46ec6ea897d1a2d01760018de3004a012c08f8cf300fe345c3fd803b101a3f2400d405998ce01b48c88db91a6e377c0aa80031bc601146f9802500ea12040288cf32092345c864803b00fa13043fe81f70a59011600486810006378c25d8cf9004a12dc2508df71bd616240288d3700da377c14081ef070640fc03f8e070ff62004776887707921e7470584471baa3df47c28d4505ce380a00fc84122e90026004801f008a12ec67c40458006378c69b8d930052226c75787af0f4a37dc70381e50aba16ca014c0031bc61ebc3d28df71f2a381a00fc0031bc600247198db9006234dc6c9801f19f212f46fb84a91bd6016c24288a31d223dc4010c7a51c0d007e0048e331b7237cc00bc0031bc600c469b8d930f561ebc70587a51bee185470381e52015002600b8cf91bbe000c6f18c67003e37ac25284a100e23a3c6fb8df323220e0c0f78db900423df46ea83710252345c7c091bb00761fec6c9820b103e013400481b08043000c6f190551c0e33e40f78df321923e044008eaf0f3a382c30a85b4803f005c67c80510006378c633801f00d23df448c91911baa380c6dc86710c9e122c5dc8029114637cc68b8e911d6e04d47ad401f802e007c00b8cf900a2377c0018de3096e37dc24288a311563a444028f951ee6381c8098db8803f33e402880031bc6009486488cb00f9005e03180351daa0b4400b81551aaa12a400d811501ea37ac04a8d4500ae3edc242401780c63b541688681199e10e46338d991b7212f46fb80351bbe000c6f18d93076a079c1a5801b012a12ec2548df31bd6016c00b8d451efa02646ea83711a2d005e0018de3090a228c45288a71d223d8c7578a6501de147c2da4003802e33e400184b51bf5000e00b8cf9095e37cc00f8deb000600846dc8045115223c48b98dd500b214946e14059808a22a447880211b72190c8174003804236e400f8deb002e33e42578df3008a22a447891731baa190c001805d026e370c6aa8d9f1b2643dc7014045804236e400b8cf9095e37cc2598df7003e37ac336800311de45ac6c98d451aaa04dc0988dd50546345a011cf4b1bd5008600180212026381a010c01f1bd619b400b8cf9096637dc0108d9311de22a447884af1be6348c68e87171bfe2f7c6ea40218cc6005c67c801f1bd619b4001804318ce055403081f31d8602540108dc30126098c132825f022a3c7c1b384050756457c6058d4505a23152010c01719f2000c0aa81f30042381c31f8061003e12246f540218aee3ad200fc017093a33e200bc0171bf63c2c00180171bf600846dc8e331bbe319c02180231b260dac6e1804f096237dc0f7816318ca31a40228d452376398468b8095013e007c1d287e30e5a417c3fe87fb0b0e20247318f91070e0e1410a856d1fea12b426a8df3024a02c40598413050e0fba022c0211b72005c6fd8c670006010c0118d9306d6370c33c84b11bee38cc6ef81ef008a375461284ad1a2e37cc00f91ae808b25d408e904d109d008e00180171bf612c46fb80211b7238cc6ef81ef00ea068c10580230b4a16244df4023802e126c6fd4021802e37ec78580171bf612c46fb80510902008c0108d930b1207948ad4021808a370c00180171bf612c46fb80510042135401180750086055469b806d1bbe006c0f78f73012a1ff43fd87ff10123adc406887f095a37cc02c8d45219246bc12680ef0a52189c6ea830f04a501667be91bb1baa345c6738e34808b005c6fd88d300460112010c023002e37ec24d8deb095a37cc0108dc3008b19e48d782f51a89008600180171bf612c46fb849b1bd60e9c70380211bbe34dc6c9858903ca01444658f64804319340118f7306ba408200bc0030042370c02f8deb0cda005c1d38e0700b212ac6fb80451b7217847ee81ef03ca23a46ef8d931dda01b41cf83a11d8d0116001801700b212ac6fb80211b86017c6f5866d0cc601147168ff500da377c2ab87e91b25016600b80211b86017c3478075000637cc26380590ae23fd46dc40178042370c02f8deb00ea000c23780171be601646dc80451c5a01a40368ddf1a8a43246c9916b1dee2b3a02cc0211b86017c6f5866d004646bc6a2806900f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a446ff8a6515e6135468b813b03ad00a600f8d67004236e40048cf9000e370c0018de31bbe00a46fb84a91bd613cc8a38d928053002425e8cf8803f00846dc800919f2000c6f18029003e377a014c0211b72000c6f187af1bee45c444d890b0abe1e9470383610eb100860048cf900ba002467c84a91bd6001c6e180031bc600847198d3f00a2359a010c0210b4e002467c84a91bd6416c0038dc30006378c6ef80290b0a16943cc88a3114e3a4475780451ace404c0aa8d551c0e423c325855d237a345a022c55f229900a60048cf90976001c6e184a91bd6000c6f180291ace0114028d1631c0d01166ef81ed1be6169c0228dd50f3a382c22f8625071501160018de30abe00bc0048cf9184a23448cb82010c2a1e7470540299bbe001c6e1800919f212a46f5867920b6331c20d80031bc6404c703855d0fd2364c1c4897720322fa2010c00919f2169c2548deb198e0d440038dc30006378c03080891b2616242d28f171146206c7e28d671c66277c6ef40098012377c0018de3000e370c02280291ace07ac0278fd3004100a601480450012377c0038dc30006378c7198db905a6375439487a51c0e01442ae8dff15de194414a8e7c80a30b4c6ea80031bc6193c2d3804f004a319c703855d1f2a3f4c5778895113e076c0f28295054e398c40287ef1b26345c674825502aa00ec08a8351032e067419d822904560b4417982e90af209b4202854d0706412a014ce03005237fc35580031bc6191c0038dc30ce601140048ddf009e00946328c6900a238cc6dc805f1c0e15747ca8fd315de225444f81e51cc6238c3f7826f04e21d1c12a82dd201221ac7f6405f80122efa028c0071b8601140018de3005237fc3238d67009e08ea014ce03008a00246ef80071b86013c0018de3005236e47198d6704763fa432587fb1c0e398c1b78d6f17ba3752014c0071b86380c33980450012377c02780031bc6009463382d30c9e375411d87311ace00a46f980511a2e2f0c6a28509056604e46f5831f1b2607d402f82951ab2094a02fc06706760d0416882f108a609bc202884f073622a478a40518e620afc01d8737027e13c419d8da3086630a406c4029808a001c6e1804f0006378c327823b1ace0b4c6ea87310ce600946798e151a2e351415f813300522f3c19d404590f600260038dc30006378c0128009109e0ee44548bcb1bee129402c4009800e370c0018de3004a002444a889f100a2f2c6fb84a5054901060018de308d22b8426e84df1ace37fc1ba8d168013001c6e1804f0006378c02880411bd601146a280091b7212946fb8f951c0e404c6b3823b0a4e189c32384d5118e37fc6ea82bb1f7d01460208deb001236e40038dc30006378c284850f1be6380c6b78dd5184a129468b8df709be138c2938dff1dba359a020c0091b72001c6e1804f0006378c012889313ee3e446c982d10706014445588051796459403f807d1bee359c0ed81150082055402f8c811a69017e03a84b72191014600388608013001c6e1804f0006378c012864f0b36359c00487fd0ff63a4475b8eed035a0954713829506a60d640148df300a2142402ccf171bd501467038653052a000c6f18a6509aa10047768e63000e370c3278c6518d2351402280831bfe0a6c35c85071bd619e44fb879911c60b6c2a488830e9101166e18e0323423862014c0031bc6299426a80071b860b4c6ea804f004a33cc7148d171bfe00ec7df91551c0638546a24009800e370c0018de3004a2f2c6fb84a51bd6001c6e18d592179001e0018de30012359c0038cf900d236e40288dd51efa351402580290b36377a014c0691b7201140038cf90012359c69b80290f5e1e946c9889b1bee381c0a8881d0b6d01460348db900be01640038cf90006378c0048d67023a35142848deb00a2166c17d80211bbd01a602f800719f2319c0388dd50246047468b8d45007a01a46a8407180be001c67c8f7d184a351408b8d1680bf0164022800719f2000c6f180091ace00bc02f8f7d1a8a012c03d88011d5e12dc2508df71bd6157c89d8db71b26334c701405f808a001c67c80031bc600246b3802f1baa017c6a2804b1f42375402f8059008a001c67c80091ace000c6f180711bfe00a425b8ddf041a1b5c4908db917b2050a038c00719f200246b380031bc6191c8138df70f46268c703405f80b201140038cf90006378c0048d67005e1a046118509070637ac028807b0ffa200474888771346381c022800719f200a46ef879d10e6382a02cc045000e33e40018de30012359c0178c6700be01646ef86d71b7201c4039806912323544701803d1dce05346f58921094a0832039c00700be01640388009008a052c65c892080e300246b380031bc6001c67c8df300be01646ef86d71b7201140178f7d184a351468b804b012e137c03d87fd1012119c058405f9be633e409490c91efa375202cc00719f234dc6c9804d0006378c02280091ace00bc03d87fd1d22268c0104045800e33e40048d6703d207746ef8d371b25001e0018de30012359c0178c671b32018c6dc8ed505a2011468b80071a8a12ec6f9811b00b237546cf8e03095228746f540599a8a345c6f980031bc6137c14f9111101622645794007808a345c6338d991b723df448c8dd51c0646d414f80031bc6049c385800700e101160018de318ce) (ReplayFast.packedGroup 6 0x223a04ad1bb08a1023635b873a81130d146644083868a0f3c5de4081891a16846168cc10aa2154c3938d430dca11dc640407f9122465203ec77b1eb101ee1888c2a80f302440a2407381220822038c34507a239cc3748e1e80d30c4c3e7918e80c72bc456386bd15fd017e74691e080bb2d4c66c8fec80b33894110403788da171c300818917e200dc784854f0a9a1b2c05e91c10d3e1322028c6a70a7a1322027c63f200901361888de88097006c0cb819d0176399a022c41f0465010629190ce807719643578638806f14642f48ebe806b1dec60040318a7e0532017cda51aba0d846e9402d8812304a015c0af18e62b42014c533019213fa012c6eb218d008e20d827280131d6c00440218a9616ec249914e803f16ec8e2401d95d629a456c8ade802f19dc86b8b328013180c7528e5c800f054402987dc8007014c04b90368003000c6f180071bf6000467c80250012375400b8df3003a1ff41dc8e9111e23ba48ae8ff9041e13546ff8d1705ca382a00ec01d1bbe001c0018001002e130c6f980091baa378c67c802522f245846a28d93003e013c6e1868b05da317a00fc0030002005c67c801d1bbe378c8b08d93004a37cc8bc8d4500fe45440f49028803b001c0018001002e130c6f980091baa378c67c80251bf600b401a801d11d623c474883b91dd245747fc807d09aa37fc68b85210076432200ec007000600246ea802d1bc63b846fd4017800233e40018de3000e37ec32080170ff60ee477688f122ce011200bc00119f2001c6fd80031bc6005c24f8509091a123c6fb8d45009640e47e58d6703b607947b58d92802f000c6f1800119f2001c02e8dfa8013000c6f1800119f200940038dfb002e23a44788eed0772225c6a280090a1614247018deb0cd23e92004c00119f2000c6f18025002e23c41dc88971a8a23ac74880091b86001c6fd86411be6130c0948ff90a1e01f40408d171c0601343498d931bbe46ec0284017800e37ec0018de31fc2380c00e87171be6142c0038dfb002e37dc00e87171be6127c6f5866d0006378c0008cf9004a40446a2401d800e1a646fd4017800e37ec0018de31fc2380c00380030002169c2648507098900260018de3000233e401280071bf619040278f3b11fa37cc70182d71ae2001c00f8dfa8003001c6fd80031bc6005c6e18d07000237cc2518deb002e35c46e14001800237fc0048dd5002e370c1698db9006e001c6fd866f0006378c38b890f0042340c68b8deb1a8a04c404c8267058601947b38f4509ee3232000c0071bf6005c6e1866f001237540018de30c821c3c34a87db11d623a46a28e911ada37ac2518df30b62000447e8ce0802f00246ea80071bf6000c6f18c6700c6005c333866d1bd6128c2538df31bee1c5c014801d1bfe13741508db91a9e198470386b10c8900760038dfb0012375400b866d1bd6128c6f98717094e37dc3348e030006378c356869911d63a4475b8ff91a2e2f646dc803114ca06b47b884d5052a3b6c7034017801237540018de3000e37ec320801700561c1438b8e031be6141c00e80228057005c0018de3000e37ec3208695109223a426a8eed003a37cc26e890f1bfe345c01584a71bd645ac6a28d1f1ece0b0c6dc402b8006378c0038dfb002e190434a801d1be6243c68b884909ba37fc26b88eb1d2211ac2fc85571d6e135403180091baa319c6348df7097e39fc2ac8ae10d16381c6b380411b7206b412a8f5f1a3e0a5414e829706a2364c6a288df0b320484015809103fa250c6ef8353047100ae0d682950cb200cc45081571d1e218c21c8f050db500760018de3000e37ec32088eb1d2211ac2ab88e91dda12e42518df71bd639fc57088ef1c0e359c6c981f31ebe055475a8db8802f001c6fd80031bc600ac0188d171b722f646ff801709ba37cc25c84a3027a017a00bc0031bc6001c6fd8641001237540158d17006236e45ec8dff0e1e1a544748eed11d63a440178d672026381c232855d0d7e37dc35584a71c0637ac48c82c08013000c6f180071bf619040048dff00b237cc38684dd002e1a54424890f11d623a400e802f0062345c7488e631ace36e409d82b908ca1c546a08e071aaa0db42ae8d931bbe37dc47981ff1a5e370a00bc0071bf619bc33480171b8501660038dfb000601a46f1400991a236e40388e031b3e370c00480071bf619bc0018de3006201cc7038e7f1bee129c02c40738e4a1ab40018de30cb239f4369829509aa0b62038c0031bc623446dc8031000e37ec320866900e2212434a84d511d623a47488eb71dda16740d6829500e637cc4878d17006604ec68f8f0d1a8a0b9c16f8deb1b86129c3458ccf1a5e37dc13f84391cfe2b841688e071ace1b8432c81fd1ebe1aa431c874d076901ce0038dfb0006378c25c84a31bee37ac82782ae80e3001c6fd80031bc61c0c6f9806989720504251805f9bee3ffc6f5403b8006378c0038dfb0c8200d48ab91551f9636e401d8d291acd01768808dea80a307a46b340458d2e37ac0038dfb0cd247aa01ac04f009a441c6e1402d800e00b46fd40298006378c0198035006e345c6b38db90abe476a010c0071bf6000c6f1864122d1007e0018d071bc500260018de3000e342c6fd4007800e370c0108db905a637540048cf9003e359c01481fd0006378c25d84a91be637ac78b88a31f3e)) (q (ReplayFast.packedGroup 6 0x178c3ba87c30332070200ec01d00b502fe10d8ea080b71dec5e640438072010c102401d822e06f400e848d035614bc3ba805b036e02fc03e823d8bc607062658511123a1c6202dd0b121d1007600e848d022e012c14a858503823be4622855303b637e46f68d9500b6121445188a71d5e16cc11e8e090f1e082c103808f033d08f612b855d1ad23794021819e8383045c00e81c083eb1ec43b384c4838312346f68df90eea16143bd87c300021bc4176823d0f7207d46b4401d891a045c7dd804b003a147c19a852316e2295c5c28ba908123cd41df8f24803b0cec8588117091a1dd402581bd050607040d190f50b0a01f43bd85e30bd60cfc190801d0f9614141f883fb21d2386c8418d4a803b1834378871905da18ec3db86590cc20b24051801d063e299c1888afd14290c86306804b037a1dec03e85eb0bc6068c246877521ea16141de81f90f56131400e8ff506421c6423f90e90a090c8631d84770cb63c9c203831f14ce1824566889c863f372480b8dce850742c40de81c1091a3d342468de703821dd403e877b0de21bdc38c85e900020bb4141863b017637bc6e081f911ca376a175c33f1b95095e7488eb71346095c6f28ff51b7508f633a84831146229c74888810ed618ac3a28ae11c121d9c6f241178096045c246878700021b0c3788383033616142df87750c5a0bb448888a9047a35947778d60847b2bec4db89bd02ea26aa0ccc5070a160664100c2eb017e006a08bc48d0096066c14a877b0b7e42c46228f591f5e1dd40ae81eb122606ac8df8f11039e146c378871900c20bb431d84c5022e3fd418f8d5b1ac22ebc67541eb9a6a3004640850b0de21c6423b82ed097d045e87a877b188a16fc7ac815d034612343ba8faf2162066c4898f11039e1bc438c801500c20bb410084c51fea197c11e8a9b03d633bc08b8d3c847b08f456c80e7168d07ae54d8cef03d626d218fc69b13410bee19f8ce4840308046964117822e3442100cceb022e34120ccc0d10dee1dec3ba859f0e320bd423e8ca0819b0a248f440bb891a34cc6568201098d025630281988097258c20f80950c06188c7ce804b031206dc05d823480973e742dd877b0a96167c0378603032a188c20f80cd0302012a066c41f08a102563bd80950b862eec0668d7d063e1254190424f8c124222066c77b012a2eec2e181c1049e0bec7ac4095867601163bd841f0b7e3d642f18553008a03341278061012a16fc24687750ef63ebc8588f110de21c6417687630f621edc395858d15f616bc4e2433b8ef6311217bc91905ed0cd6291851f172502261e880888643093c022431f8bc6168a17dc5e300890bde1a283ba85eb1b44364863885d70bac00d42f38be62682178c79f0f5a0dea12ec25d05910bb635086a50c710bae78f902a85d3179405042e788123c020dbc1c1036d093e05d824e833b1b1c35a86a30cc9033620f85e30aa6011422880cd03390b960d18c4485bf152c30087de85bb1bb461e41b7836e006a040c53701010b6e30487f7239107a60f4812e85b30eb43e242d786121cf2128c8550812109c14383572011093e066801a8377093c12881ba836306c4410800c8473153c11c42d38816148c2fa80ab0d7a0b5c4ac85d709ce22cc448885b05a50b5e20588d711c2215444882d3855a0fb489942c382de07c2156c0ab0d7a0ab2082c43f05720b0c0828e5e858706cc12442c18822089a15fc6a50da2083e3b1820e852f1d843e48719052d0af6298823a8577110c65882b9883e0ea215bc57f03af3cfc0eb42b58f3e0832159c4cb1fb21d3c2f741bb8fd621f2038c41b04320d140dd843b21aa32548538070855f3e5c86b42a787be1f546d842a5a33a2eca046c1591d9500ae046802a85471b3c37742a18ad23af2028c46d0b8a014214fc5c517c50a7620f8914853710ac7f642978f123002140c3c3182909f64738b8a84f7146c11dc7d10475049e8608b8a82332bf46258119024e422a138c7d520cd09be21b87d5213d09b673c82c5173e0d3415a4267834a3cb2090c7d50241099605790ae84c71064839425f8faa41fa12ad0151d35094e1ee8c8a849b0c4c121c4271bd108ee7aa86eb0ee6318211cc1811d7d08ae7de895884530c8c1ed8f1a842b27a41d1420f84b62f5a100c6550e3107fe2e3807283931d940e4414f9d06053c3e441fd87ba2bda0fbc3bd089107ce2998faa83cb10340d7860b113907762658bec81bb16f406e41d788f211ec38c81290db901ee213807a81bb180406e41ad891a132c29785108343181429f8217099606ac23885ef01ee03f42a9801a8333085c29784cb035617bc23885531901065e30184cb1d7e11b4297854f09f611c40a08c81091e23d20c9c41f018e08d20b2c52f18a1055e3b28c30829b152c0d584cb1d7e46ec7594141817a033c00d413f8c0a132c29781ab08e234cc033801b0e32026448e413d88da14fc89b84fa82771dec00f40378a7a00da09cc18702c2428c4f481c1010a081209bc775097e11bc372411f886e1f5c08f41358dce1cba099c7cf234904c60da81bf13d104a675e854f190104967528fb48247058c0c9818103e2068c6a941219dd6059208fc3351d2504760d381a08237133431c40dd89963b042a5821d043603740e0849521010376751801b08f615ea06cc22f0167110c65840b19186) (ReplayFast.packedGroup 6 0xd9e1b98cda83af08640eb43618b52472a0fec7d103f901f62df807c86b3005458041358fa204d2137c41504dd0d5e1918f1a84ef10e413b43538be6159a19fc42911390c9e21484d0863f106c1bb42fb8c1620ca049c5f70c31019e2138429151500e62fb840d1b7d007e00f851b091a16fc3ba877b00fa31147d791bf0aa634cc05d80670de20bb401c801b01ee024a040caab20822e0200fc01f01020bec3e790b316b9020600f808105f6109c3e787cd063e0c9c8598e9d17622e342fa81a51e5a169c2d791dd17690c9e8598abc863f42cc4fd42fba142020400f89ed15561f3418284230e5e1dec74e8b81034a3cb42d385af0eda1bc45ce854b1f3a06743ad859f1d521ec424d857e803f0c7c17d832713e61dec19f801f20dd0cfe21486090c3a23544708e59112208fc473844b03462e1c46e8b72864f0bec18f89c50c1217d430e88e1112210a422588d51cb2239c11f81a315c6237456e431f810229ba17dc2fb169d0c560d188dc85f7428404082fb155610bc304861d11aa396418a823e841f2e9c1078b2e862b068c3c38c4485f70bec85086090c3a235472c89ed1d362e02006c81d00190bee0408aaa85d32d444bf8b0d062e0b4c172cc1d16b90b3688c844c858f05b48f242a38616273a141cad116a62c42133c42706163a1a107c6bd041d020686c918720a20202107c30f0e3908161028b4d06362c1a102c315061a2cb20fcce5f07f60ba48dc41eb9b5a1d8c31c41cf863a25bc18b8b0a810312340e785bf196e14dc0408ce30b7e337c66041cf891a16fc3ba81f9002a16143bd807d188a154c0f5891320d2073c6a686f10e323c34176863b19ca259418f404ba19a012c7a940818b7e1a9c0408cb683f3005419b41f58b5e099a02bc1b700ad078e0f18cea80b717ac02d41ef8bea27ca08ccf2f00ce1242030c2cb0cba0b1202dcfd1080901662fa8b50802b31e400a40578b823be2025c41114a100761728620802b42cc00e8015008b26643e789a6802b00743e680150ef642e48c381ab091a16fc622806700323cbc02d4015802a00743e685bb21721dec182872f07f20fc41fd8f210e321d843d886510cae0cfc1634015809636b400e87cd1d2e1dec182872f07f21c6464983dd188a011400a404b809600743e6872f0de21dec74e848d0b7e31143ba807d05da154c0fa82831a99012e00e80218f9a461a00ec04b003a0084030404b80b226640308119041e01842a58059009643b419a8057155618242dc861d040a3be446a81a31cb22b648e48e971685015e02c8335041e0074030854b0b0a43646fa85b9091a167c6f68057114e22a475788f11bf2155c3b285b303f212ec3c881ef19f506f65a691c915510186030820f21710186030813700c20a8c2df820f00b2007416683dd03790b3687f8df88547018410780590a6e37d4041c51f15c9018602c899900b2083c03083570a462e9a030c20f00b200743bd85bf1bf2018487f83dd0105083e85887d1003a0a8c2df820e854701640308998807312fc01c84c680c3016419a804b21da01848be8aab0c12187446a8e59038f47245a74061803a012c00ac77b1b5a0d4c2df807d0aa61dec622848d1b5a071c0f581cf002a018417d4201864e0a8a02cd0b10b7e01620dec2cd1b5a08040de42cd8ec61a8c3dd423d884a109c4b9420f8ef636b410781ab0a5e311403e848d00ce3cbc11e42018efe1ad20dec7b50f721d8c34e86b4810712346f68de11bf200043dc8ca31daa3eb46e240598ef600741668083003a0b341ee810b194636b402c804b091a31140d181bd22161c641008f4c859b1dec00e8dad059a0d4e1a283d119263ff2166cc4503460d4c0258059221634d48df82018a3608020fcce091fba37f2040c537119202020cec54b0b3e01bc7b640219b5a00840ce84730d69016609d80588233072400e4059a16207e400e81191b5a103420d877b0fa20c143e1813507f20fec21186e30c72096c3b182cd19260dfc05183bd02c6016208cc35303f217dc08c840d06b20d2c546435983f2222441485f72206028c1a98359003a36b419f81ad0dee1c6417a8c1686b317dc4448829194e046455843578a5e37d2107cdad0ef6244c60081070a161bdc38c82f50ec63e0c3bb90dc83f307e4025835311aa39643bd8c450346083a1a9c01d011236b40e3434d8a46147c52b41c7891a16fc3bd8913088642c462281c721a607aa107c621142107e602590e70096083c1a9834d0c3a182409b852f216207e21a9c04b041e286c28f861d0c1227f21a6c523026e298a107c01d00960d3452c8dad099606b4297848d21be1bc438c82f505da083a1a6c51f0c3e29742d7877b135a06f4622434b8622464a1a0c7dd100d0cee2fb8118864317dc52842eb8bee17cc52542c9899614c428842838b8646ac6be41378b7e04da00ed0b30039095e28f82da826f14c424686a7026e06b2040c537091a020486e8107223908162468ded07063d6477c83af0b06371202bc4851e2e120c02b8dc50ce2351c4c78e04803b04ec00e4201840a254a0fcca6705d5045e49e8f351305007608b804b003a442c100848d0f06170c3ba89530ef631147d781a3040a146c69980bb0de21c640fc82ed1abe12fa102c6090c3a2b6446a91c7131108068be8116803b045c2e1801c83333204100405b8b3e))) (q (q (ReplayFast.packedGroup 6 0x83c1b5897e86e70c4c18889a686af1df446e8cd506ee300218fc0630bea007c18f43319ca62a8218fcb010c0e16b430d88d51cb23bc453742f78c0e4732167c51d0632450213ece5904fa2aea156c1cf12c90a6e18984271bd20f9c38e82e10c7a0b3a141ca8b063229c212dc51d066208aa122c3131461088e1898ac8841f2af461f8b5c825714ec11d40878432008c1e8825b188501de3e886ed19122402031c5f5003e018c08a851f00ee04ac1118b010c0e16b430c88d511b621a445f87f3010e307410782d112763f645f981a30ed230345c0859710060f1c1ca83c116d62ffc573420f8c66147c08a8b4f067a073c5978ba7041e1af41228e3c810f007c1118b010256021a111c12b00ee018c00f87d5022a048406d851f0bea2c0430385ad0c32235446b8829117a3074319828308be02a41118d2b0b8a2ce2141c51f219e0e8a095c12b15d909b60d4829a825701dc09085f500c604541ac85ad0a3e181c30c88db1026235c456882911aa22fc03b84430faa37c470987690d4a288c0548daf23c204ac2ca85dd09ce139435b84630cca2b7203bc06300ee115400f8aab0b5a069c2378bf31d2e3f640e987931b1101de136851f003e2c042d6867d0c661f541418abd06e6392c7268751096e12e42558e491c9e33fc03b8e46850717d42d6851f0c0e186446b885511aa39645f791d107da0f8c84c8b5d055a2c32136c11506b216b420b83568103147455e4063810211a403140878bea09b2031c08100c6021c00f8283083a2e8c2d682f7068a0f4446e846119a90a0e2fa8ba304db181c2d6831f0c3502061378063810e0a0c03184690bea09b42d680870506018c2378bf3010109b6043828308e2018e090801f00c626944a9909904d9018e03185ad08320d5e21b87d51be2116c3cd8df880c7007c08f8633023e1f540318e008507021c2fa801f0506269430385ad0c36235c414838907b50a0e828828286631af48354283810e007c19885f51746181c2d6861b11ae20a41418a508663021c19842c383520b0a198c5f5003e19f419885ad0c0e186c46b882906ae10141d4909914790cc62fa8abb176e18244ac88d710520ea453042f78bea0202043c08704de2bb2122c6df231103fe192844118ee0a2420d9183210e03d47d3908f223630ea043c0ff0bea007c12282f7083e021c30385ad0c36236441183311312260c0d490410586252c4ca844312290cc6198909108dd021e17b89a5010e0cc6063841f1f0625ac0ea838a810f2dfc2fa860d154e1124820851b0a3a27940438ba085ef17d41f48ba284e30fdc7f6842b1469098e5af83f7148d091613880ff003e0bdc12282630bea04842d686070c36235472c8947080a250a131c437065e098a17bc01f01fe091417b85f50b5a181c30d88d71052261c1fb893485ef007c122833105ee40d41abc5f50b5a181c30d88d7105211ac28e837485ef17d42d6840506f509164d28331048a40d455d40ff81fe119c1ab8999064a07b212dc41b17d20a2c21e83450432325412d82590dd2071460082f7048d10c62028aaa84db17d4202897e81ff17d42338447086211c430385ad0c36235472c899904da038407f8ba5155511c600f8ba28863107c191843087d316b4303861b11ae20a41f44467803e3e1c2338469a0a22662233c46f08d22e8a223c5f5088e181c2d6861b11ae20a47c383e8888f007c223846688df17d45558405169d11a623489a487d32dac1fb8a50844708442a48db3044605b41f44447888e2692235ca0f16a62a62233c9a508ce11ac3048f87154d11ae2fa861d12b2146c234823b1741119e2fa88d71052119c234c417065e10c2233ca4d16a62d9a232c28f0775021e30180c7083e0ccc043429d88760a721f4c56507d21362230cb9900da3cf45fe445f874628ca22ac01f160101de03b8d6a88a716b47c94449954e467c5bf42458bea2e2c0d28ad90a3a2eda0c0c0ff0df60912043c623046a06040438ea51e3e41da043c0fd010e051a0a5c0fd0295111e81a8ba288733a6c5c544078f720ed41d9869d18bd101621791d086370f0c1b541e7881a17dc304842903ce186c6df831b216d0a06214840b05010be61e182f885870f041614401862e0b4a1cfc6bd06320e7a1f7c47709910e8e05583a31a250f6e49b8b5312cd0e7e2058e7507da0e7a0a5c08702950f360b8816700050f2618b840b23a5007e858801e877710e478943b995420f0c5cb8f2284db10e410b841f0512031c192826d23450d4e5088ad115010c7e52888d710522b4459741ed87a20c7a0f3c40d03da0d4c878882703ce471a0f6ce55081a0d4c0f690f0875f289c8ca8a42874305b41d0439b8c120e6a1d5c8d511ae39644148e9b16a62d821d4cb5315a22c6a1abc3cd06ad0e9e35e851d074e216484a43a78bea22c44428616803f31e400f43a59d1a024a1d1c6bd14c50e860d28e7a873f2b440578e70873716bc89f43919ff63a348ce438b9e6208b21c4cad112810e1e05590ee870b068c1bf437b8bea0dea1bfc5391dbd0dee4ea9041168d0dde3428c5e86eb26d454d912b14210dce35e8a8086e341045c6436f8c1208aa1b6c51d0a3e24ba18dc1df1b390ab618d82ac829b16e40a6436b8f9e44520f2c42d03c904f6300813c842b004c10a43538bee0e42102c60706a5073e1028115039d) (ReplayFast.packedGroup 6 0x1af41324143a39e04040d981b9211e050a098c5c9216a06240988206850b0a147bd90188303469c21f818087530a2c00d80fd00f10e8e21e8ff0810b021400d4377887a3b3470f83770f950e560488cb882f705ec0c5801a80f314e403c43938346335a145c28b20ed0e2e2e0837e87133e248ca438384b2006a151c383054627aa1c1c313061e27321bdc6ed0d12179a1bcc77d1ff90d4e5f289e08653109c1df8343193607a217cc30b005907961df81e485d30c6401642d586320c74491429b899219fc260428d9d2e275213dc217083e0332031c41900c5098e1e080b184c62d4a054c3172225021e00b8af480470f441a28219010e008c1468c930ebe2582031c7cd20e100ae59990c51339005e0318017005618c204fc5c51b1100ae03187cd0f8200aa040c3c303d100ae0158063002e1f3400f80810a3e183c30a827b0536027c540895301523d5474b90c102961da45468aa1090207a40d480b10b2d027e00f80630f9a005c015808104f60a6c30a860f0a363bc40d388370fe232a43758f5507e21da42cb84810296144428b8f29013e308214dcabb167a3a5c8608b5b17160f0c4738e5b03d3102c21391c281530f141e18a9b18722a82040c5f501022c02015c063002e1f3400f87c10f9a2c0405490cd005628442148ef11cb2221c3538bd121820c247368a48805717d40f4851b19521bac7aa8e9707f20fc41c0802b1de2069c41a858b10521e343cd85fd20f60ea2015ca81151a1a9c01541e98b5a181c2fa82fb0c323ef454040a984f617d4040c2fb14dd017628e8ba6802f018c00b805d0c6d005e0408121010210d403187cd0bea007c3f087690536147416a8b010c0e16b430c88d511ae22fc4568ccd206a005c4a08a49146602ac0d486bd05d1005e2fa86070b5a186446d881311ae20a446a886915a20ea44b88b2508ba005c6d780a903520c241f183e503d10b5628e87cd0fc21da42fa84031602181c2d6861911aa235c46d8869117e20a44568813199a258c57181a90b2a288c2ee86771b5e02a427383e307ca1c440f4c1e907250a6e02e8b048103020402e80630f9a17d400f829b17462aac2d681a705aa01740408ba7053729bc03185f5003e0a6c28e8b010b5a069c796842f085a1f348608e97168d0a6e20c843700c61f3400f8bb70b5a069c84d81d31be20be422d408180ba0204555801f00c601740408ba30b5a1f342fa81a705360b5628e8f2d085a43045c0429b80ba2e9c040c29b003e018c58085ad0c0e17d416a808106a50b5658087cd065209bc16a43578ae633541bb88dc85ab430416a4329834e16b430384370f9a17d430c8f2d11ae0f8c217882906ae19dc56883a912e22c34194845c86af3a5c51e429b803e018c58085ad0c0e1f342fa901f04de0a6c1ab80819052235c040861886af2a6c1fb8a10853716b430387cd0bea069c14d82d58c0e147416a883710da2e346f887690c262b6a16ace9b117210bc5a2429b9e5a1864217842d14920eac1148b4684e3182421c426382d639da02ec0630f9a1f0400f805d0cfa2c04031829b17f6074c13182711296147c29b8d8685372c042d687cd17f6074c1318d8905362a4454e83c11b061e6c7aa429b8b5a17d46548f5508461da47968e210a3e17144ca427180ba19f400f8b0104c616b40e98d8900c61f342fa8ca91eaa108c3b4879b0f2e3cb4710851f0536265207fc4370efa41c41ea8c7080bb007c031805d01fe09c42d68607023e1f3461c826319523d540a584230ed212042cb88c5107a22e45344271823e2ba207fc01f00c6017408f80ff17f6047c13185ad0c0e1f346548f5508461da40a584810b2e231441e887111722a447f68a9c829732a41f88f550a761bac28b8e511e520eb435190f90e8503fe3e68aa716ce18245fd8b7f1956095202ec0630f9a007c1ab81d300ba3f1c07f85ad04c6362465486eb0a763d541fc83f104761e6c3c6879706f23c3c76c873a81ff29345538b7f0c12069474d8835105215145688b2b066603fc0a58d8116961bac7aa8f2b1b1e0b546bf405d803e0d5c0e980630cfa0172131c1a9034e2a7202ec7cd17463a5c3e685f519523d54211876904c6281c548805d1539098e2d681a7117236a46c48835106e20a4436826304e217145b2435797f6018a18fc2751e790be63cd8d8885d338dc273405d8352017214dc7651ec1018e2fa801f063e007c031829b06ae17d41bd8b010c0e16b417b88d510d222fc82882e905a224ec7ec8bf303461da417c8597078e0e0c592840113210e0e1e1839485d30dec031829b003e0d5c58090510bea0bdc46a885d0b5a181c22282ad089e394c1e283830a3a0ba4213824d07ce0e241338b2487131df460086df225e24147bd8cd487072d741338b3e85f32cfc5c682f9134d0dee00f806305360d5c2fa838305ee235472c8ef107722fcc1bd4383976e2cf48ca8aba86af30743e885f519522fdc211831f0bea0d5c8e8837b95020dd61338a8c86af2cf41338b5a853717d400f829b063f223c45882f716010a6e00f8063063e307411b9051187e2c042d6829b06ae083c4bf831b86362d1a1abcc1d20a22c0414d83731ca62b8a14dc23720a230fc2d686070bea186c1ba88db0fe6235442e83830efa0d5c60086df16822df44c383730a3a450c38f80e505350dd61e2844b084e)) (q (ReplayFast.packedGroup 6 0x1dec00084cb1b5a107430284510db208cc62d8049092a372433a848b114e22043b587451ba61d8c3cf8719023242ea22ec5c300fa14e42f4845c835b10bc0d581ad01c21b7c12088391cb2217c443914288df152c24685390122130423a805709a603dc289446b891a02440d584c101fa03dc56b430f861e0c4c1858a7e861f2aa41878a7688d3148c5548a7f156a283c2f987f488cf2ad4291894e88c3102c6264031812200c221dc5230875117e2d490ca880f1f441a288dd0efa10f40d184070b4e42da224c5f70852182446a88d71cb220a4224445d812202ea1a0c3412221112631082410892395222bd0c1168d04d61ee8135088e1cbc37181ea8893094488144478b861d2a09cc5c30271111619d8a3c8363104c89880a5044a009c0d8443fa222025c1a0443b835e2b6221cc40b063217cc7a84435944a0c6451d44199d1a435a1fcc5f707f10d3e3a9834e87f720bc04341f9883207e2010c02115b90fe6291885286ef1d8c38c402184de0084576431b810e27b2179c3d10efa0dda172c5a921a10b8e2d48b9c856f152466541f98c0a40cc39a8232829b14bc0a68f9c82b710840ad41b9820221348e783f1036606e44f4821503f2383200bcb73002e276a15ad03d030605747e74055814a0152010d0510041081e043801f13e626b44fd89f90a3a10343e78206854b1f3c4fd42458616091211ec40d089a222441489b90806181c59e82a513f1088e1858222840f181c126405585c20154171418b867a0ab46eb40b38bee2912038c5a908ad00ae291851f13e1008601080b3005601c41ac89871682181c213809b05762912038c021016600ac4c380b30dfe1114156802100562d042228f530f9e0d2c444882916360b4c86b8b7301b22912015c02b06b201c465986070f9e0864103897f1282442c11e8313081a4794201824d02c6169c2d4851d1342062c4ce420780e2181c1038a3d168e09ce212809a840f181c2138a2301371f3c2fb840d076100ae3e786ff088a0cf4156809b005625fc5868a3d0a460a14867402b8dfe111415684270f9e0cf404d90cd089a223c458888910aa20a410c827312e22504885820723ca00ac0b1917d1602233c1b085a703162682139c7cf0dfe111419e82ad013609cc142d17d0111026e1ee809a84e7148c21387cf04324334226888f116204cc2d3824d21da439c0c7818b8eca0ada059c2e5056a02cc4d3802103160a12059c021050a09cc3e684430166384a139c31100420a146598359084e062c3038a631856100c5d885a904e62ed20c5c3970167094c0c580b2850b0fec14282b5983a2df2142c311084e008422283dd183a0cf414287cd07f2037c6238b8d167e1b7c20582871226314c6278dc71b7a0384816428587ba0c44142809b9a4a061c8518dd71226026c7b382b4850b3074866834b111220a459f90d714c509ce0eb8be08137349475690a2812b058c3c040898c0e2c02010c0211389008e20589d0804300843e780870432008c4c38b410a460c7421384cb01120d6400a86070b5a22dc1b5840311aa0ef41e18a4510ba2d843028c33083e10ec14e877d074617bc36f8159050a3b4c2aa4089930e2d0429187cf088a3d4c58d834b1112223c41488b121ae22dc04a8a44804700843e78087011225fc189842701360d6401186070b5a264420183c31ca606a44a0888b1866208c735409b8f9e021c213831320ca25c42268887111e2174458809b128209cc58082f717b60bca139c0350dbe3d2407081aa81374194226888f116222244148971233a479481189a102c62c043b28eb881130084044809b06b2008c2d6831a81370084044831d0a461f3c0438219161a10d420e860508720dac09983c311b62d1c3f982730746026c36f871d0d6e2faa21cc5ad0b5e2c040ca8b56886b28f448980e1102102260448359004616b41b583c315c50226213831d0a461f3c04382190112107421a88d511c2217444891331ca6113c59283bd04e61df41d186df050910d645b8095812a2c02044c5230f9e021c866834b111e22c445b861f160216bc0e48afa8043008460e89fa804300840448f7f134d022601083f900423dfc5be8b5d0112109c1888b010c0e16b42018a630bfe2ed42f98dd90816008c59f44038bee3d0a010c02107f730744d34021983a2df410c8087171a2d74212831108061f3401087e116021da430385ad07f6151c2a48ebd1769100e1888e531112223c41488b10806408c1b08a6317b62ed2201cb0106b22cfc86b809514c50fee1e181a90b2a2314448887110c90fe63e68ccc82b7086422180df0fc2244c0ad8f8287d3151478343e7899618047688f391dc906d621e877d07ae06d47d143e38b8a11b41f18eb28757032c0ee41458a6641dc1d5814487cb0f5c10443e3899a13f475d813c87b7028c0ee411b89fa3b4423c811a87ab1514887400f8026003c0ec415b813a056a076c7d107320eb47aa405580aa1f9407641c581c2071412343c786260b821dccf030405052619c814885b311ec27d425182a205cc0014221905244c411085d304a106c60b481b083e7040c0f942ab8c6a1be416c417d82fa3a8c062902a83e71bf40f94143850e099c42182aa81170994045814281af0ffc1a480d683030c941448180875703f400d4265909a473c1fd81b3037232448479076840f) (ReplayFast.packedGroup 6 0x9bc0f48351000226d44f689ad06760ad4498406d85f60b7c137806d14a229841638a3280db07a413780890bee079c1c88ba30eca16b48208b8107a2335446e806d0306074217dc1e914dd0b7e1a890b1000101fe21486090be63fec8e888e100fe2c82163cef11cb6465207ac2c7085210b44ee40a1851e03d426780b901410b6629f8eb281f703ec06b42b794c22f9452442b5820606aa0b2c4cb02c90a8e0a68b008127106404941838c02153c0c182b50b02257c2b8837c85433c6446b41e38f5a45220efc75f0f15013e4e0804f03be078a027cd911b163614676804f1aad0a7e33d868c852b104c2fb822480570db4015892a840f0ffc1a486f505fd07c619282890836446a0f4c3510496000208dc5a913dd027e2fb89ac8103180426580fd01ee031416c801a800309bc0004023971a148c4c84001938a008c37f80450b0a2b4c010808709aa081c3e6829f0102155c3b28001052a1b3c53781a7013e0d5c0e9409f9b2218a46c6400180422b4c0228023040e0a7c04087010f9a027c0228ad3084e22e472c8887106a20a40d380870eca155c2d686ff0b0a008461c81d3054236246c885f71caa440c3ac82fb02c6028c483851b1b4223ac23c856902361b141d680010eaa1b2c34e866b1b15027e04085ad0b0a30e40e98aa10352027a040c42703d222e441a8e591052221c0f890e705f6146c11d8c39054236d45c4808116710a865198081149107c621381e9010e1f342d68d2102c6448c1e182a10be607c2150cc39171107c645c8837104620d445e82a283d3021c2d68ab718722a840d483c303d2451450841e99a4220bc0b18a8103e220940f4429f810e2aac150870106420a7c15b411b9da213342f48765075a1f0c3aa86e702350a7e36785ad085e069c796851b0eca0a7a15bc0870e0210bc19088b9106a20a45978a510826025411242a195560a8410342a39b521da415142a1885e2e741508da88547114c86183bd0eae1a9c3d942a18ed231f2103ca6f03961012011c04515a6008401182a3054a27b415089b513f6109c3038313056e169c16f89ad0bee0cec3b282071262032c09e42df8b0a26e215bc40313590a864f68701136a27ec2c289b913ea17cc19381a3035e0a82151c60d236e16b404382a307f60adc20281e71de2439c72c8a6311aa22dc099851b1282132c0658eb2856f16b43038abd084e0c4c2018a1085470fec1908430834b26c45f289dc804701143038ad30042008c0d282a3054a27b421390cd089a221c72c89b517ca08fc0d182a191ba27820d2c0230b0a16b40d28305085e069c45c88351cb220a444382a10f9e2cfc0f483c3191e2e32150c3050f9a021c528832110a208941138f2d1b66058c051851b173a1d946d08c8f07ce074c45d82a10b1506960d285f700fa0c845198223085e279c77841a5880a0b7a011c1a500460a9615289ec80470a8c1bb842f13da008c38089f48047181c2f985a9004637620d2c377085e107404387010742323c15b87cf034a2e3215bc1a7010e16140e982b7067a0ab46c042b7834e16b421790fd1e5a22e441a88bd0c0a460406481630a3643f45ce82b71dc90e8621788b91cb22354443840506c243f41338b3886ef26d418282df0e0211f2182cabd0f9e2aaa16fc30f05ee2384448907915550b1e303861b216e23840d78891171a27748ca89ca808b09bc022423587ce14520fac9410232298a0dbc4cb0a620b242f684930d961aca0d6c30d1e9104de63c8045808a2c0209ac5a7184d011609b8045026a007a0cac5c308dd04de09b8b0082db1f442a186eb1eaa1db43b986a70d961cea018c0cb066600c209bc137008904d63e8813480fb17dc50840498bee17cc505404595a600840248045176e1f346d6816d1b5a1f343bd8e9d060a1cbc1fe842307962af45d38b8d032a298c0db8bb50c1227ec03e83c3074106560ca81a58c1227ec03e83c3034a239c73d8e5902c6221c61981e9167d01163e78ba30f9a36b4022816d803e0f740d6872e808b36b43e787cd1d3a0c143978aab17020ff421183cb173a0114528816d13da06de1ee81ad86ee111a0b6c6090ef636b42d781a502da39ec1de87190b7e042a022c7cf0f9a0c141fe877b079643f45ce84231d3a2e04555804503ea27b40cac5c3036d011629181a1008901265808049160904e62f98bb480fb2ed42d789fa80932b4c01084510626012403e813921da046423b8015067a0bf46e8413980fa007c1898139032a0054837811920ca450409dc51d133901f623b807d02760b1a03ec01f0b860f7409c8187002a1dec20e8dad00fa042c2f185e90e3208d46378f108093012430481ac8093012416f85c302c21dec0db846b058f11f400a8471111220a48668a11044e072654080a712a506de0b0841d0c0a06440c38235017a05040db849080930724024835903422adc1898427136a0b1c508404983920c4c2388889105201240d090cd136a28446d98ab68093072419e8dd700923a64234891f129e36d4499447d8be62ada238c267150111465698021155611442388477803e36b422e4471a14208ca228c02115a62aac238845088e7170c235c53308d511c66d6845d039210bc87e89ed173a16bc85b9041034623745c04391965e27b45ce839114a111460108ad31556053487e82339332046629182da8093)))) (q (q (q (ReplayFast.packedGroup 6 0x186030817f974606bc5c040618c12235472c862100c208fa011c02b19762fdc125817f0056008c0ef81eb1cd2080c54083dd051e04d430f851b0206060a147c8e111222af413b913283d72fdc0f5428186c22ada0f5c203049605fc015802308fa077c54081eb1602181c11e836108ce187211ec8e1112208f413bc425154108f68d4913312a1080e125817f0056008c84b8aaa83f7083410185a721e505fe5fb802b00460f7411e81eb03be05fc73485f104ee0a045db813503f50a06205802b1cd217c418c81351ea109de59e8b25005639a42f88429035e04d485b417f8056008c0ef81eb047a2c0413b817f0be604e41c48b8882ff10a430481fb0b5209e45c6817f133d09e620583b1134107ee2058429216e3d440d781fa84ef008c015823d03be07ac58081e903e210a413ad0b7035e2c920f5c02b0046061c0f5423d8056008c64b8187212e07ac58081df224e182430d88d51cb22f945c041df88820f740c3841d042e0d1413b91d71ce6077a0fdc319171907a62f98b3882c32ca42d48b2a81df14748a540ad867617dc2148609063244cc8f28887111239644148621048244c40298151015a02940bb80ef101a2062085c2ed0f6d008e12580231502008c01581e912e2395c59784291466214459c90e700560f740b085a70b52042c59e41618c1200ac30d90b711aa235c0d18e59105223741128b2502c62f940f58b3c8047092c0118a1117ee008c0f4824b00562af44a98e5715560e7c0f98ab08047288c87381610c12186c46b8829223e058c011802b047a0cb41ee81fb20da03843e891830bce0ffc1fa82911ce60eb20fdc6090c36235c4148ad103f508f687381610c12186c01181e905a2268419584491331008e0b090e70c12186c470889103d200ac011894114c6395c8ca8a508047058487386090c36238444888d51cb207a411e89a7232a2664219802b07b2105430490b10faa41cc4d28be500460d1466a8d73122e15ca12cd195176908f6304861b11ae20a488f816315a2238444888d51cb200ac0f581fb0c4246540d18bb711ba08a65f28b8c83f700ac72b81f3172907ae1ee8dad0b861dec61e86f90de61bd40f58ef50f6d058612581fb142207ec0f4824b005605844a98ab70b52081c55d416183f607a4125802b157a254c55b8e570b522aac55d839f02c211cc55841fb83f600ac1ee85a714ba16a40858a60840f1a9c048848d07a907ee5fb81e90c1242c40fd85a913422ed40f9822b175507ee4d28bb703e608ac5d641ed972216a45c741e983d2439c0f681fb0c12186c46a8e59216208065808be517e629220fdc1e9067607ec30490e703da186c46a8e5921622c045f2909917e62c720fdc44103d2182487381ed0c36238444883e121a2235472c90b1160229445f284150faa41cc5248eff19a907b62d381e900560f740f681fb145a16a40858a2e83f70cec8588b010b52426459441f18b522ce20f6c1ed216207be58085a914b907b60f490990c12433c19d8441197e148c0f68b9a83d307a41258ab703db16a40e8410b9b5a1dec0858c3c83d3092c50881e921a2181c0e841e984962a020e8d0b11601042e08586f4832317dc51941838dfa403a0bfcf8907c105ee18b8a1281f70e1c8568a7881af06bc19f40cd868a35cc0bd806d843a1192030c42d1701013e0fd8f828047264401190cf164900ae036835100024244015800500da0d440008fc300ee0a92015c06d06a2000401581ed19aa0bbc1d1402b80da00ac1a88077000100ae03683590c0e00140f4804f005607bc30e88d51cb20d4c4da404f86a20004036822906b2181c00281e9105e027c027806113ba24a421d89ea8143148c56c406192620cec4d6404f936626c448f89af04e626a2002c06d06a2000402787cd010e0014860806d010e07a400a81d300da013c3e683510002080402787cd00da01840f4835906a2000418284411a72069c61a82bf05561bd45fa8c3680c3013c3e6806d06a2419c000404f80da0d440008087000a0d642d68015083607a402783451cde31ac62e88dd19aa0c7c178404f86a200040368087000a20bc0274005888231dc20d83250196028400280cc809f07a41a8800100da08a41ac80150b5a074c027830900c2069c6ca8d890f263f62030c07d05ee2384448833114d1013e0f4806d002a074c1ac85ad06a20004114844118ee021c20d8289009e028c06887a90df201840d38c351b2a362460d8cb50f3e1eb417a876e80c301f417b88d710522aac8818a10809f110420d8289000a0b2c03082c5019a306c17a836501ae081c12c836906ce3a9c69382791aa2013a050c41b05120c9406580a103e20b2c03080fb003501b61a8800117ee01b207ac5f313e9025616e8b8a80db07a4036809500ff021c15284550c0e07bc4fd89b513a227b44f9840b063210a428e8de880db0d440008c0900da025438082fb00fe0b7c4fa85f31a4205fc0c8841d042e27e44dc81d101e901fe16f806d012a34840bf870105f6064420e8217137207440c1807f06e107461a8800107760a3c00d827519a901fe0c19041170201fc5c441838c1217cc87e8b3905022e2204ac35121320002036c3510002302403689fb00da09bc04a8a6303ce2e9a04ac1e9157901b613781e900da060c4da89ed135a2744214831923ca025411e418380da) (ReplayFast.packedGroup 6 0x11e2138c588067004401185a7006643d404781df008e182430d88d7105206e2023c5a71522011c41488d70b86233c55341df811e29420dcc0ef1652061e79a8b1081df2b4414a8b8f02ea2d8a06cca0714ee2a8c0778aa8811f00cc87a85a7011e0364304861b11ae23844148891030e0b9c0dc8f3503be2ce20dcc1b9147a099c6628a288373423452441878b4e43d430480230306061c0c6c0231635061e30d88d710522b445b940d9811e169c0088107022e06144678ab700223cd4414888917ee2a341338186811f00cc87a85a701b21824214906d0c3642dc46b8829011e035479a818d1671023e2d390f50c36238444888d7105204540088023011e013c2018e5522062c5458c831304a1036601985a7009300440248117030a01cc30f40b584ce2a1c1cf8a8a8093008c54c808f14e60e7c549403380920bac2d380111556182430d88d7105202d406c8032816b2944024c5a7016a012401284290c12135404485f7080641b430d90b711ae014c4148e5522063cd40b88167012e0d040c6c6090bee186c470889104b1022687380d4809302d400880490b4e045c0c280890c35061e2e18a7c8113170c044418591ae20a479a8a6c822f004450840b58b4e04343048429022e150c05a81838046285a08bc4290c1213540088023011e17dc201906d0c3642dc46b8053105239548818151004e025c1a086090bee186c4708891232a2df2086c011020f008c54d40d99e6a2e7205ac5f7016a100a06ac6090c3600fe4708891007d02d630d830911ae20a48cc9102811f008c5218a41144e10e45014047940e3cd4552403f8852060c509403380462daa008c011049641440f84011983a02d422180330022146c2e380470312244c85a8cb11ece00fc1ce917f0419011e05a905101b600cc0118443122604340838ea30b8e32c40478046802300cc828824b067a0ab4008404788ea15fc81280468023372c2218cb11226142c6cb8010816b00cc04cc2191e7e110c14b8443013232c202fc05f0c3902ae41491e08133063423d8c02809f44cc5688b70806700cc8be8e6501b2013c04c8b010c0e41bc0908c1d16722e745c48bb5084a09e2027c24b004217cc01980d91cca45f409080991602181c2d4804f183a0ab405a80c1165e2e545d3840f01560e9a060c02319ee301a05ac5f3168e2c345a780b516b9013e019917d01322c042d481211f063994221824b183203640d98913183a3204156833d0c660bf40c28e3d1c7239046bd804f03c61e4c3cf8cfd1c7637fc1af8e3e816b103c10d4099837200ce14280b5158a414405a824b0042030408b8443030e029c86880410b4e07ec1ef87d50492397c68c809901aa46ec019820c83f730745cd4187816a297208bc96d127e265420782111cca1f544c68c6d0686061a060d17d0496008420480b520a22c0430380c112da28b458485f7084e0ec460e8b368183181c06081170bee01043fa8c1d16a9045e01084091472109c60e8a5b21ce0ec2060c607221625e42138c1d04f2267a05ad17d0886414408b80c11602181c1b088d511ae22fc4148f35016a080a060c44303f6092458081a301820d820fdca51022f045c2f98b010c0e16a41b088d7105207ec79a840d21a200840118e65119a2c3c58c821b884a0ec20fdcb0106c22384448811703f60084204834b147907ee580836111c222440fd82e718ae29220fdcb0106c2238444881170046289c8d4842518ae28fa08bc44320a2008c4d2836111aa235c45f882903f6045c05ac249034602d20fdd051134a0d84470889111ae20a410d80211e6a07ea10dd051134a0d84470889111ae20a401189411e6a259c10d8e651301086e2129133119a2612101c0231602260c1728b1083f724dc133893883e319f415341879cca263448980e10faa41fc06f83091f1e1b7c40b897882c3092c153413594c6148c4a040c191aa22fc05ac5d5100501f6122843480e72af428e8ab080c3086c2a78fcc804701cc03083510046008401590a51a4a01f2039c35100460114569802100c201cc13780b5005632ec67840b58c0e186c470889104ce2aaa042c95321a22842039c06106a2008c0108a8080c300ac0398c97005601cc1ee8061026a018404281610056008c65d8351008a16a4569842f00560f7430382e30816099c13c8c4d110e267c72c840717ca2632030c08502c20182042c08506a2008c02285a9040600aa042c02b00e6061c20e802315a610bc1ee907d216e068c4b890a3077202d406081fb068e02120b0c02b212e01ce01580731976439a039c351004600ac0228161044609d42d4829100e607c2148c3510046011413a85a9044605843038ad300560a4415581fd03e90aae525893f219a3132148c02b03d632ec4d0427584460584030c35100462b4c21780450c0e161485b861b0346238446e889104ce0182111ce31005507c665d8a5c80e70d4401180450b4e2b4c217802b07ba181c0f8830b04ce479444381631cb208fc0d1807283e30d4401180450056161465d912682c30d440118ad3085e00ac1ee80450c0e16140f888dd080e068c85b823f1cb2221c13a8161219a088a13ac7d506ad080e65d8b3882c332ec0b041f186a2008c56980450056080c65d81f08447088c2264203885e09d20f5c2af17dd077e46b882915a22bd20c1d1331441)) (q (ReplayFast.packedGroup 6 0x76c0568319232a4794443888902e2059c72c88290c420904001910280d3182403480e9145501a63049195111e22c44ac8a5880cf002c0088067157a004403480d5012e2a0206ac0230022023c20480eb13fe2824500851d049a17642ed8607065228346ee8a0480d3004408b8533150217dc7d583e70146440c414888906e9019e0088abd03e6035a029c829220a051a027c011156100ce0088a80804f002c013804f00ce014c01985f70bea295a019c4290c12035430d88d711c220a4448803280a743b421486090aae03540298403073e0c4c55f4067802206e408b806914fe019c73a8aae80d3008c008808f081201a453c8a710a3a109c16640698022045c05a839f00d1013e013800b21da03ba019c0330046013c58c40ef81de182430d88e11122235c4148429216e41b41688557022a076c00680d51caa0f3488140ef8022008c047811701ae29fc5578ad11052222446b82e7119e2a7c6ee8ab881d717dc2fa8a0881af004454081170022025e1cf8a6a80d3223c45888cf032a2ab2013c1cb001601a404b8609004e186a04bc4d50aae014c2fb803f0c3e146c7d5809108da171c04ac16520621322029c60903b641b4193861b00a6235c470882911224654006840901aa3d4472a910302e2059c21f4069802207cc0dc800b0022041c204809511c201a4448919314e102560088117119e03c455d406980222384448837480733afc2478ea2804f009c06a80339592172401c4027804607ec58c400d80a6008c1d78e552206009c0a88177012e0032005c00b173a01a400580330b5242cc5d1406980162e7400580490c120bac06b404980222aaa019c00b0022025402480d90c1200cc5258b9b165208ac5c740338022002c04a804901b21824011803300d220a446b8ba712b22e5206cca0714ee2aa45518957150901260058011173a01241758aab173a182406bc61b11ae20a40118a511e6a2daa04ac00b002207cc04a80d7154a292c5cd8b2906de2e3a06bc2eb004616a45288069105a20a445788d7015e035c8588ba081af18244ac90b103d902be53b8aa9154602bc12d409583e6002c175801100460364304861b11ae20a404a8a4b01de2ca204ac00b05d600440f980d90c12186c46b882900462944034c0ef030d01262d481ab174500ce528800b8092002c0198069031a02543e890b321823d5459a91e7163d0256214817523ca0c243e886a717a101a60198069012a00945fb80d70fa22d5c8ea90c11705035e21483bf12aa2eaa01cc40d0bee10a430482130046100c01c90b70c360ef40d188d511ae20a4112822702c60d541ad8299041221e46a08c7a812b10a479a81751052479444488d706160b9c1b0809516b61b045a34095a11a0252034c02315b900ce0198a1280ab0efc06b4033830600cc3e880552182286202ac21318da0ca2019cbf71479002e0248033001643d402a80eb029201a459b8f35104e20a472c88d70c420d840d1837f167501a62068609022a05a459889590a3a235446b908b00d2396441481730c4105a63048f351052235c4ac8ac2829300cc024800b21ea01540a48af921ea015407584291e6a05d4413882923ca396446b830b0c420d840d1816907162d620b4c42900aa43d4075817523ca3cd4414860911ae187428d83091fb21bf43be8300829303ac20684290c1204548ca8319110e22248c791e51cb220a428d817102ce18841208227014605a2075c40d004605245898b190a3a03ac8a041498c12008c0fd861b16fa46541cf888716da39642d48621070a2dba02ac60900aa28ac51880e9807e256202ad0f501aa182401f861d0a36015452d85a903e2297a02ac609232a25644438a531cb21f4c1bf400b809200cc02a80e900162ce4214817523ca2b2418981f31619002e019804900aa03a40c281db00162ed420685f7232a0c64444918f1052146c11380a303e605220b9c225079a089a0b4c00305a2050e0488339028d002e2fb84d50852182408a8f3502ea16a4413882923ca396444488d706160c64310824105ce18740298529116a203440f800a81d3061401180e9162a16a40d58b1681d306142fb8609004607ec30e851b16ee04540ed85a9041a16a420685f70852182410991950632080c4438889111a22448f282871cb2217441487f30ac205a40b9855b0c42090402980e91f561b7c1e381b10fda0e3c135838d0e9220543df862f0d76050c321871a841b06ac5bc4203881a17dc2148609232a0c64443888923ca3964414816902e618841208003044d07ee214802311c222440758e86830b10342fb84290c1200e485b861b077a068c46b8829201a0892075cac106322b6a02ac04900aa2972044c44110ea0c1c3b4826901d5015604485a903562982024c0110092045c0868185156e16a402a4185820e06144678ab700ab3cd44148bf711122a3413390b314f9012602a8033009207ec0088a8115620e7c55e41fb8022282c2d48a0d0a7207c63bd91be811f2a645398a93073e280a024c04900ab009408a801103f6080c20481f3037214cc04782111f561b7c0f88a7b1512099c1438427110e22248f2885d044205c40b38054811f282c2d4808e8407008c54a85a903562a5a0fdc011020e07cc08b81b9030a233c0f881ab156507c60ba91e503bf109c54641b9861e0a0a047c1ab1419) (ReplayFast.packedGroup 6 0x25a052c0a514f6014e1b08052814b235472c8a810c1210a412080e1004633dc0f483b1004a2cfa04bc4290c12008c67b81e907622cfa04ac00b001a25c2047cbf316b9002e005840b000601f41f08887111e396445880838c1210a412080e10c42068c6268217010606247ce8b0117ca3cfc77e8b4706f211e43b08c0281071824626805317ca0d845c48bf316ad01f6006896280d7396444382e680d301544c8400b8996003400186050022002c2988bf70fa232947aa86b3123a1b141d6400b8016000c3028011156e019e0c480610a5e059460281dd1d760504378848f1ca1002e00680030c0a085c00885570016009e7e690b300332fdc01287d100321d3c7aa400b801600340018011004e014e580803f842e18147e68551099602fc3bd813f1889009e2f983170c0e0d842d4823d01822fcc546400b80160036001872107ea42ac0bc822f019241dc8e081448007000c070800d007e009c02980830c121f446548423048220d4597882915a22e52029c027007e00340018011099614c403380530c021bac164806b00d238ac0898d77123a0874362868718fd01a630080610a623a5c084847b1dca424c2e3839d0d8a1b52029c0230fa22fdc87480191c562dac0cf805280cf05b401340539a3235a40ba8068804f00fc006800301c20044029806702060364304807d085e090441a8829004e000c008800d007e014c033810301b21824070807d085e17dc127851d172901f65a48b0704562d32029c00d174e00fc006800301c2014c59783f91331014e0088003001a00fc029807c810700440068aaa80fb008c5558b2f01c20fe403e8103133101f63048b6b173a3cd44138b4f1cb2043a03ac533010101a64ca80a71651014e29980f701fa0204751846d0b8e153c74f40498bea095a01fca51001b012401f800d0676258a024c011150200fc0088053213a00342fb804900d2222441481c9220501a67438267084a3314541405380222a045fb8011007e0034024c05312a500fe0018049007d017e5d587d9170d012630480e10852090472c888702062b2c1338ad2807f00cc008800d007e000c0818a8d23aa2ac201fc16d001a000c0088023020606e401f8a7314e2109c8f281750a6629ec3008061010100fe08681030bee00441ba88891052440c79a80a303ba2ada006c00301c2008c00681170c1210a41208e59110e00fc49b8a27081205ec226403f87c224d2006c003022e182407084290482396444381031466099c51e40038022008c001800d007e17dc024806914ee25a45938b110c12147c02f40698022000c006803f00922aac30489990106433a033c02300ce29dc4b48b2716222cb430491e323c1019e033860900d20cd48674069932608ac4cb40678bee02bc4a588b310624312024c025007e17dc00680110006008c0248a7712d22c4459686090822148c30e88d71052089c79a80a303ba2ca2024c03f001a000c0248609133201045d34049801a012201fca51001b000c006803f00d2019c19d801101f6036c3e88d1880cf00fc0088003001a10342fb833b00d203ec881882911120d2c06d8023011e0b9c03a806714e229d43038f9b160101d62fb91031052222441688571a320cec2068317193a307c05a83ed05520d7468a87891fb101a6006803f004a004402980670c0e06ac5804067867629fc291840d0bee026c126842514e22fcc53a4053867617dc05390c5062e327460f882d105210941de881311ae2af402085230266181c09785a7160201d410581c3154100fe0018962801b0044001803f01b60034029806700d228ac2fa825717ee2892034c60908160c5c62691d317ee28da033c34d00ce102c18b90ed2281019e0118a31144e28ac18e91de80a728244ff80fb0a3e0c5c68c8d0d1a1e0b4c39c8a0e807f008c0068117004a00fc5188a27063a148c2048191228100fe304840b07c231344438e59007e17cc52e8a3d01ba080201fc6090816313418b8025085245041d8851b14761bf47d5400d80062502005c01112a5000e005800d000500e61a1883b17c9003629d80078dd6403c39985c90fa203b435190e30e75000e0018ba7007e001c0018039001900fe00585331f56024423685c702ca26ec8d64039965e18241158b94804f2cb45688b92801b000c528400780222aac001c00d167e002c0138067000600345318069081a10a43048213022a008c5ae830b23aa099c8c791e516e2221c444852902e2396411088b50c4209040528006801b000c03380270016003401f8039012214e40298b3280d3169c2998fab012211b404a40398b4e0244236853f0982077424780b9018a153c01c403f8016009c0338003001a17dc18c9195231e222441491030146146c0a1400d885218242d3802300fa00345138409007e11344ac8887145614cc0a68e591f560e6451786f717ca28a41eb877d21821d6c0b286d50f6d00363049195111e22c44ac8a59232a221c72c8621034600347ce8a60801b46544438e590b4e2f94524843d0c42068c1eb877d076a0ffc048846d0a7e07fc260848f02f9000e58280670016155c0ed81f300d217dc001800d17e642c47ec8b3d0ed20c0c59240538bee182428e8959231e235c1848052801b18240118b130a3a256484588d511ae238472c88291122003431040038bee0b442148609022a))) (q (q (ReplayFast.packedGroup 6 0x10340ca80bb176202fc569831323ca11340b188871cb218840d181ff07ba2dca05fcbad010e07945c340878b92021a05dc02500f202dc28e8b0480f3004430485f70c3a2384448897b077a01e2045cbb502ea2df203cc8d511ae396441486211caa068c0b1804f8122327a012c079155601e4001808b064a0ccc1848011009e00942c280ba804b00442068a8d084e113444788b10049013e00180110756065403981df0bee013c892407980f2000a01dc0910a7e11b409e82d909fa0a6c3ae803a817701145468abd156e2a6c21380b986263162045c003011629ba05bc12b0005015e2fb805f072642da009c01300ad0046001812b002102d6199839712263e0c07c80f30d9a06cc648908f04b900460018011014b0cbc12f40578aa6015a008c0110006031c20f822d02f20ae41d48002802329440088a62810f0f5c3be83a30de21bdc3ad87a10215004600884090006021c21480b50be2439c87680cb014a28f4189844d110e14cc0a690571cb2247436482b70dd23d1c4b040a58006004404380b5014a43b205ac609081202b405a8a3d00d6147452c40b5815a10a430484090006032c51e8313089a3d444438e59047e09040d180e10b4e07741bf81ee815f01ac51e40878006284403cc10104ca030c03c401194c6004405a85f50a3a29140568087015d02d65228011015a021c022800308360bcc05a85f121ce43b43ef8061031e246c82b85330ea601d4129857523663eaa05ac42914b2292406581dd035e07bc85b40af8852182430e88d51cb208fc18a82b6814b032c29980a4815b424400140118006004450840a5864a401a04ac3cf019902263e8814a80c3180403040878b0a04da002c1db000900061a88000808b0d44022408582be0d3a040c0b7051501f60ed808680d71f3c1264067843204a201bc7cf076100460c080208007000c1ef80110b8e10dc3ea814e8067132c300853300c2020411a401d886e0f7c3ea85c9029d00460088b39006e00740088003031a31e458085a914661044035401d8066004657d8003212e000c04b80230022000c00e807d010a181c2d490d100cd0216044895280fb000c84b8085003a000c01183df0b9a0254052840f18f21f5458085a906c201ac09a88d51cb20adc03e82611dad02963048023148a43442d4809798f22c0204ac085003a000c0118089930e103c63c8b010b5201ac4a04085803a000c0088c791602181c2d4808480fb3914717835d06b6081450f406b8be605d402f406786c2235472c85f3003a00445088be51492250483e908d147900760018c790039017e30482a10c35013e3038aba803b007401bd0970005007600183df0022008c21b87d520fe116c1f9801d004f1df42b980ff076606fc48b401d87be0e542e6809120ba082c0aa81d880331a9c1f4400d8c0e1824553400395da000c565400b8b8612343ba845c8007000c006800b0792258a001c00d0016000c00890b300f900360058003006e17d420582cf040e2c12005c00b004600440018ab10ef6084c00687d1198a0b74636806a801b2ec48ca88871cb20072001cb010032009c1e486090006013c205802300be003403380838fb201a2006c5f508160b3c006823107e232fc5ae8b8d05f22df202fc019004e017c5fb806680d301a44c34067879217d420582cf134d017e22080270bea102c00c82cf0c12000c0278023001a08c41fa8067171a01545be402780162eb400c8003009e002c011805f004e102c3048b51189a2672013c00d04620fc465f802680d72dcc5a88329170d017e00c804f0aae002c011806b0fa2179c3b48b730606017a035cbf3004f2dcc5d882e9170d00660088abb00160044852840b0c0e009c0358019128a254c546851f048500660088003009e181c005800d04620fc465f90a5051e0062035c011004e01ac5fb807d957a10044a9406b8882008c0088003009e181c0138a9b001a08c41fa8067051e25645c681030dfa0222033c7d1065a0dea027c0370816008c02785f5059e019c0358b7b176e1f4463685f508160b3c5db87d104262d6c194812680d717d420582cf17ee2eda033c5f50046019c035807d0bea102c1678bb50fa231b42fa840b059e2ed43e8821316ae0ca48608b8880fb102c2d48f5106162b4a035c5f508160b3c5fb8b0480cf17d421486090816019c569830b1bb216a45bb40678bea102c167806717ee2dd2033c4290b5242dc5be81af211a2d82027c00b15e900de0088a6e804f002c027402585022aea00cc0730c3900361eb8130801700340018605042e004400580270006002c0068011006e181410b80191f99002e001800b0c0a085c2658fcd0aa202fc2e0848d0a5e02ec0e080bd2381002e012800b001a000c3028b010c0e0d844cc806721fa445c5cd40279f9a1bac2a88bf7036d009646a8e5900160044012807d2162071c555402591aa396400580111602181c03e8aab225a2f945a78bf31701002e04a8003004e002c0118cf7012e009405287d901062c6c0358b24814b00940118cf7012a025c2148003001602944438e59010502960118cf7089a0c7458c82e70149009604b84290c12009c04a800b004623544708e591122188412081a301c23e745808be5004a029667b844d063a073c5f98b22812f002c0194027801600340018011012a02943028217004e) (ReplayFast.packedGroup 6 0xe463c8b010b5a1f5421b80070086012c291861f11aa39644348051151a43043e38aa10ed209b2028d1c923b2115a025c7d50072076c05d40438cfa2cfc5ae8abd016a269a01cc9c5210a00e2020c007142207d464290ed07b6439a01cc0390242001c0018039004219f44fd89d113aa26b40209035126101061088287081e001c1fc804121ae03842ec8607104e091c4fc8fd7039a278201cc7d5218231e402180070006008c01c89da8087001c00189d48073001c00189b5000e000c0e9842f13a227e44f08287081e06bc6248038800f029400340338a6200b2003c0070c6d00b63758f550eda320c3b986ca800f09bc003402791aa39641144007800e2b7200ec3a51e690066353853d00a211b42e28239097e01940a08eb30c221d02007c5f7004d001e003860d014a46da003c7cd003a33340908007005a00641ac800f0066148c4e280b7144500ce052801d02421f34666802d000e0064044835880331f3474b802d0f9a007406f86df0fc21da46668121043231e40528b010c0e003c0448523006601f42d680b7149228f41a1842b03520f047f6801910de29744618c2f1d7900ce4f089d5135a029c4e8400f800e2504498800f132100b600e80a5000e058200ec02d18f200745808607212e37c43b48a6f138a0954571402d80c600760258007082e41d419183590f9a007480f802d00650076025841720ea288c00383590172007429185f700e2010a00ec0a5157a0c8c05c80a5003a2b4c8e4883510523cd457c404b8f9a3a5c025408994c627ec0078b8c8097022463c8b01017202fc2918c8f1446012c05b89d503d62742044c7cd1d2e02e4060852318f22c043038c8f011228445408093003a3402044c52318f200748738df10ed2030c51e81ef085e0222061c07116ae07ac59c40c18f9a3a5c05fcc79160202e40528b3f157a298c0f58b5c81731f3474b80b9212e001c3e680bb98f226944a9897f126210bc0d388b9106e43044368df113221da47f640b98f9a3a5c05c40718c0e01c479a40b9800e442c3e68c79134a254c4a0897f226a24c4860801d1322418c4d04039842600e205bc5ad0c0e4612053c42b0686104410890d7014e0a1c1868827105a3f5c42e88570bbe1ef43df81ad05c20aa407080e301ca09ac12381bb0346054a05ad1c901ce10bc41c885f19ba06b2052c67d014902b64f68255170102963e68e97000e1f34353853717a208ec19b409184e22aea003c09118f2001c58040918c1a46dc00390b31601012e4da800f1541009e5ce9127231900667458802800f30246478019000e000456e4019800e00640138033968e28f400789d4805b00b451189c5001f17dc00740278066001c00c8026805b2784524802d1541009e51185f7138a44d453740078f9a001c02582b120c20fcc1e98437004d012e3e68007086e42a456e8007006600645118ae314de418c021c01d15f500ce81a8006801f16b40074007800e18da016c5f72269001e33e816d000e00cc3e68043005601f4016404382da0c6a019c16d000e1f3403e87c11369003e0d48262800f05b4095800f03fa172401980190c0e1f3402580a508521bac29d876d1176001c07080fd01ee09047518e590086221c353850d012213248cd856b061207dc65e40a5801e07f43ec85c900661f34375853b1eaa1db445d80070ed203f407b8ea3008614343538091099215ac65e83bd15aa116456f40439ca214443ad9120801f00cc11b85850f9a151435380910b9a132476b86eb0e76196c23f800f0085022652e918b149100ce3e68e970f9a00645378021016a0d440ad4019803202940648089075600ca044c0890032029474482a50b5a302400086070b0a1f340568305034e02dc3e78b9d16d6323c1cd8b80816f2ed45be816f174e3fcc5be40ad9f06333485581d51e61029601d8089a12e18dc00cc16d003102064f089d513b60be44e8401998121f3400c800120a201f44da8081005b005c3758c8923362784184802c8103006408f831a80331f343758ca901120fc4118853b0122123c3538019042a342439d407991c2224422584271479017652281e71535015e0b6804f802600ee03e89c48063004c4f640258a3a01aa00dc40900d627ea009c003014a002e056800a80232e6c2d48ba08017004401280310122006c001800b0102004c29984cb019617dc5a79127085e43ec85b80e1034605fc28a8513028e0f5c3be8541076d006e001800b0196172401d400b8062009430480110bee000c02b812b0016006c30d81ed12b201e200dc0030022087c02b80250062006c005805c803714e404085cd01220f5c3be81b507460bcc37886f7009e06fc62f801b0f0a258417683ee809f0f5c1db804f20ba09fa03ccb9b06c22e8202bc031004a182400885f7032a02dc043805d00ae187202ec8d51cb2438202bc05d172900c605680030102009403c80bb0062004c00885cd0122015c21480bf0b52011489480b916f5004e0098472817f17340488429002210345ab831323ca11340058163110e2ecc72c862117ca068c1f28b888063000c01880110b9a024405f80568177000c1d580798022009405d80910b9a015c03c8bab0b52002c5d64079802201e405b80910b9a015c28e80bf976a002c2d48bb680af10a420686090bee36fc1de80568177009405b84290022)) (q (ReplayFast.packedGroup 6 0x2402786050192004c006821706a207cc014808d217e02246198f390896009c1d188870ef609f2016c00d0032001c2fd8a6e8033001c004804f0192018401680070012013c0098351003227e43bd8026805b001c004804f002600341a89051003207cc01389b50efa020200cc0070012013c30280c90026085c1a8808d0325002600c8c1d006e0064221800d001200ec03e83c5005a0a8c003807d0b5a0dac59f8317089e222c411806e805b00b4580803f00f900b600385ad06d604e459f80a905ed002601b8019005a110c0068217000e269c4988971063201f41e2844f1116208c026805316021dec14985bb006a067426684cf1f5e1a0c004405380fa16b4037404d801a006401b8971134e0c64003802d12620f14227888f116201f402989a08077006401689c4806f0064016882f007500ce3e88bf70065007e1ac860700ee1f4401c8007195208ec211851b14ce37a200cc0370fa2007c0068007009a000c03489b5003201f2034c00700061024304894d12623134146404d806e007c0068409000e20bc03b83590112181c03490a512a62ac4546851f009901a6303800700fa1f44204835100aa01a4626845680d3020c4984059862e0c7453f40378072003400f803700b2001c001821700d22af44da8953078a0dac2d385ad16021dec1498ec9033a1842034c609001a102410b800707962c042fd8055126227846268bf313a90166003800300fd00de00a8b010c0e20bc006840900b22af403990a512a601ac01b8a8d17e6024202cc607001a10241a88007085201540348c4d010a0c7401b91d300b22fcc5c34085811e2e32034c4290c0e001c4d3806921d62fcc012401f803e021400684090fa200e45808607000e2fdc6548f552182108c04b80030702365401980070006181c03e906f124e271c6f48dd90a3e046a04bc7d11eaa1dcc65484230eda1bac0038cc304761b1c35a906f0a361a8c16b8de8810b2c040068007010a000c4dc8097136a254c1e2836b1579025e00380030c0e10242fd8429012e03d46ec4085960220bc8378607001a10241a88007010a2fcc04880a7006e2af402a8b8c814f01a44a94085a0de181c0038089004a2af44d38c4d16b9009601b899d004a25fa013c6050192085c014808d217e460479c90e4801b003400380270342013a006c02720a2001c013804f01920034030c533075605b41f1400d8072009c00380130c1a279487e800d009e0d4430d88d51cb21814064821702da00a404690bf18663ce41d180b68087142c7724027804e007e01f801e804f00e40138c1d174e009c60e804300722c04016831b0222266403082ad0a4600e418d81d70996110c00389ed0b5a187c46d88d910261fcc411808517020f04037c1230b8a065a030c1d70222085c79f80610996180c22180d3053a188c2808c470332354c36886c905ea01bc1d68719053d010e01c8027005a18344f28b011332085c1a88c1d063618142658fcd0222151c02182ad0072181c5d3831b21fa001c30d88d91046236c3f9881311ae22f45ce89ed02de1594231808505862e02042c6050a46001c64386df0e3a1adc28080cf014d010e30282171f9a30cc06981591d9614bc772402d800e0aec0014027842e009c016877b003e152c14985bb033a133c752812509d23a7a016c039001a009c0568085005a3f645fb8bf30ed227ac0218aa8805b00e405d882f005a2e9a05dc00700fa42844f189b11252095c4e9408586a200e400380030b92173c0388c63010a02d6003899715522d3419a82da815b00e400680b5063620bc05d8fd917e61da40568aaa81771bfc156833d1332148c74c40b5804e0d4401c8007000617240388999016602167ec8e9704f62fcc3c480851ead009e05a803f016a181401c90fd042e001c3068b01001a266405e89e5105e186c46a8e59017602fc5fb8bf3004e2af205fc039037a00b629887d1005902ee01c90fd001a001c30689e50c36235472c8fcd01760acc7ec8e9717e605640ae87950f26358c0d240bd8c0a085c01c8007000630cc661817905662e9c05dd0fd0167001c05940b9800627b205ac03921fa007c00680b5003e2c0400383610c3a265428f8b8e816b00e400f88d51cb2266405a8cc5016d02d601c90fd016a2fcc05bd0e1155502d600381bd01672aac08c8b4e814f028c05e81c502590296052899f062e2cda052c31d063225b204bc2d5125e0c5c4e7409392660dac507408da17e02347e6401f800e007c00a8002812310a413b40898852077a03ac14d174501c685090fd0b9e0c82032c00713da24c419d89b480c727b449889d10fea2752028c1f3009d00e684c80388097001c001802313b5010e12a8b8c807300e40ed80010086012c0108ad300fa3a240598c79000e2a6c2028b7a8097012c01c807d00863a240288c7914c101461fb88271cb21f5463c903521820242025c00700723dbc03e80431d1228f481a85ad0c0e001c508842f080a069c45c85d121ce20dc29980610fe201d42c984811e9d010e04b8007007201f402181f9004219f42d68f6f147a04d43ea8ccd1be2187c524876911aa0d0c1e0842b03521fe2021c03903b6000433e804315a631e458085ad130e2a6c00391c91cb223548d28b7c808700e402187d5002a2c044b18a6f0b5a181c00380511cb223540e5861a8087) (q (ReplayFast.packedGroup 6 0x3421380070006008c01c802b00160d64000800503fa43ac4a9899108be2682006c039000e000c015800b001a003e0168000801b2b4c0038039000600ac0058aab133201245ca4005998a0002001c0090006008446680008007001c000805700062fdc00040038002002401c8ad3000a00b400140058012261a001ca9b000e01245b94001800600ac00080070046110463b800505123a5c7ec86fd07ba1de43c4879318ea04241838eab199e082a002c41b079e01b404a8345101e35cc1c1400380122df4000800700a2002400680050002003c0018111000e0174025400f801a001400083590c0e003c0048c3f17e6280c4a48273151d003e004800d000a001c4c3833b14890036000800700a2085c0028001001200340018605001e044454d400f8012001400180010852012c8588fd91f9a2c043b485470b5a0472006c001001200344178a9b020a005a006c359105e181c0008009000e2dcc4ac88d51cb22fcc5f28b608007001c03e80031392249420089d8800b002401c8b6a800300240038021000a004c0008a9b000e0014009800100122df4003800d00122b4c00280130002003c0f38609009e109c01c831300223d4c22688871cb209040708a450c0a03242998399203a00a2008c00703ce00245228007009e004c3028c33042e032c29984cb1d660232007c0070026276a002c0090042003c0028a9b00720024007800515a60034003860900223d4c6268986801f00240108a6f00122b4c0068021000e003c00a833b0622012457a882f026a010200ac9a700122b4c006800f00220054417800106b20c4c8858609084e001c0fa840323ca16a40b18caf13410056008835915a600344d390eb084e04ec30480070c3a235472c8be5047e0c544c84011801a00245698007130e0cec0248a45105e2dca007c609000e008c00189c908c22492006c0090072001c006801300022daa006c009007200340028b6a801b002401080390096003c0068aaa801f01c44f6400d801e00342c2800915a600e40038015023241f44f58b6902ae004200ac0391331003e004802115a600e400390a1046602d2006c0090072001c02283590006275a004c00f00fa00240b68009001e01f401c802c8013003c006807d03e6002400780070bee00547d4800d20a2022200ac00d20a2003c00480071ede01f401c8075001e00e40b584110bee001c5558b9d0b5e017a004c019001e01f400681f30012003c00a801b00fa00740a68a60803b439c0038a1100f2297430485af0c35006e00385fb14210066828800d800e003c03e81db00120d4401c800d078a00642218f831226068c00d85f71ede05ac1fb8fa9200602c4580835910560fac2d385af006a4364210809d10ce0d8c052805b0eae18042be401b8032092c0048039001e00644898443001a0f141a8801b16020d643bd803521b20ab419e8421013a143c6e3805b03c6167a00dc00f00fa006422180090072076c26589131f06086400685850c0e006c300806703ae3cfc6208379190e1d84285804309f2034401e91bb1de60ab4017401b8812439c0134019801a003c00380190bee079c7b7900306b201644a94019801e006c00680090032074200dc00d0072003c003801b0bee079c7b7900306b2427200dc00f001a0f140048039000e00641ac82ad03160cf46e387ad1b9a003400783c503b6002400380191602102403e8351029a066c5088d5d03c2182419f4019878a001c2fd85ad01250036006824b001a08640048039001e076c003807d06a2132c00a8f6f02d62c041ac8293055a0cf48224015801200e4528400d801e001c00680151ede074200ac0090072001c007800d0642281c527893d0c12148c30e88d51cb247645f98a46801f006460e800f04960062007c01920a200742fb8039001e0054003893113f6275403185230062006a00ec00f001226b200ac00f007227b2007c019183a0064007801f000e000c61f84090072002c1ac8607046e00241a88027002a269c107837300f6109c8f28bb10132022a00ac009000e00e4005800306b2181c2048c3f003e009c00a801d01320094213897f16a2478c653401d800e0074291897f13420dcc023401d881201ac5ab91290039009e5318135015d007e00490e7013243b2007c019001200e400380030642002c1ac8607002a29445d389990a46003c30e809911ae02ac5ca4019800e006402b80268033009c00c8409001200e4003802d21da007c0018032803f1f447aa87730eda1bac003823b0d8e1ad400f851b0d460b5c8a040278012001c0138013009e027c0f98019081226b44ea808913f60c4c22691e5111205d441489f50582028c03040318c0e0d62013c019001200e4003803300060d64204800906a2001c303802717e6029c048803100aa0cec52440278c0e00240448027006100ce03289ac806328444a9809b1579009e30384090012001c0138c4d0889009e3038409000e0154004894112fe26441b984030b52021c4d04019800e006402b80190072009c016c2bd0065009e5fb8039000e02ec63180028033006401c8007006200e400383590171006601c8007006216140048039000e00347ec877d064226645558ba7170205fc050400d801200e4190899901662e9a004c0070012013c0b680070012013c06480610012414400c802d000e) (ReplayFast.packedGroup 1 0x14d458180010012000c4668020800700045fb8007000600e4015800b001e2b4c0028a6f000e012457a400595a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31528 : (runProg 6 (evenMask 217) (s31528,get4 s31528 0) p31528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h80 h84 h100 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have good : Claims4 f s31528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z611,Z5059,Z611,Z611⟩,⟨(R u93 Z1494 93),Z6098,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R (R Z7482 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3595,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5220 u62 62) u126 126),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1765,Z6390,Z1765,Z1765⟩,(R u113 Z2605 113)⟩,⟨⟨(R u103 Z335 103),Z3829,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1197,(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),Z1197,Z1197⟩,⟨Z1975,(R (R Z6886 u16 16) u80 80),Z1975,Z1975⟩,Z2844⟩,⟨⟨Z492,Z4826,Z492,Z492⟩,⟨Z1359,(R (R Z5661 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2187,(R (R Z7295 u16 16) u80 80),Z2187,Z2187⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),(R (R Z5084 u20 20) u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z6174 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2461 u16 16),Z7526,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z244,Z3642,Z244,Z244⟩,⟨Z1108,(R (R Z5256 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u100 Z1850 100),Z6466,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u124 (R u100 Z2662 100) 124)⟩,⟨⟨Z363,(R (R Z4735 u20 20) u84 84),Z363,Z363⟩,⟨(R Z1227 u20 20),Z5448,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2046,Z6950,Z2046,Z2046⟩,Z2867⟩,⟨⟨Z511,(R (R Z4887 u62 62) u126 126),Z511,Z511⟩,⟨Z1395,Z5739,Z1395,Z1395⟩,⟨(R Z2237 u111 111),Z7318,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u124 Z3091 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z748 u16 16),Z5120,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6262,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2525 49),Z7681,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z284,Z3719,Z284,Z284⟩,⟨Z1139,(R (R Z5314 u20 20) u84 84),Z1139,Z1139⟩,⟨(R u100 Z1866 100),Z6566,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2758 u62 62)⟩,⟨⟨Z398,(R (R Z4766 u62 62) u126 126),Z398,Z398⟩,⟨(R Z1253 u84 84),(R (R Z5519 u62 62) u126 126),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2070,(R (R Z7077 u16 16) u80 80),Z2070,Z2070⟩,Z2890⟩,⟨⟨Z547,(R (R Z4947 u20 20) u84 84),Z547,Z547⟩,⟨Z1416,Z5958,Z1416,Z1416⟩,⟨(R u100 Z2277 100),(R (R Z7415 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5181 u62 62) u126 126),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1658 u80 80),(R (R Z6330 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2557 113)⟩,⟨⟨Z300,Z3764,Z300,Z300⟩,⟨Z1170,(R (R Z5357 u20 20) u84 84),Z1170,Z1170⟩,⟨Z1940,Z6694,Z1940,Z1940⟩,(R Z2810 u39 39)⟩,⟨⟨Z455,(R (R Z4795 u20 20) u84 84),Z455,Z455⟩,⟨Z1327,(R (R Z5596 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2152,(R (R Z7193 u16 16) u80 80),Z2152,Z2152⟩,(R u124 Z2986 124)⟩,⟨⟨Z569,(R (R Z5000 u62 62) u126 126),Z569,Z569⟩,⟨(R Z1460 u84 84),Z6030,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2312 45),(R (R Z7443 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z615,Z5064,Z615,Z615⟩,⟨(R u29 Z1501 29),Z6114,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R (R Z7487 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u100 Z176 100),Z3615,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u93 Z1070 93),Z5228,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6410,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u103 Z342 103),Z3845,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1201,Z5424,Z1201,Z1201⟩,⟨(R u103 Z2010 103),Z6918,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2849⟩,⟨⟨Z498,Z4838,Z498,Z498⟩,⟨Z1368,(R (R Z5691 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2197,(R (R Z7300 u16 16) u80 80),Z2197,Z2197⟩,(R u124 Z3079 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z714,Z5090,Z714,Z714⟩,⟨(R u29 Z1556 29),Z6190,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),Z7530,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z262,Z3649,Z262,Z262⟩,⟨Z1116,Z5264,Z1116,Z1116⟩,⟨(R u100 Z1854 100),Z6498,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2681⟩,⟨⟨Z372,Z4740,Z372,Z372⟩,⟨Z1235,Z5457,Z1235,Z1235⟩,⟨(R (R Z2053 u36 36) u39 39),Z6958,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,Z2873⟩,⟨⟨Z522,Z4904,Z522,Z522⟩,⟨Z1402,Z5798,Z1402,Z1402⟩,⟨Z2243,(R (R Z7401 u16 16) u80 80),Z2243,Z2243⟩,(R u124 Z3095 124)⟩⟩,⟨⟨⟨Z88,Z3498,Z88,Z88⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z5136 u62 62) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1627 u16 16),Z6291,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2529 49),Z7790,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z288,Z3729,Z288,Z288⟩,⟨Z1144,(R (R Z5323 u20 20) u84 84),Z1144,Z1144⟩,⟨(R u100 Z1870 100),Z6586,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2770⟩,⟨⟨(R Z403 u80 80),Z4771,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1287 93),Z5533,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z7082,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2916⟩,⟨⟨Z555,Z4953,Z555,Z555⟩,⟨(R (R Z1438 u20 20) u60 60),Z5974,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 Z2284 124),(R (R Z7425 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,(R (R Z5197 u20 20) u84 84),Z936,Z936⟩,⟨(R (R Z1735 u33 33) u36 36),(R (R Z6343 u16 16) u80 80),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,(R u49 Z2576 49)⟩,⟨⟨Z314,Z3793,Z314,Z314⟩,⟨Z1178,(R (R Z5367 u20 20) u84 84),Z1178,Z1178⟩,⟨Z1957,(R (R Z6733 u16 16) u80 80),Z1957,Z1957⟩,(R u103 Z2819 103)⟩,⟨⟨Z466,Z4802,Z466,Z466⟩,⟨Z1342,Z5604,Z1342,Z1342⟩,⟨Z2164,(R (R Z7201 u16 16) u80 80),Z2164,Z2164⟩,Z2999⟩,⟨⟨Z579,Z5007,Z579,Z579⟩,⟨(R u29 Z1472 29),Z6046,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5071 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z6130,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2447,Z7494,Z2447,Z2447⟩⟩,⟨⟨(R u100 Z185 100),Z3619,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u93 Z1083 93),Z5236,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1800 100),Z6426,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R Z2649 u36 36) u60 60)⟩,⟨⟨(R u103 Z346 103),Z3856,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1209,Z5432,Z1209,Z1209⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z6939 u16 16) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2855⟩,⟨⟨Z502,(R (R Z4847 u62 62) u126 126),Z502,Z502⟩,⟨Z1382,Z5719,Z1382,Z1382⟩,⟨Z2210,(R (R Z7304 u16 16) u80 80),Z2210,Z2210⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z720 u80 80),Z5098,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),Z6206,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z7553,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z269,Z3677,Z269,Z269⟩,⟨Z1124,(R (R Z5283 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u100 Z1858 100),Z6530,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u113 Z2714 113)⟩,⟨⟨Z380,(R (R Z4749 u62 62) u126 126),Z380,Z380⟩,⟨Z1242,Z5474,Z1242,Z1242⟩,⟨(R u103 Z2059 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2879⟩,⟨⟨Z536,Z4926,Z536,Z536⟩,⟨Z1407,(R (R Z5812 u62 62) u126 126),Z1407,Z1407⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z7405 u16 16) u80 80),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R u124 Z3099 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z901,(R (R Z5146 u62 62) u126 126),Z901,Z901⟩,⟨(R Z1632 u16 16),(R (R Z6302 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2549 113)⟩,⟨⟨Z292,Z3739,Z292,Z292⟩,⟨Z1148,(R (R Z5336 u20 20) u84 84),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6602,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2779⟩,⟨⟨(R u1 Z408 1),Z4780,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R (R Z5557 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z7088,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z560,(R (R Z4964 u62 62) u126 126),Z560,Z560⟩,⟨(R u124 Z1443 124),Z5994,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2298 45),(R (R Z7429 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z5208,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u100 Z1751 100),Z6354,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z325 u39 39),Z3799,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1182,(R (R Z5384 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1966,(R (R Z6781 u16 16) u80 80),Z1966,Z1966⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z476,(R (R Z4811 u62 62) u126 126),Z476,Z476⟩,⟨Z1349,Z5621,Z1349,Z1349⟩,⟨Z2177,Z7208,Z2177,Z2177⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R Z588 u16 16),Z5025,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1484 93),Z6062,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R (R Z7464 u16 16) u80 80),Z2329,Z2329⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3412,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5076 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z6146,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2457 u16 16),Z7516,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1098,Z5243,Z1098,Z1098⟩,⟨(R u100 Z1846 100),Z6446,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z2653 u20 20) u36 36) u60 60)⟩,⟨⟨Z356,Z3875,Z356,Z356⟩,⟨Z1216,Z5439,Z1216,Z1216⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6945 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2860⟩,⟨⟨Z507,(R (R Z4857 u62 62) u126 126),Z507,Z507⟩,⟨Z1388,Z5733,Z1388,Z1388⟩,⟨Z2223,Z7309,Z2223,Z2223⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z741,Z5108,Z741,Z741⟩,⟨(R u93 Z1590 93),Z6242,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7573,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z277,Z3691,Z277,Z277⟩,⟨Z1133,Z5299,Z1133,Z1133⟩,⟨(R u100 Z1862 100),Z6546,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2744⟩,⟨⟨Z389,Z4754,Z389,Z389⟩,⟨(R Z1249 u84 84),(R (R Z5492 u62 62) u126 126),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 (R u100 Z2063 100) 103),(R (R Z7073 u16 16) u80 80),(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,Z2886⟩,⟨⟨Z543,(R (R Z4940 u20 20) u84 84),Z543,Z543⟩,⟨Z1411,Z5879,Z1411,Z1411⟩,⟨(R u100 Z2270 100),(R (R Z7409 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u124 Z3103 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3533,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z926,(R (R Z5163 u62 62) u126 126),Z926,Z926⟩,⟨Z1654,(R (R Z6314 u16 16) u80 80),Z1654,Z1654⟩,(R u113 Z2553 113)⟩,⟨⟨Z296,Z3760,Z296,Z296⟩,⟨Z1160,(R (R Z5345 u20 20) u84 84),Z1160,Z1160⟩,⟨Z1931,Z6626,Z1931,Z1931⟩,(R Z2784 u126 126)⟩,⟨⟨(R u65 Z441 65),(R (R Z4786 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1318,Z5573,Z1318,Z1318⟩,⟨Z2138,Z7174,Z2138,Z2138⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z564,Z4982,Z564,Z564⟩,⟨Z1451,Z6014,Z1451,Z1451⟩,⟨(R u45 Z2304 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3589,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z981,Z5213,Z981,Z981⟩,⟨Z1755,Z6374,Z1755,Z1755⟩,(R u49 Z2591 49)⟩,⟨⟨Z331,Z3818,Z331,Z331⟩,⟨Z1190,(R (R Z5399 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1971,(R (R Z6791 u16 16) u80 80),Z1971,Z1971⟩,(R u127 Z2831 127)⟩,⟨⟨Z486,Z4819,Z486,Z486⟩,⟨Z1355,Z5639,Z1355,Z1355⟩,⟨Z2183,Z7213,Z2183,Z2183⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨Z599,(R (R Z5045 u62 62) u126 126),Z599,Z599⟩,⟨(R u93 Z1489 93),Z6078,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),(R (R Z7473 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z612 u80 80),Z5060,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),Z6102,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3596,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z988 u81 81),Z5223,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z6394,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u103 Z336 103),Z3830,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1198,(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),Z1198,Z1198⟩,⟨Z1976,Z6887,Z1976,Z1976⟩,Z2846⟩,⟨⟨Z495,Z4827,Z495,Z495⟩,⟨Z1360,Z5673,Z1360,Z1360⟩,⟨Z2188,(R (R Z7296 u16 16) u80 80),Z2188,Z2188⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z693 u16 16),(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,Z6178,Z1553,Z1553⟩,⟨(R Z2482 u111 111),Z7527,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨Z1111,Z5259,Z1111,Z1111⟩,⟨(R u100 Z1851 100),Z6470,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u124 Z2665 124)⟩,⟨⟨Z365,Z4736,Z365,Z365⟩,⟨Z1229,Z5450,Z1229,Z1229⟩,⟨Z2050,Z6952,Z2050,Z2050⟩,Z2869⟩,⟨⟨Z512,Z4890,Z512,Z512⟩,⟨Z1396,(R (R Z5741 u62 62) u126 126),Z1396,Z1396⟩,⟨(R Z2238 u111 111),(R (R Z7398 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u124 Z3092 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z767,Z5123,Z767,Z767⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6270,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2526 49),Z7705,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,Z3722,Z285,Z285⟩,⟨Z1140,(R (R Z5318 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u100 Z1867 100),Z6570,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R Z2760 u62 62)⟩,⟨⟨(R Z400 u80 80),(R (R Z4768 u20 20) u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1255 29),Z5521,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2072,(R (R Z7078 u16 16) u80 80),Z2072,Z2072⟩,Z2891⟩,⟨⟨Z548,(R (R Z4948 u20 20) u84 84),Z548,Z548⟩,⟨Z1419,Z5962,Z1419,Z1419⟩,⟨(R u124 Z2278 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5188 u62 62) u126 126),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1712,(R (R Z6334 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2558 113)⟩,⟨⟨Z303,Z3765,Z303,Z303⟩,⟨Z1172,(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),Z1172,Z1172⟩,⟨Z1943,Z6698,Z1943,Z1943⟩,(R u127 Z2815 127)⟩,⟨⟨Z459,(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),Z459,Z459⟩,⟨Z1330,Z5599,Z1330,Z1330⟩,⟨Z2156,(R (R Z7195 u16 16) u80 80),Z2156,Z2156⟩,(R u124 Z2987 124)⟩,⟨⟨Z573,Z5003,Z573,Z573⟩,⟨(R u29 Z1468 29),Z6034,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z616 u80 80),Z5066,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1502 29),Z6118,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R (R Z7488 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z178,Z3616,Z178,Z178⟩,⟨(R u93 Z1076 93),Z5231,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6414,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u113 Z2617 113)⟩,⟨⟨Z343,Z3847,Z343,Z343⟩,⟨Z1203,Z5427,Z1203,Z1203⟩,⟨(R u103 Z2013 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2850⟩,⟨⟨Z499,Z4840,Z499,Z499⟩,⟨Z1369,(R (R Z5696 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2198,(R (R Z7301 u16 16) u80 80),Z2198,Z2198⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z715,Z5093,Z715,Z715⟩,⟨(R u29 Z1564 29),Z6194,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z7533,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z263,Z3651,Z263,Z263⟩,⟨Z1117,(R (R Z5266 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u100 Z1855 100),Z6502,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z375 u16 16),Z4742,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1236,Z5458,Z1236,Z1236⟩,⟨(R (R Z2055 u36 36) u39 39),Z7021,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,Z2875⟩,⟨⟨Z524,(R (R Z4905 u20 20) u84 84),Z524,Z524⟩,⟨Z1403,(R (R Z5800 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2246,(R (R Z7402 u16 16) u80 80),Z2246,Z2246⟩,(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z5141,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1629 u16 16),(R (R Z6294 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2530 49),Z7811,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z289,Z3730,Z289,Z289⟩,⟨Z1145,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6590,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2772⟩,⟨⟨(R Z404 u80 80),Z4773,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1292 93),Z5536,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z7084,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z556,Z4954,Z556,Z556⟩,⟨(R (R Z1439 u20 20) u60 60),Z5978,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z7426 u16 16) u80 80),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z954,(R (R Z5199 u20 20) u84 84),Z954,Z954⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z6346 u16 16) u80 80),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u49 Z2577 49)⟩,⟨⟨Z321,Z3794,Z321,Z321⟩,⟨Z1179,(R (R Z5368 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1961,(R (R Z6749 u16 16) u80 80),Z1961,Z1961⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨Z471,Z4804,Z471,Z471⟩,⟨Z1344,(R (R Z5606 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2170,Z7202,Z2170,Z2170⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z580,Z5008,Z580,Z580⟩,⟨(R u29 Z1473 29),Z6050,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5073 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z6134,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2449,Z7503,Z2449,Z2449⟩⟩,⟨⟨(R Z188 u84 84),Z3620,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1091 u81 81),Z5238,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z1808 103),Z6434,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨Z347,Z3861,Z347,Z347⟩,⟨Z1210,Z5434,Z1210,Z1210⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6941 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z2857⟩,⟨⟨Z503,Z4850,Z503,Z503⟩,⟨Z1383,Z5721,Z1383,Z1383⟩,⟨Z2211,(R (R Z7305 u16 16) u80 80),Z2211,Z2211⟩,(R u124 Z3084 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z721 u80 80),(R (R Z5100 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),Z6218,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z7555,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z3679,Z270,Z270⟩,⟨Z1125,Z5292,Z1125,Z1125⟩,⟨(R u100 Z1859 100),Z6534,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u113 Z2720 113)⟩,⟨⟨Z382,Z4751,Z382,Z382⟩,⟨Z1243,(R (R Z5479 u62 62) u126 126),Z1243,Z1243⟩,⟨(R u103 Z2060 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2881⟩,⟨⟨Z539,Z4933,Z539,Z539⟩,⟨Z1408,(R (R Z5841 u62 62) u126 126),Z1408,Z1408⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z7406 u16 16) u80 80),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3527,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z5158,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1643,(R (R Z6303 u16 16) u80 80),Z1643,Z1643⟩,(R u113 Z2550 113)⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨Z1154,(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),Z1154,Z1154⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6606,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2781 u126 126)⟩,⟨⟨Z429,(R (R Z4782 u62 62) u126 126),Z429,Z429⟩,⟨Z1309,Z5566,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z7089,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z561,Z4968,Z561,Z561⟩,⟨Z1445,Z5998,Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R (R Z7431 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨⟨Z139,Z3581,Z139,Z139⟩,⟨(R Z962 u17 17),Z5209,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u100 Z1752 100),Z6358,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u49 Z2588 49)⟩,⟨⟨Z328,Z3800,Z328,Z328⟩,⟨Z1183,(R (R Z5386 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1968,(R (R Z6782 u16 16) u80 80),Z1968,Z1968⟩,(R u127 Z2828 127)⟩,⟨⟨Z477,Z4814,Z477,Z477⟩,⟨Z1350,(R (R Z5623 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2179,Z7209,Z2179,Z2179⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨Z593,(R (R Z5027 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1485 93),Z6066,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R (R Z7466 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3413,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5079 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z6154,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2458 u16 16),Z7520,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,(R (R Z5245 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u100 Z1847 100),Z6454,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R (R Z2654 u20 20) u36 36) u60 60)⟩,⟨⟨Z357,Z3881,Z357,Z357⟩,⟨Z1217,(R (R Z5441 u62 62) u126 126),Z1217,Z1217⟩,⟨Z2030,Z6946,Z2030,Z2030⟩,Z2862⟩,⟨⟨Z508,Z4872,Z508,Z508⟩,⟨Z1389,Z5734,Z1389,Z1389⟩,⟨Z2224,Z7310,Z2224,Z2224⟩,(R u124 Z3088 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z742,Z5111,Z742,Z742⟩,⟨(R u93 Z1591 93),Z6246,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,Z7638,Z2522,Z2522⟩⟩,⟨⟨Z281,Z3694,Z281,Z281⟩,⟨Z1134,(R (R Z5301 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u100 Z1863 100),Z6554,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2747⟩,⟨⟨Z391,Z4755,Z391,Z391⟩,⟨(R Z1250 u84 84),Z5495,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 Z2066 103),(R (R Z7074 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2887⟩,⟨⟨Z544,(R (R Z4943 u20 20) u84 84),Z544,Z544⟩,⟨Z1412,Z5907,Z1412,Z1412⟩,⟨(R u124 Z2271 124),(R (R Z7410 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3104 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3534,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,Z5174,Z927,Z927⟩,⟨(R Z1655 u80 80),(R (R Z6318 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2554 113)⟩,⟨⟨Z297,Z3761,Z297,Z297⟩,⟨Z1165,(R (R Z5348 u20 20) u84 84),Z1165,Z1165⟩,⟨Z1935,Z6638,Z1935,Z1935⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z446 65),(R (R Z4790 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R (R Z5575 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2140,(R (R Z7188 u16 16) u80 80),Z2140,Z2140⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z565,(R (R Z4989 u62 62) u126 126),Z565,Z565⟩,⟨(R u124 Z1452 124),Z6018,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2305 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3591,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z983 u81 81) u84 84),Z5215,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1756,Z6375,Z1756,Z1756⟩,(R u113 Z2602 113)⟩,⟨⟨Z332,Z3821,Z332,Z332⟩,⟨Z1193,(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),Z1193,Z1193⟩,⟨Z1972,(R (R Z6792 u16 16) u80 80),Z1972,Z1972⟩,(R u103 Z2832 103)⟩,⟨⟨Z488,Z4820,Z488,Z488⟩,⟨Z1356,(R (R Z5641 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2184,Z7233,Z2184,Z2184⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨Z600,(R (R Z5052 u62 62) u126 126),Z600,Z600⟩,⟨(R u93 Z1490 93),Z6086,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R (R Z7477 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z613 u80 80),Z5061,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6106,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2364 109),(R (R Z7485 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z1042,Z5224,Z1042,Z1042⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z6398,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,(R u113 Z2614 113)⟩,⟨⟨Z340,Z3841,Z340,Z340⟩,⟨Z1199,(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),Z1199,Z1199⟩,⟨(R u103 Z2004 103),(R (R Z6902 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2847⟩,⟨⟨Z496,Z4834,Z496,Z496⟩,⟨Z1362,Z5676,Z1362,Z1362⟩,⟨Z2189,(R (R Z7298 u16 16) u80 80),Z2189,Z2189⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z694 u16 16),Z5088,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z6182,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7528,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z255,Z3645,Z255,Z255⟩,⟨Z1113,Z5261,Z1113,Z1113⟩,⟨(R u100 Z1852 100),Z6478,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u124 (R u100 Z2668 100) 124)⟩,⟨⟨Z366,Z4738,Z366,Z366⟩,⟨Z1230,(R (R Z5452 u62 62) u126 126),Z1230,Z1230⟩,⟨(R (R Z2051 u36 36) u39 39),Z6953,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,Z2870⟩,⟨⟨Z518,(R (R Z4892 u62 62) u126 126),Z518,Z518⟩,⟨Z1400,Z5743,Z1400,Z1400⟩,⟨(R Z2240 u111 111),(R (R Z7399 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z771 u80 80),(R (R Z5125 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z6278,Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z7717,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z286,Z3724,Z286,Z286⟩,⟨Z1142,(R (R Z5320 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u100 Z1868 100),Z6574,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2763⟩,⟨⟨(R Z401 u80 80),Z4769,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1281 93),Z5528,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u100 Z2075 100),(R (R Z7080 u16 16) u80 80),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u49 Z2895 49)⟩,⟨⟨Z550,(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),Z550,Z550⟩,⟨Z1425,Z5966,Z1425,Z1425⟩,⟨(R u124 (R u100 Z2282 100) 124),(R (R Z7422 u16 16) u80 80),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5193 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1733 u33 33) u36 36),(R (R Z6341 u16 16) u80 80),(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,Z2574⟩,⟨⟨Z306,Z3773,Z306,Z306⟩,⟨Z1175,(R (R Z5364 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1946,(R (R Z6716 u16 16) u80 80),Z1946,Z1946⟩,(R u103 Z2816 103)⟩,⟨⟨Z460,Z4799,Z460,Z460⟩,⟨Z1335,Z5601,Z1335,Z1335⟩,⟨Z2158,(R (R Z7196 u16 16) u80 80),Z2158,Z2158⟩,(R u124 Z2988 124)⟩,⟨⟨Z574,Z5005,Z574,Z574⟩,⟨(R u29 Z1469 29),Z6038,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),(R (R Z7452 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3382,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z617 u80 80),Z5067,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1503 29),Z6122,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z7490,Z2435,Z2435⟩⟩,⟨⟨(R u100 Z180 100),Z3617,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u93 Z1077 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6418,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,Z2626⟩,⟨⟨(R u103 Z344 103),Z3854,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1204,(R (R Z5429 u62 62) u126 126),Z1204,Z1204⟩,⟨(R u103 Z2016 103),(R (R Z6934 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2852⟩,⟨⟨Z500,Z4842,Z500,Z500⟩,⟨Z1374,(R (R Z5703 u62 62) u126 126),Z1374,Z1374⟩,⟨Z2199,(R (R Z7302 u16 16) u80 80),Z2199,Z2199⟩,(R u124 Z3081 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z718 u80 80),Z5095,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),Z6198,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),Z7546,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z264,Z3672,Z264,Z264⟩,⟨Z1119,Z5279,Z1119,Z1119⟩,⟨(R u100 Z1856 100),Z6506,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z377 u16 16),Z4745,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1237,Z5460,Z1237,Z1237⟩,⟨(R Z2056 u36 36),(R (R Z7038 u16 16) u80 80),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2877⟩,⟨⟨Z525,(R (R Z4919 u62 62) u126 126),Z525,Z525⟩,⟨Z1404,(R (R Z5805 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2249,(R (R Z7403 u16 16) u80 80),Z2249,Z2249⟩,(R u124 Z3097 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z883,Z5142,Z883,Z883⟩,⟨(R Z1630 u16 16),(R (R Z6298 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2531 49),Z7826,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3733,Z290,Z290⟩,⟨Z1146,(R (R Z5329 u20 20) u84 84),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z6594,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2773⟩,⟨⟨(R Z405 u80 80),Z4775,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1293 93),Z5538,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z7085,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z557,Z4955,Z557,Z557⟩,⟨Z1440,Z5986,Z1440,Z1440⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R Z7427 u16 16) u80 80),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5201 u20 20) u84 84),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u100 Z1749 100),(R (R Z6347 u16 16) u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u49 Z2578 49)⟩,⟨⟨(R Z322 u39 39),Z3795,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1180,(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),Z1180,Z1180⟩,⟨Z1962,(R (R Z6764 u16 16) u80 80),Z1962,Z1962⟩,(R u127 Z2822 127)⟩,⟨⟨Z472,Z4806,Z472,Z472⟩,⟨Z1347,Z5618,Z1347,Z1347⟩,⟨Z2171,Z7204,Z2171,Z2171⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨Z581,(R (R Z5010 u62 62) u126 126),Z581,Z581⟩,⟨(R u29 Z1474 29),Z6054,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R (R Z7460 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3401,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z5074 u20 20) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),Z6138,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2452,Z7512,Z2452,Z2452⟩⟩,⟨⟨Z194,Z3632,Z194,Z194⟩,⟨Z1095,Z5240,Z1095,Z1095⟩,⟨(R u103 Z1809 103),Z6438,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R Z2651 u20 20) u36 36)⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨Z1211,Z5436,Z1211,Z1211⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z6943 u16 16) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2858⟩,⟨⟨Z504,Z4852,Z504,Z504⟩,⟨Z1384,(R (R Z5723 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2212,(R (R Z7306 u16 16) u80 80),Z2212,Z2212⟩,(R u124 Z3085 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z722,Z5104,Z722,Z722⟩,⟨(R u93 Z1582 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z7558,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z275,Z3689,Z275,Z275⟩,⟨Z1128,Z5294,Z1128,Z1128⟩,⟨(R u100 Z1860 100),Z6538,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2731 u125 125)⟩,⟨⟨Z383,(R (R Z4752 u20 20) u84 84),Z383,Z383⟩,⟨Z1247,Z5488,Z1247,Z1247⟩,⟨(R u103 (R u100 Z2061 100) 103),(R (R Z7070 u16 16) u80 80),(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,Z2884⟩,⟨⟨Z541,(R (R Z4935 u62 62) u126 126),Z541,Z541⟩,⟨Z1409,(R (R Z5848 u62 62) u126 126),Z1409,Z1409⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z7407 u16 16) u80 80),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,(R u124 Z3101 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z5159,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1650,(R (R Z6306 u16 16) u80 80),Z1650,Z1650⟩,(R u113 Z2551 113)⟩,⟨⟨Z294,Z3758,Z294,Z294⟩,⟨Z1155,(R (R Z5341 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1924,Z6614,Z1924,Z1924⟩,(R Z2782 u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z4784 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1310,Z5568,Z1310,Z1310⟩,⟨(R Z2133 u97 97),Z7093,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z2942 u125 125)⟩,⟨⟨Z562,(R (R Z4977 u62 62) u126 126),Z562,Z562⟩,⟨(R u124 Z1446 124),Z6002,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2301 45),(R (R Z7432 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨⟨Z141,Z3582,Z141,Z141⟩,⟨Z979,Z5210,Z979,Z979⟩,⟨(R u100 Z1753 100),Z6362,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u49 Z2589 49)⟩,⟨⟨Z329,Z3811,Z329,Z329⟩,⟨Z1184,(R (R (R (R Z5388 u20 20) u62 62) u84 84) u126 126),Z1184,Z1184⟩,⟨Z1969,(R (R Z6786 u16 16) u80 80),Z1969,Z1969⟩,(R u103 Z2829 103)⟩,⟨⟨Z478,Z4815,Z478,Z478⟩,⟨Z1353,Z5634,Z1353,Z1353⟩,⟨Z2180,Z7210,Z2180,Z2180⟩,(R u124 Z3028 124)⟩,⟨⟨Z594,(R (R Z5040 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1486 93),Z6070,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),(R (R Z7467 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5081 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z6162,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2459 u16 16),Z7524,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1106,Z5247,Z1106,Z1106⟩,⟨(R u100 Z1848 100),Z6458,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u124 Z2659 124)⟩,⟨⟨Z359,Z4733,Z359,Z359⟩,⟨Z1221,Z5443,Z1221,Z1221⟩,⟨Z2044,Z6948,Z2044,Z2044⟩,Z2864⟩,⟨⟨Z509,(R (R Z4874 u62 62) u126 126),Z509,Z509⟩,⟨Z1391,(R (R Z5736 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2230,Z7311,Z2230,Z2230⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z746 u16 16),(R (R Z5113 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6254,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2523 49),Z7668,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,Z3708,Z282,Z282⟩,⟨Z1135,(R (R Z5308 u62 62) u126 126),Z1135,Z1135⟩,⟨(R u100 Z1864 100),Z6558,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2750⟩,⟨⟨Z392,Z4757,Z392,Z392⟩,⟨Z1251,(R (R Z5497 u62 62) u126 126),Z1251,Z1251⟩,⟨(R u100 Z2068 100),(R (R Z7075 u16 16) u80 80),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2888⟩,⟨⟨Z545,(R (R Z4945 u20 20) u84 84),Z545,Z545⟩,⟨Z1413,Z5915,Z1413,Z1413⟩,⟨Z2272,(R (R Z7411 u16 16) u80 80),Z2272,Z2272⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z928,(R (R Z5176 u62 62) u126 126),Z928,Z928⟩,⟨(R Z1656 u80 80),(R (R Z6322 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2555 113)⟩,⟨⟨Z298,Z3762,Z298,Z298⟩,⟨Z1166,(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),Z1166,Z1166⟩,⟨Z1936,Z6658,Z1936,Z1936⟩,(R Z2786 u126 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z4792 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R (R Z5582 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2150,(R (R Z7190 u16 16) u80 80),Z2150,Z2150⟩,(R u124 Z2975 124)⟩,⟨⟨Z567,Z4991,Z567,Z567⟩,⟨(R u124 Z1455 124),Z6022,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2306 45),(R (R Z7437 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3593,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z984 u81 81) u84 84),Z5216,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1757,Z6378,Z1757,Z1757⟩,(R u113 Z2603 113)⟩,⟨⟨(R u103 Z333 103),Z3823,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1195,(R (R Z5403 u20 20) u84 84),Z1195,Z1195⟩,⟨Z1973,Z6824,Z1973,Z1973⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z489,Z4822,Z489,Z489⟩,⟨Z1357,(R (R Z5648 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2185,(R (R Z7293 u16 16) u80 80),Z2185,Z2185⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨Z605,(R (R Z5057 u20 20) u84 84),Z605,Z605⟩,⟨(R u93 Z1491 93),Z6090,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),(R (R Z7478 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z614 u80 80),Z5062,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1500,(R (R Z6110 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3614,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u29 Z1044 29),Z5226,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z6402,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u103 Z341 103),Z3843,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1200,Z5420,Z1200,Z1200⟩,⟨(R u103 Z2009 103),Z6903,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2848⟩,⟨⟨Z497,(R (R Z4836 u62 62) u126 126),Z497,Z497⟩,⟨Z1365,(R (R Z5678 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2191,(R (R Z7299 u16 16) u80 80),Z2191,Z2191⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z695 u16 16),Z5089,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z6186,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z7529,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z261,Z3647,Z261,Z261⟩,⟨Z1114,Z5262,Z1114,Z1114⟩,⟨(R u100 Z1853 100),Z6494,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u124 (R u100 Z2671 100) 124)⟩,⟨⟨Z369,Z4739,Z369,Z369⟩,⟨Z1231,Z5455,Z1231,Z1231⟩,⟨(R (R Z2052 u36 36) u39 39),Z6957,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,Z2871⟩,⟨⟨Z519,(R (R Z4899 u62 62) u126 126),Z519,Z519⟩,⟨Z1401,(R (R Z5748 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2242,(R (R Z7400 u16 16) u80 80),Z2242,Z2242⟩,(R u124 Z3094 124)⟩⟩,⟨⟨⟨Z87,Z3496,Z87,Z87⟩,⟨(R (R Z772 u80 80) u111 111),Z5127,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1624,Z6282,Z1624,Z1624⟩,⟨(R u49 Z2528 49),Z7762,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z287,Z3726,Z287,Z287⟩,⟨Z1143,(R (R Z5321 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u100 Z1869 100),Z6578,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2764⟩,⟨⟨Z402,Z4770,Z402,Z402⟩,⟨(R u93 Z1286 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R (R Z7081 u16 16) u80 80),Z2083,Z2083⟩,(R u49 Z2902 49)⟩,⟨⟨Z551,Z4952,Z551,Z551⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5970 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u100 Z2283 100),(R (R Z7423 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z934 u81 81),(R (R Z5194 u20 20) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1734 u33 33) u36 36),(R (R Z6342 u16 16) u80 80),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,Z2575⟩,⟨⟨Z308,Z3774,Z308,Z308⟩,⟨Z1177,(R (R Z5366 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1948,Z6729,Z1948,Z1948⟩,(R u127 Z2818 127)⟩,⟨⟨Z465,Z4800,Z465,Z465⟩,⟨Z1341,Z5602,Z1341,Z1341⟩,⟨Z2159,(R (R Z7200 u16 16) u80 80),Z2159,Z2159⟩,(R Z2997 u126 126)⟩,⟨⟨Z575,Z5006,Z575,Z575⟩,⟨(R u29 Z1470 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z618,Z5069,Z618,Z618⟩,⟨(R u29 Z1505 29),Z6126,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2443,Z7491,Z2443,Z2443⟩⟩,⟨⟨(R u100 Z182 100),Z3618,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u93 Z1082 93),Z5235,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6422,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,Z2628⟩,⟨⟨(R u103 Z345 103),Z3855,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1205,Z5431,Z1205,Z1205⟩,⟨(R u103 Z2022 103),(R (R Z6938 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2853⟩,⟨⟨Z501,Z4843,Z501,Z501⟩,⟨Z1380,Z5718,Z1380,Z1380⟩,⟨Z2209,(R (R Z7303 u16 16) u80 80),Z2209,Z2209⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z719 u80 80),Z5096,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),Z6202,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7551,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z267,Z3675,Z267,Z267⟩,⟨Z1122,Z5281,Z1122,Z1122⟩,⟨(R u100 Z1857 100),Z6518,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z379 u16 16),Z4747,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1241,(R (R Z5462 u62 62) u126 126),Z1241,Z1241⟩,⟨(R u103 (R u100 Z2057 100) 103),Z7054,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,Z2878⟩,⟨⟨Z531,Z4925,Z531,Z531⟩,⟨Z1406,Z5807,Z1406,Z1406⟩,⟨Z2255,(R (R Z7404 u16 16) u80 80),Z2255,Z2255⟩,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z900,Z5144,Z900,Z900⟩,⟨(R Z1631 u16 16),(R (R Z6301 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2532 49),Z7836,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z291,Z3737,Z291,Z291⟩,⟨Z1147,(R (R Z5331 u20 20) u84 84),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z6598,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2776⟩,⟨⟨Z406,Z4777,Z406,Z406⟩,⟨(R Z1304 u81 81),(R (R Z5540 u62 62) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2116 109),Z7086,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z559,Z4962,Z559,Z559⟩,⟨Z1442,Z5990,Z1442,Z1442⟩,⟨(R u45 Z2297 45),(R (R Z7428 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u100 Z1750 100),Z6350,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z323 u39 39),Z3797,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1181,(R (R Z5383 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1963,(R (R Z6779 u16 16) u80 80),Z1963,Z1963⟩,(R u103 Z2823 103)⟩,⟨⟨Z475,Z4809,Z475,Z475⟩,⟨Z1348,Z5619,Z1348,Z1348⟩,⟨Z2176,Z7205,Z2176,Z2176⟩,(R Z3023 u60 60)⟩,⟨⟨Z585,Z5022,Z585,Z585⟩,⟨(R u29 Z1483 29),Z6058,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7462 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3408,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5075 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z6142,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2456,Z7515,Z2456,Z2456⟩⟩,⟨⟨(R u1 Z195 1),Z3633,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,Z5241,Z1096,Z1096⟩,⟨(R u100 Z1845 100),Z6442,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨Z1215,Z5437,Z1215,Z1215⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6944 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2859⟩,⟨⟨Z506,Z4855,Z506,Z506⟩,⟨Z1385,Z5732,Z1385,Z1385⟩,⟨Z2214,Z7307,Z2214,Z2214⟩,(R u124 Z3086 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z724,Z5106,Z724,Z724⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6238,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2512 113),Z7560,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3690,Z276,Z276⟩,⟨Z1132,(R (R Z5296 u62 62) u126 126),Z1132,Z1132⟩,⟨(R u100 Z1861 100),Z6542,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2734⟩,⟨⟨Z385,Z4753,Z385,Z385⟩,⟨(R Z1248 u84 84),Z5490,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 (R u100 Z2062 100) 103),(R (R Z7072 u16 16) u80 80),(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,Z2885⟩,⟨⟨Z542,(R (R Z4939 u20 20) u84 84),Z542,Z542⟩,⟨Z1410,(R (R Z5858 u62 62) u126 126),Z1410,Z1410⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z7408 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,(R u124 Z3102 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3531,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z908 u17 17),Z5161,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1653 u80 80),(R (R Z6310 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2552 113)⟩,⟨⟨Z295,Z3759,Z295,Z295⟩,⟨Z1158,(R (R Z5343 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1925,Z6618,Z1925,Z1925⟩,Z2783⟩,⟨⟨(R u65 Z440 65),(R (R Z4785 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R (R Z5570 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2136,(R (R Z7173 u16 16) u80 80),Z2136,Z2136⟩,Z2946⟩,⟨⟨Z563,Z4980,Z563,Z563⟩,⟨(R u124 Z1449 124),Z6006,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2303 45),(R (R Z7433 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨Z146,Z3585,Z146,Z146⟩,⟨Z980,Z5211,Z980,Z980⟩,⟨(R u100 Z1754 100),Z6366,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u103 Z330 103),Z3813,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1186,(R (R Z5398 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1970,(R (R Z6790 u16 16) u80 80),Z1970,Z1970⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z483,Z4817,Z483,Z483⟩,⟨Z1354,(R (R Z5636 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2182,Z7212,Z2182,Z2182⟩,(R u124 Z3029 124)⟩,⟨⟨Z595,Z5043,Z595,Z595⟩,⟨(R u93 Z1487 93),Z6074,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R (R Z7472 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3422,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z671,(R (R Z5082 u20 20) u84 84),Z671,Z671⟩,⟨(R u93 Z1534 93),Z6170,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2460 u16 16),Z7525,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1107,Z5254,Z1107,Z1107⟩,⟨(R u100 Z1849 100),Z6462,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u100 Z2660 100)⟩,⟨⟨Z360,Z4734,Z360,Z360⟩,⟨(R Z1224 u20 20),Z5447,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2045,Z6949,Z2045,Z2045⟩,Z2865⟩,⟨⟨Z510,Z4885,Z510,Z510⟩,⟨Z1394,Z5738,Z1394,Z1394⟩,⟨(R Z2236 u111 111),Z7314,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u124 Z3090 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z747 u16 16),Z5115,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),Z6258,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z7679,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3716,Z283,Z283⟩,⟨Z1137,(R (R Z5313 u20 20) u84 84),Z1137,Z1137⟩,⟨(R u100 Z1865 100),Z6562,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R Z2755 u62 62)⟩,⟨⟨Z395,Z4761,Z395,Z395⟩,⟨(R Z1252 u84 84),(R (R Z5504 u62 62) u126 126),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u100 Z2069 100),(R (R Z7076 u16 16) u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2889⟩,⟨⟨Z546,(R (R Z4946 u20 20) u84 84),Z546,Z546⟩,⟨Z1414,Z5954,Z1414,Z1414⟩,⟨(R u124 (R u100 Z2276 100) 124),(R (R Z7414 u16 16) u80 80),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z5179,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1657 u80 80),(R (R Z6326 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2556 113)⟩,⟨⟨Z299,Z3763,Z299,Z299⟩,⟨Z1167,(R (R Z5352 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1937,Z6690,Z1937,Z1937⟩,Z2787⟩,⟨⟨(R u65 Z452 65),(R (R Z4793 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,Z5587,Z1323,Z1323⟩,⟨Z2151,(R (R Z7191 u16 16) u80 80),Z2151,Z2151⟩,(R u124 Z2976 124)⟩,⟨⟨Z568,Z4996,Z568,Z568⟩,⟨(R u124 Z1458 124),Z6026,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2307 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3318⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3594,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z985 u81 81) u84 84),Z5218,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),Z6386,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2604 113)⟩,⟨⟨Z334,Z3824,Z334,Z334⟩,⟨Z1196,(R (R Z5404 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1974,Z6877,Z1974,Z1974⟩,Z2840⟩,⟨⟨Z491,(R (R Z4824 u62 62) u126 126),Z491,Z491⟩,⟨Z1358,Z5657,Z1358,Z1358⟩,⟨Z2186,(R (R Z7294 u16 16) u80 80),Z2186,Z2186⟩,(R u124 Z3033 124)⟩,⟨⟨Z606,Z5058,Z606,Z606⟩,⟨(R u93 Z1493 93),Z6094,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31528 ok31528)
