import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s37166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 101164197019656) (lf 57349)) (node (lf 24741763391493) (lf 1008905279020490804) (lf 8560172045895129923620) (lf 24741763391493)) (node (lf 57730333745223) (lf 86867056263198) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925349) (lf 1008918473160163404) (lf 1925349) (lf 1925349))) (node (node (lf 40133852209159) (lf 3457359) (lf 9445399575458545303564) (lf 40133852209159)) (node (lf 12148170899) (lf 139646433132611) (lf 9445669822222513602628) (lf 12148170899)) (node (lf 130305886822541) (lf 112155823800360) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 1130511268005314572) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 3416479) (lf 9002947934765865107470) (lf 12013707411)) (node (lf 135801968320663) (lf 7527091320773662916632) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 17046683692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329300565) (lf 13288562758) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 48932092846103) (lf 10940039198) (lf 107764488110136) (lf 48932092846103)) (node (lf 1564735) (lf 1144000075715166236) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 9298167918430513791028) (lf 6510321693) (lf 6510321693)) (node (lf 115457138711704186097745982) (lf 1130522266879852612) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1335435) (lf 3506479) (lf 6789149491433807593480) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 112155286855744) (lf 7674674288259443916838) (lf 88859811120682653817520134)) (node (lf 119310502125765) (lf 9371909846634584522782) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315726437) (lf 16912449620) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3473751) (lf 7231871351402665394188) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 17046986878) (lf 9002983994349209714758) (lf 93089501971846011145191444)) (node (lf 12322920488879407054918) (lf 1144052852273938472) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16980484331) (lf 1130517865209397262) (lf 16980484331) (lf 16980484331))) (node (node (lf 99516071190675) (lf 83565971005464) (lf 6789140490831622602772) (lf 99516071190675)) (node (lf 31339638497305) (lf 7896125281440327368728) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777753) (lf 117653516058670) (lf 1777753) (lf 1777753)) (node (lf 69826975260759) (lf 16509747227) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 119309428007049) (lf 327715) (lf 135253084520516) (lf 119309428007049)) (node (lf 11806492703664705601592) (lf 1134992876326354972) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8523620447) (lf 9298077847537477845046) (lf 8523620447) (lf 8523620447)) (node (lf 17249050849) (lf 1130538759688732742) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 7674728314962298044424) (lf 10000343173)) (node (lf 57727112224777) (lf 963880277192015939) (lf 9445795906519405789222) (lf 57727112224777)) (node (lf 128107668906121) (lf 109955994992680) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547845) (lf 138003205521435) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093899) (lf 3514795) (lf 8781587004781436207116) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 810731499300388888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712333) (lf 1144013269854748716) (lf 1712333) (lf 1712333)) (node (lf 16040960209) (lf 1130522263658627092) (lf 16040960209) (lf 16040960209))) (node (node (lf 47832447000599) (lf 107212853018652) (lf 127553416003606) (lf 47832447000599)) (node (lf 1007679) (lf 711654507326717980) (lf 1007679) (lf 1007679)) (node (lf 123709622395033) (lf 139646433132590) (lf 123709622395033) (lf 123709622395033)) (node (lf 1144050111280365782) (lf 1130537657895387172) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10478020865789331144716) (lf 13086916652) (lf 140751448047696) (lf 10478020865789331144716)) (node (lf 46734412128261) (lf 9371954881531346681884) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332690018385) (lf 963882476215304256) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211529) (lf 1153059507812696152) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 9076734907762302648328) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 1135019267223158860) (lf 9445669815625443835960) (lf 11068532865973856059404)) (node (lf 44535388872717) (lf 1008906378532012072) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 1130517864806744072) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722761) (lf 3178869) (lf 130851414065166) (lf 9597722761)) (node (lf 93694038668630720082395158) (lf 918817891967942680) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 13422362668) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105553) (lf 1130538756467507222) (lf 2105553) (lf 2105553))) (node (node (lf 118209782145171) (lf 1144021518205829148) (lf 118758262374436) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 85766202294300) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 104576584825608356753915930) (lf 1008905279020466228) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672658288700) (lf 1130517868027969592) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 855771350710796430) (lf 112155286855726) (lf 140753863966836) (lf 855771350710796430)) (node (lf 118210990497927) (lf 918821190502826014) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445746397716005191888) (lf 1144037459110920256) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375389) (lf 6051162634893771505672) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 118756383326216) (lf 548883)) (node (lf 88255274414894044026257412) (lf 100066497396790) (lf 8707755005684329529380) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 1134993975837982750) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 117661435084876) (lf 1925351) (lf 1925351))) (node (node (lf 9740205152082650513412) (lf 3342673) (lf 114358605185036) (lf 9740205152082650513412)) (node (lf 8929043885775664726162) (lf 1135024762163740739) (lf 9003056050843736145988) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 1144026463994478632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 1130522263121756172) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 9445804900524521013262) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 9297978751853001097240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 12080021550) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781667380) (lf 14496235547) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 48932092846089) (lf 1134993975838007326) (lf 127555697705016) (lf 48932092846089)) (node (lf 8523358271) (lf 98966515908636) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 9372080995515052818484) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106302) (lf 1098986069003108379) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 8707610875103090622472) (lf 7158066364012550996100)) (node (lf 126456052375714) (lf 123151745310784) (lf 7674728331454972461094) (lf 126456052375714)) (node (lf 128107132035271) (lf 138549069316126) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 9298167937122211463254) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 9445480640251838119948) (lf 7453250302387237781643)) (node (lf 93091568025198314593222676) (lf 1144052852273938499) (lf 8560262142076933308496) (lf 93091568025198314593222676)) (node (lf 12322920488879004368910) (lf 112155286683692) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16980484301) (lf 1130537656418992142) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516071190661) (lf 918841536568459288) (lf 9002839851673342902292) (lf 99516071190661)) (node (lf 12416630964) (lf 10201235480) (lf 12416630964) (lf 12416630964)) (node (lf 53332287348809) (lf 139646432968750) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975162423) (lf 17180917787) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7969822186296669536392) (lf 138551552344104) (lf 127556637229126) (lf 7969822186296669536392)) (node (lf 1441222253865304120) (lf 918820091528314908) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 6376054815) (lf 8265105215404137693238) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 1130533262801600592) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 9445615746041636225032) (lf 11074117765)) (node (lf 10920940896786378440712) (lf 1135017068199903304) (lf 8560172056890246201400) (lf 10920940896786378440712)) (node (lf 8560262138234951729288) (lf 376872) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 1130484879457419272) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093893) (lf 3260771) (lf 9076842996352382992396) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 83565971079192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843409) (lf 1008906378532012076) (lf 1843409) (lf 1843409)) (node (lf 1958121) (lf 1130537656821645332) (lf 1958121) (lf 1958121))) (node (node (lf 84023517546404981246148614) (lf 89620667170844) (lf 7231871356900223533078) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 9297870667660967264284) (lf 1548467) (lf 1548467)) (node (lf 119311374549144) (lf 15033172014) (lf 119311374549144) (lf 119311374549144)) (node (lf 1144050110474928310) (lf 1130511269750145062) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85837127663780156267462668) (lf 548908) (lf 135254426697816) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 86864505929758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 1144026463994478656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490067) (lf 1130538761970434152) (lf 3490067) (lf 3490067)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 8781623031379431981064) (lf 9597689991)) (node (lf 61026049777679) (lf 1144026468625399884) (lf 9445777902016500924472) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 112155286831144) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1130534357481406472) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026924169) (lf 3309941) (lf 7231862345302922264590) (lf 14026924169)) (node (lf 93696104730989123407757334) (lf 10200924184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 1135019264605519916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679251) (lf 16845668388) (lf 7852679251) (lf 7852679251))) (node (node (lf 118209782145159) (lf 810737553727979550) (lf 134151425392676) (lf 118209782145159)) (node (lf 4362575901) (lf 10469343260) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 109963242962996) (lf 2056413) (lf 2056413)) (node (lf 139104127525053) (lf 1130534360702631992) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140077751713934) (lf 376867) (lf 8707610890496253411364) (lf 8191210140077751713934)) (node (lf 963880284776317062) (lf 1144001175226794014) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214564909264) (lf 918844280784126024) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490077) (lf 8707502788712033533960) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 135249057988616) (lf 1204357)) (node (lf 1026919682161262724) (lf 1008906378532118582) (lf 9445705833427346587684) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 112160789856286) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 138552156323916) (lf 1990891) (lf 1990891))) (node (node (lf 10268778631) (lf 3391829) (lf 140746884644876) (lf 10268778631)) (node (lf 64325255864371) (lf 15033172035) (lf 7969930297422576746566) (lf 64325255864371)) (node (lf 5436432399) (lf 138546787287080) (lf 5436432399) (lf 5436432399)) (node (lf 1941613) (lf 1130537656284774412) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 3441023) (lf 108861583835156) (lf 29139004497941)) (node (lf 35737953558581) (lf 963853888912883736) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 100061195714606) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 15570526312) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715094462613) (lf 2953117731) (lf 140749837434936) (lf 101715094462613)) (node (lf 4228243487) (lf 8264961085922410414108) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 1008906378532094006) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 1153059506470518852) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 7305739390291907379208) (lf 2483101701)) (node (lf 31338833174565) (lf 1597504) (lf 9076689888258703278118) (lf 31338833174565)) (node (lf 128106595147913) (lf 4295327784) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 9372081014206750490710) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888517) (lf 3490139) (lf 9445561705045130936332) (lf 24740957888517)) (node (lf 103916265447573) (lf 85772107743256) (lf 9445777915210640457808) (lf 103916265447573)) (node (lf 6510223433) (lf 376876) (lf 6510223433) (lf 6510223433)) (node (lf 69826438324271) (lf 16845537300) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 810733705035423890) (lf 10939990040) (lf 7674737328758622568468) (lf 810733705035423890)) (node (lf 516157) (lf 117657945423896) (lf 516157) (lf 516157)) (node (lf 53332287332377) (lf 963882476215304238) (lf 53332287332377) (lf 53332287332377)) (node (lf 113039213249465437307715638) (lf 828752495148040219) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 253979) (lf 10939269164) (lf 135253218738246) (lf 253979)) (node (lf 680003) (lf 9371864809538799108124) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 138550679928886) (lf 15101321431) (lf 15101321431)) (node (lf 3318163) (lf 1130537660848177232) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 8707754990291166740488) (lf 13221798021)) (node (lf 7181033515) (lf 1144024269602144328) (lf 7674737348549831868472) (lf 7181033515)) (node (lf 630859) (lf 98960341893160) (lf 630859) (lf 630859)) (node (lf 7986864231) (lf 1130493675550572552) (lf 7986864231) (lf 7986864231))) (node (node (lf 2080497675) (lf 3211625) (lf 91268994875406) (lf 2080497675)) (node (lf 31339772698647) (lf 918817891967926296) (lf 31339772698647) (lf 31339772698647)) (node (lf 102158438002440724053245970) (lf 112155286831148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248919785) (lf 1130504671606538262) (lf 17248919785) (lf 17248919785))) (node (node (lf 87421443301511) (lf 918841536836894748) (lf 9002839852772854530070) (lf 87421443301511)) (node (lf 1564851) (lf 85766202261532) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 17046683694) (lf 761939) (lf 761939)) (node (lf 1040507) (lf 1130531060959739942) (lf 1040507) (lf 1040507))) (node (node (lf 990895282651873420) (lf 139646432993324) (lf 134155988795496) (lf 990895282651873420)) (node (lf 1026932878649893058) (lf 1008893184392364062) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 12987084341976316444752) (lf 138546787287104) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3162391) (lf 1130537662861443182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 8781713103371979554824) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 688163) (lf 8560181070686570725444) (lf 11142328850567594852366)) (node (lf 100344827939107644646129676) (lf 138546787123240) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 1130481581190922252) (lf 1908841) (lf 1908841))) (node (node (lf 1712269) (lf 3277175) (lf 8781388847497343172622) (lf 1712269)) (node (lf 105015777091751) (lf 7379508360984463310872) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 138546787287084) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 12349038648) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900678) (lf 86865915412510) (lf 107763280150566) (lf 7896026205551489900678)) (node (lf 8389107765) (lf 819740897712652316) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 112162266251316) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 891820483057057819) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 352291) (lf 819754099167117364) (lf 7305739405685070168100) (lf 352291)) (node (lf 1646665) (lf 98966650126366) (lf 1646665) (lf 1646665)) (node (lf 827459) (lf 13422461000) (lf 827459) (lf 827459)) (node (lf 3440927) (lf 7305577260705321746440) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 8560027915313891016712) (lf 1204359)) (node (lf 30239724199943) (lf 1135007172595253302) (lf 8781713118765142343716) (lf 30239724199943)) (node (lf 57730333745161) (lf 10603888670) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990819) (lf 1135024762163740756) (lf 1990819) (lf 1990819))) (node (node (lf 13490135177) (lf 3539285) (lf 7305649320498383061004) (lf 13490135177)) (node (lf 31339638464533) (lf 1144037459110920259) (lf 9076734941847163109446) (lf 31339638464533)) (node (lf 7449698375) (lf 1135030259721961512) (lf 7449698375) (lf 7449698375)) (node (lf 68726792429613) (lf 16845488142) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46731190509573) (lf 1335363) (lf 129752305074196) (lf 46731190509573)) (node (lf 35737953558553) (lf 1143997876692058136) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571222) (lf 1135007169977434158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706416615604) (lf 15973179502) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119309428007063) (lf 109964249595944) (lf 127556503011396) (lf 119309428007063)) (node (lf 17114325175) (lf 85767544635420) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 109963377180726) (lf 16980353181) (lf 16980353181)) (node (lf 70926889394241) (lf 1130531063107223622) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 8781478916191355863048) (lf 4630618117)) (node (lf 57728185999399) (lf 139646432993344) (lf 8707908129171172032550) (lf 57728185999399)) (node (lf 128107668906181) (lf 123151745122344) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 139654889193596) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797112474035109892) (lf 3408225) (lf 8560181039900245147660) (lf 9887797112474035109892)) (node (lf 134702859460773) (lf 7526983234382605828120) (lf 9003056061838852423768) (lf 134702859460773)) (node (lf 14027432137) (lf 98961684070444) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 1130511268542185492) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 1134990677303123992) (lf 107762206408726) (lf 1237015)) (node (lf 1007677) (lf 138548666662936) (lf 1007677) (lf 1007677)) (node (lf 12691792317210438467608) (lf 1144026463994478638) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204310323415) (lf 1130512369127571492) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302683) (lf 112155286855724) (lf 129756331606096) (lf 1302683)) (node (lf 1728707) (lf 117658213859356) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 1008916274136809536) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 1130533263338471512) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 8560226073697495678984) (lf 1543577607)) (node (lf 59926403915789) (lf 1008918473160097859) (lf 8560226100085774745656) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 1008905279020367912) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 1130511267736879112) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154370575) (lf 3195245) (lf 114358739402766) (lf 3154370575)) (node (lf 65424633258023) (lf 1143997876691894296) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 524332) (lf 64327135158341) (lf 64327135158341)) (node (lf 1941713) (lf 1130531059885998102) (lf 1941713) (lf 1941713))) (node (node (lf 118207768879239) (lf 1008913529384468508) (lf 101166076067876) (lf 118207768879239)) (node (lf 1466539) (lf 10469310492) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 9371765743541136310324) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 1130538757541249062) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 10939269166) (lf 135255768875116) (lf 10551960965571011592206)) (node (lf 1026932878448541828) (lf 1008893184392396830) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961617) (lf 1135024762163740736) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326231) (lf 1153055653616377972) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355901063) (lf 3539277) (lf 78074720927756) (lf 13355901063)) (node (lf 3691421747) (lf 138549404860500) (lf 8560226106682844512324) (lf 3691421747)) (node (lf 121510062301381) (lf 963880277192015912) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 9396248588) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3422724115) (lf 3187075) (lf 7231952417295469838350) (lf 3422724115)) (node (lf 135802102669463) (lf 98966247473176) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 15033172012) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 13154345028) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301653) (lf 89620801552414) (lf 129753513033766) (lf 31337759301653)) (node (lf 12685058205) (lf 963856087935991836) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 8265105214304626065460) (lf 1810525) (lf 1810525)) (node (lf 69826975227967) (lf 936856485035114564) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1400995) (lf 918833285130903604) (lf 9002839860469435924516) (lf 1400995)) (node (lf 40136939708425) (lf 100066161770526) (lf 40136939708425) (lf 40136939708425)) (node (lf 876611) (lf 9298167929425630068808) (lf 876611) (lf 876611)) (node (lf 3178789) (lf 7305586267904576503816) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 107761266884616) (lf 286725)) (node (lf 55528357437477) (lf 12080930868) (lf 8707745998485074772004) (lf 55528357437477)) (node (lf 48933166964745) (lf 963857187447767070) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990885) (lf 13690896460) (lf 1990885) (lf 1990885))) (node (node (lf 40134926082057) (lf 3539279) (lf 7674521151578461880332) (lf 40134926082057)) (node (lf 16308936883) (lf 14362632278) (lf 8560262135479863541828) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 1008918473160097832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542600) (lf 1130512367516958732) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161191059) (lf 3441021) (lf 9445669792535699652622) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 819738700702728216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1144052852273938476) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329169461) (lf 16845946950) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759285257) (lf 10603749406) (lf 108863999754296) (lf 31337759285257)) (node (lf 4362592311) (lf 810733699129049116) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 9371954894725486215220) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 1130531062973005892) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597579) (lf 3522863) (lf 7305658325498614562824) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 112163272884288) (lf 8560118003799113007142) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 123155906297886) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 17046683732) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3490135) (lf 7305658327697637818380) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 17046683715) (lf 9003056051943247773766) (lf 93091568025198314593337380)) (node (lf 12322848423588385046542) (lf 98959536537644) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15906726093) (lf 1130531059349127182) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516339626131) (lf 810737553325326360) (lf 9445471637450629873684) (lf 99516339626131)) (node (lf 35737953443865) (lf 112160387203096) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287348821) (lf 123151745286190) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260727) (lf 16510050422) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 828746454143238280) (lf 1335336) (lf 140750642741316) (lf 828746454143238280)) (node (lf 11806492703664705601592) (lf 1144000075715313692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510338079) (lf 963870381587464246) (lf 6510338079) (lf 6510338079)) (node (lf 141304291885280) (lf 1153059506604736582) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 7969876220142187741192) (lf 11074084997)) (node (lf 57728185999369) (lf 13422362659) (lf 9445804913718660546598) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 112155286683688) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547813) (lf 138004682096667) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246853) (lf 3539297) (lf 9076734909961325903884) (lf 10537246853)) (node (lf 9002857885867424759956) (lf 83567179005976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 918834384642424876) (lf 15101206729) (lf 15101206729)) (node (lf 1958125) (lf 1130531059751780372) (lf 1958125) (lf 1958125))) (node (node (lf 47830836371475) (lf 107212853051420) (lf 129752439291926) (lf 47830836371475)) (node (lf 417835) (lf 711654508668895260) (lf 417835) (lf 417835)) (node (lf 123159866687688) (lf 14362001454) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280365750) (lf 1130538757407031332) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10478164980977407000588) (lf 123156241842220) (lf 127557845188696) (lf 10478164980977407000588)) (node (lf 97926681115943860034904130) (lf 138548935098396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 70925010313297) (lf 1008918473160097856) (lf 70925010313297) (lf 70925010313297)) (node (lf 3293449) (lf 1130533264412213352) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 9445669789237164769288) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 1135019264605519939) (lf 9076770962947600744504) (lf 90673421238057828838834188)) (node (lf 59929625501773) (lf 12214255656) (lf 59929625501773) (lf 59929625501773)) (node (lf 15638257831) (lf 1130522262853320712) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171597) (lf 3195253) (lf 135249460641806) (lf 1171597)) (node (lf 93696104730989123407855654) (lf 83568521232408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045637) (lf 112155823800364) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153052362330144976) (lf 1153059503383511062) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 100615985488007) (lf 89620801224734) (lf 127554355527716) (lf 100615985488007)) (node (lf 1548349) (lf 918820090991181852) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 12080119860) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672121417788) (lf 1130522266074546232) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999886538786652302) (lf 5637693486) (lf 140753998184566) (lf 999886538786652302)) (node (lf 127007083520135) (lf 1008893184392413214) (lf 127007083520135) (lf 127007083520135)) (node (lf 1013431976714764496) (lf 16912449600) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391773) (lf 7305541231908302716936) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 127552476479496) (lf 77978150488493595035746308)) (node (lf 98967120789636) (lf 918834384642531382) (lf 8781541981979301953572) (lf 98967120789636)) (node (lf 44535120437257) (lf 109961766567966) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 9298122895628379537484) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869319544422404) (lf 3162451) (lf 129751768203276) (lf 79791760605869319544422404)) (node (lf 1482805) (lf 1135024766928781398) (lf 9076843027138708570180) (lf 1482805)) (node (lf 8707854107422429315212) (lf 117653516222504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 1130531059214909452) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3359103) (lf 90169885884436) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9371765728147973521432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 1144013269854748718) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724904574675183108148) (lf 14496784472) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330573028832560988180) (lf 1135014319085289502) (lf 129754720993336) (lf 10330573028832560988180)) (node (lf 4228309039) (lf 819740898383806492) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 900819985864589366) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 1130537660042870852) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3424565) (lf 9002758780282980319240) (lf 1089541)) (node (lf 126455045701766) (lf 524323) (lf 8707745999584586399782) (lf 126455045701766)) (node (lf 114912455614601) (lf 139648580960286) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 9371954913417183887446) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3359067) (lf 7231952416195958210572) (lf 1155085)) (node (lf 101716973740197) (lf 702645107840745496) (lf 8707836094666878156880) (lf 101716973740197)) (node (lf 1712209) (lf 5637521452) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598604) (lf 1130538755930636302) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516339626117) (lf 89620398899224) (lf 7305793440084505690132) (lf 99516339626117)) (node (lf 101717040857240) (lf 1134990677303263256) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348761) (lf 1008916274136809518) (lf 53332287348761) (lf 53332287348761)) (node (lf 69826975031351) (lf 17181139072) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878684850667656) (lf 10939121708) (lf 129755660517446) (lf 972878684850667656)) (node (lf 565315) (lf 8265060165114212745244) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 117659958689846) (lf 1040479) (lf 1040479)) (node (lf 3219847) (lf 1130534362313244752) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 7674737322161552801800) (lf 13221601413)) (node (lf 10920940896786378424328) (lf 1135017065582231619) (lf 8707746009480191049784) (lf 10920940896786378424328)) (node (lf 8560262142083443769480) (lf 138546786975784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986815079) (lf 1130485978969063432) (lf 7986815079) (lf 7986815079))) (node (node (lf 918820095354028164) (lf 3309923) (lf 9445804899425009385484) (lf 918820095354028164)) (node (lf 1499191) (lf 810731499300421656) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 12214255660) (lf 1728595) (lf 1728595)) (node (lf 17248936145) (lf 1153059503249293332) (lf 17248936145) (lf 17248936145))) (node (node (lf 87421443301523) (lf 85766403784732) (lf 7305658333195195957270) (lf 87421443301523)) (node (lf 1548459) (lf 85764994301980) (lf 1548459) (lf 1548459)) (node (lf 1008925627905540248) (lf 1135030259721961518) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9372058511608756486326) (lf 1130512369261789222) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 846763051944411276) (lf 1597484) (lf 140751984918616) (lf 846763051944411276)) (node (lf 125907840344261) (lf 86865713889310) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976450695256) (lf 117653516222528) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522835) (lf 1153059508886437992) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 8707908112678497615880) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 117653516222531) (lf 9445795916415010439224) (lf 11142112669538808283150)) (node (lf 100344237589254090412032012) (lf 5637668904) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 1130537656016338952) (lf 16577781959) (lf 16577781959))) (node (node (lf 1712271) (lf 3162487) (lf 7305649321597894688782) (lf 1712271)) (node (lf 101717107957927) (lf 1134990677302951960) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 1144026463994478636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 11141341222) (lf 7852679219) (lf 7852679219))) (node (node (lf 7895918115861830975622) (lf 810734798842003486) (lf 135250937036836) (lf 7895918115861830975622)) (node (lf 8389140541) (lf 1134992876326191132) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 9371846808334429126708) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131228) (lf 1130537659237564472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1335331) (lf 548910) (lf 8781397866791225835556) (lf 1335331)) (node (lf 1035937878814244998) (lf 810734798640676894) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214430691536) (lf 8265060189303468556360) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522845) (lf 9445372551661757775880) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 140746616209416) (lf 1335429)) (node (lf 1026919682161262724) (lf 12215148598) (lf 8707908128071660404772) (lf 1026919682161262724)) (node (lf 57730333810761) (lf 9298077834343338311710) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925315) (lf 139651667968076) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 3424597) (lf 6125057699778824273932) (lf 13490004103)) (node (lf 29140480991253) (lf 15033983072) (lf 8560226107782356140102) (lf 29140480991253)) (node (lf 7449747527) (lf 139646433132584) (lf 7449747527) (lf 7449747527)) (node (lf 68726792478797) (lf 1130538755796418572) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46731190542357) (lf 3473791) (lf 114359142055956) (lf 46731190542357)) (node (lf 31339772813353) (lf 1008889885857677336) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 963870381587218478) (lf 135804116066455) (lf 135804116066455)) (node (lf 138554908754148) (lf 16846225512) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 119307280507029) (lf 13086588968) (lf 108864805060676) (lf 119307280507029)) (node (lf 8523341871) (lf 100066027552796) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 12214337590) (lf 15101304989) (lf 15101304989)) (node (lf 70927023841377) (lf 936857584546742342) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 7674674271766769500168) (lf 4630585349)) (node (lf 22542605918217) (lf 138549404860480) (lf 8707800042780114944038) (lf 22542605918217)) (node (lf 119311039013061) (lf 109955994976296) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778560549) (lf 138553498501216) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932933) (lf 3539291) (lf 8560172032700990390284) (lf 42333143932933)) (node (lf 101716973625493) (lf 9297861658262689251352) (lf 8781713142954398154832) (lf 101716973625493)) (node (lf 53331750395977) (lf 138546786975788) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735143) (lf 1130493676355878932) (lf 8523735143) (lf 8523735143))) (node (node (lf 810731505810817156) (lf 10201096216) (lf 8560226080294565445652) (lf 810731505810817156)) (node (lf 499763) (lf 9371909843336049639448) (lf 499763) (lf 499763)) (node (lf 48933972287513) (lf 1008918473160097838) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310421719) (lf 1130504672546062372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 221203) (lf 4496818220) (lf 140750776959046) (lf 221203)) (node (lf 1614019) (lf 10469670940) (lf 1614019) (lf 1614019)) (node (lf 17114603743) (lf 139650191573046) (lf 17114603743) (lf 17114603743)) (node (lf 3326211) (lf 1130538760359821392) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 9002902895471056437256) (lf 7231862348606289805445)) (node (lf 128654337392778) (lf 112161125466188) (lf 8560181064089500958776) (lf 128654337392778)) (node (lf 876619) (lf 900818886352863272) (lf 876619) (lf 876619)) (node (lf 7449927751) (lf 1130494775062216712) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154239499) (lf 3260777) (lf 101164599672846) (lf 3154239499)) (node (lf 65424767508519) (lf 83568521216024) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 5637668908) (lf 14430134419) (lf 14430134419)) (node (lf 1941737) (lf 1130511268676403222) (lf 1941737) (lf 1941737))) (node (node (lf 100615985504407) (lf 89620667334684) (lf 8707800033984021921814) (lf 100615985504407)) (node (lf 1564843) (lf 85767544438812) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1144052852273938478) (lf 761931) (lf 761931)) (node (lf 1007731) (lf 1130533259983028262) (lf 1007731) (lf 1007731))) (node (node (lf 8117414155484147122316) (lf 139651063988268) (lf 135255500439656) (lf 8117414155484147122316)) (node (lf 918844288368394372) (lf 10603528222) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179345) (lf 139646433132608) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211543) (lf 1130538762373087342) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208351879) (lf 3440973) (lf 9445795890026731372552) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 1335380) (lf 9002902928456405270596) (lf 11142328850567594819598)) (node (lf 100344827939109294114897932) (lf 139646432968744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621353597059760200) (lf 1130484879725854732) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1712265) (lf 3309943) (lf 9002749776382260445198) (lf 1712265)) (node (lf 135802505339063) (lf 7527082313574408159256) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 139646433132588) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 16845832248) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 900827138461597726) (lf 114360350015526) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 85766202310684) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 9298077846437966217268) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 891820488761327684) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 417827) (lf 98966985769012) (lf 8560118002699601379364) (lf 417827)) (node (lf 44535120453701) (lf 819741997895434270) (lf 44535120453701) (lf 44535120453701)) (node (lf 942183) (lf 1135017065582329928) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 7674512142180183867400) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 8707601867903835865096) (lf 1335431)) (node (lf 56628540203047) (lf 1135007169977540662) (lf 9445795905419894161444) (lf 56628540203047)) (node (lf 99135164195684672269221896) (lf 1134993975838146590) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1597603) (lf 1144031961552699476) (lf 1597603) (lf 1597603))) (node (node (lf 900803497552822404) (lf 3359063) (lf 8560027917512914272268) (lf 900803497552822404)) (node (lf 64325255864357) (lf 16912769148) (lf 9445669823322025230406) (lf 64325255864357)) (node (lf 5033746447) (lf 1144037459110920232) (lf 5033746447) (lf 5033746447)) (node (lf 68726792233005) (lf 1130494775464869902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 734172511369134104) (lf 134150351650836) (lf 46732801187861)) (node (lf 31339772715033) (lf 900803493995544600) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076770979996205891734) (lf 1144014369366392878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513980596) (lf 16846274670) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094446217) (lf 112155286634531) (lf 129755526299716) (lf 101715094446217)) (node (lf 17114325151) (lf 963856087936139292) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 918834385179476022) (lf 1826911) (lf 1826911)) (node (lf 17249067261) (lf 1130533262130511942) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 9076626821371245559816) (lf 2483200005)) (node (lf 57727112241161) (lf 918844286085726280) (lf 9003056034351061729318) (lf 57727112241161)) (node (lf 119310502109321) (lf 360488) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 137997836312584) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270128132100) (lf 3440993) (lf 8707754992490189996044) (lf 9887797121270128132100)) (node (lf 134702859460757) (lf 8264852997332330070040) (lf 9445840970003470270552) (lf 134702859460757)) (node (lf 14027432137) (lf 1008905279020367916) (lf 14027432137) (lf 14027432137)) (node (lf 139654017663206) (lf 1130512368053829652) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 17044108140563) (lf 1135014318682636312) (lf 108861718052886) (lf 17044108140563)) (node (lf 516147) (lf 139648178307096) (lf 516147) (lf 516147)) (node (lf 123709622509769) (lf 117653516222510) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323383) (lf 1130522264732368932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269907) (lf 112163272884268) (lf 130855843250256) (lf 1269907)) (node (lf 1613893) (lf 9298122869240100470812) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 13422362688) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 1130534362850115672) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 8707800026287440527368) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 13691543628) (lf 8707800052675719594040) (lf 11068316684945203691532)) (node (lf 1679437) (lf 12080021544) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 891797947497889800) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 3244397) (lf 118756785979406) (lf 10671480971)) (node (lf 34638307581975) (lf 810731499300438040) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135158293) (lf 138546787123244) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248886993) (lf 1130534358420930582) (lf 17248886993) (lf 17248886993))) (node (node (lf 118209782161559) (lf 10940022812) (lf 107763145932836) (lf 118209782161559)) (node (lf 2056371) (lf 1134992876326158364) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 918833285130879028) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 1153059504457252902) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 4496818222) (lf 135255903092846) (lf 10551960982613777399830)) (node (lf 1630279) (lf 10603560990) (lf 1630279) (lf 1630279)) (node (lf 141302345474265) (lf 1144031961552699456) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408153) (lf 1153059509691744372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 6051171644292049518604) (lf 13356032135)) (node (lf 3691405331) (lf 138546787287107) (lf 8707800059272789360708) (lf 3691405331)) (node (lf 130306155323589) (lf 13422362664) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621353597059530792) (lf 16845471756) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 5570207763) (lf 3219847) (lf 7305739393590442262542) (lf 5570207763)) (node (lf 100617327796375) (lf 9297969744653746339864) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 1135030259721961516) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 16845930564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945346069) (lf 86867056287774) (lf 130853024677926) (lf 48929945346069)) (node (lf 16980091061) (lf 1008892084880785436) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 117659824472116) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711704186634747998) (lf 1130517868833275972) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1466531) (lf 98966985932852) (lf 9076626836764408348708) (lf 1466531)) (node (lf 48933703852103) (lf 9297978755151535980574) (lf 48933703852103) (lf 48933703852103)) (node (lf 942147) (lf 138551887888456) (lf 942147) (lf 942147)) (node (lf 3195173) (lf 7674521149379438624776) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 108860778528776) (lf 548869)) (node (lf 88255274378863047984037892) (lf 12080144436) (lf 9445615761434799013924) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 1008893184392560670) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 1135019264605585484) (lf 1876163) (lf 1876163))) (node (node (lf 9740061028098481635332) (lf 3178833) (lf 107761535320076) (lf 9740061028098481635332)) (node (lf 12282388627) (lf 14362001475) (lf 8781623064364780814404) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 13690830888) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 1130517865075179532) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 3473789) (lf 8707908115977032499214) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8264961083723387158552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 900818886352863278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101522781798484) (lf 13959913552) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 48929945329673) (lf 13087522846) (lf 114361557975096) (lf 48929945329673)) (node (lf 4362592303) (lf 7527082315773431414812) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 138550545711156) (lf 8389369941) (lf 8389369941)) (node (lf 141304358953199) (lf 1130533261996294212) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335443) (lf 3277107) (lf 7674593206973476683784) (lf 1335443)) (node (lf 127005875298439) (lf 5637693504) (lf 8707691956389057855526) (lf 127005875298439)) (node (lf 110514274869385) (lf 9298167906335885885470) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 1144052852273938516) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3539287) (lf 7674593209172499939340) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 17047249022) (lf 9445777909713082318918) (lf 93091568025198314593337364)) (node (lf 12322920488879407054862) (lf 100059182383148) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980484325) (lf 1130533258372415502) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321931657349) (lf 819744752580083736) (lf 6789149498030877360148) (lf 86321931657349)) (node (lf 11511025036863824265240) (lf 9298077831044803428376) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106603593) (lf 524334) (lf 48934106603593) (lf 48934106603593)) (node (lf 65428660084791) (lf 16509788278) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 972861642219094152) (lf 548904) (lf 114362497499206) (lf 972861642219094152)) (node (lf 1441222253865320508) (lf 109961632350236) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 778327) (lf 12214501430) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 1130522267685158992) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 8560172030501967134728) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 13422362691) (lf 7305793459875714990136) (lf 10920724715757726105608)) (node (lf 7969930299079227113608) (lf 117653515911208) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 1130480481410842632) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758472325) (lf 3162467) (lf 9445669791436188024844) (lf 13758472325)) (node (lf 9002839869819446395028) (lf 900803493189976088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 100061195714604) (lf 15101206729) (lf 15101206729)) (node (lf 17248936169) (lf 1130533258775068692) (lf 17248936169) (lf 17248936169))) (node (node (lf 47830836371463) (lf 810737553593761820) (lf 135249997512726) (lf 47830836371463)) (node (lf 94905178124558540946620442) (lf 8264852999531353325596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008925627905540248) (lf 1135024762163740718) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050111280234678) (lf 1153059504323035172) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10478164998020038606868) (lf 123151745310764) (lf 130856380121176) (lf 10478164998020038606868)) (node (lf 97926090784102505085681668) (lf 139648446742556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 70925010280529) (lf 13690830912) (lf 70925010280529) (lf 70925010280529)) (node (lf 3326217) (lf 1130534363923857512) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 8560262102494514708488) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 1135019269370642508) (lf 8707908139066776682552) (lf 11068532865973856010252)) (node (lf 59928820162573) (lf 1144014369366392872) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 1130531058946473992) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026924173) (lf 3228021) (lf 140747018862606) (lf 14026924173)) (node (lf 93696104730989123407855638) (lf 963853888912736280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1008918473160097836) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 11007123492) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532423) (lf 86865915248670) (lf 129753378816036) (lf 118208171532423)) (node (lf 4362575925) (lf 85767544471580) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1135006070465888308) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 1130531062167699512) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999903581552459926) (lf 123156241842222) (lf 6789149506826970382372) (lf 999903581552459926)) (node (lf 127008023044231) (lf 10603577374) (lf 127008023044231) (lf 127008023044231)) (node (lf 1153045214564942040) (lf 17046683712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440925) (lf 8559919828922833928200) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 129751499767816) (lf 1106053)) (node (lf 125356406513826) (lf 100066497560630) (lf 9002902910864219226148) (lf 125356406513826)) (node (lf 57730333745221) (lf 918821191039942686) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892547) (lf 123158993305676) (lf 1892547) (lf 1892547))) (node (node (lf 9740205152083657170950) (lf 3293523) (lf 130851279847436) (lf 9740205152083657170950)) (node (lf 31339638579237) (lf 1144031966183538774) (lf 9445777908613570691140) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 123151745450024) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 1130533258238197772) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944596496403) (lf 3383707) (lf 101165002326036) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 918817891968090136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 100059853537326) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936101521842143284) (lf 14496522328) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10330573028832560971784) (lf 1144003926154002462) (lf 134152767569976) (lf 10330573028832560971784)) (node (lf 4228309023) (lf 7527091322972686172188) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 918834384642506806) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 1107993268392067099) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 872488965) (lf 3473717) (lf 9445480638052814864392) (lf 872488965)) (node (lf 1035927981061849222) (lf 1335360) (lf 9445615762534310641702) (lf 1035927981061849222)) (node (lf 128107668906183) (lf 3087368232) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 138552827412566) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888523) (lf 3391835) (lf 7674674273965792755724) (lf 24740957888523)) (node (lf 134702322573461) (lf 702645109048705048) (lf 8707908152260916215888) (lf 134702322573461)) (node (lf 5436448841) (lf 117653515911212) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 1130485979774369812) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 107212584943640) (lf 7674728321559367811092) (lf 6641530511650192507012)) (node (lf 12416630936) (lf 1143997876692221976) (lf 12416630936) (lf 12416630936)) (node (lf 48934106505241) (lf 13422362670) (lf 48934106505241) (lf 48934106505241)) (node (lf 13798732086116386390102) (lf 17181925504) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 972878684850651272) (lf 4496670764) (lf 130855172161606) (lf 972878684850651272)) (node (lf 581699) (lf 112160655638556) (lf 581699) (lf 581699)) (node (lf 778271) (lf 123157516910646) (lf 778271) (lf 778271)) (node (lf 3260675) (lf 1098992666072973339) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 7969885227341442498568) (lf 11074183301)) (node (lf 1400875) (lf 1135017070347386952) (lf 9076680890955053170744) (lf 1400875)) (node (lf 8560262142083443753096) (lf 139646432821288) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274567) (lf 10402988040) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3342691) (lf 82472901722126) (lf 1171471)) (node (lf 31339772796967) (lf 819738698689380376) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 1135007169977434156) (lf 5839167571) (lf 5839167571)) (node (lf 2105583) (lf 10403102742) (lf 2105583) (lf 2105583))) (node (node (lf 100615582834835) (lf 107212853215260) (lf 8707610882799672016918) (lf 100615582834835)) (node (lf 1548443) (lf 810733698323644444) (lf 1548443) (lf 1548443)) (node (lf 123159866572952) (lf 1144037459110920238) (lf 123159866572952) (lf 123159866572952)) (node (lf 2056315) (lf 1130517866820010022) (lf 2056315) (lf 2056315))) (node (node (lf 990878240020267148) (lf 138549404860460) (lf 129757942218856) (lf 990878240020267148)) (node (lf 112713432342661) (lf 900806791724859422) (lf 112713432342661) (lf 112713432342661)) (node (lf 12987084341976450695248) (lf 123151745450048) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178773) (lf 1130534364192292972) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 9003056017858387312648) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 123151745450051) (lf 7674737355146901635140) (lf 11142328850567594852390)) (node (lf 100344827885064449117683724) (lf 123151745286184) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 1130538755527983112) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155209) (lf 3211639) (lf 8560027918612425900046) (lf 1155209)) (node (lf 101717107957911) (lf 1143997876691910680) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974708232082422267924) (lf 117653516222508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896979) (lf 11141079078) (lf 7986896979) (lf 7986896979))) (node (node (lf 7896026205551489900690) (lf 819744752982736926) (lf 140748495257636) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 1144000075715149852) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 918833285667848244) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131196) (lf 1130538758749208632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 303139) (lf 1597486) (lf 9002758795676143108132) (lf 303139)) (node (lf 8486466154191170060422) (lf 810734799982854174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843877) (lf 112163608428616) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 81372987424776) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 6125057697579801018376) (lf 1597573)) (node (lf 1368103) (lf 12214362166) (lf 9003056033251550101540) (lf 1368103)) (node (lf 48933703852041) (lf 963857187447930910) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925283) (lf 9372081008709192351820) (lf 1925283) (lf 1925283))) (node (node (lf 10268778629) (lf 3473749) (lf 6789140486433576091660) (lf 10268778629)) (node (lf 64324987412517) (lf 1135030259721961539) (lf 8707800060372300988486) (lf 64324987412517)) (node (lf 5436399631) (lf 14362001448) (lf 5436399631) (lf 5436399631)) (node (lf 68726792478765) (lf 10403037198) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46732801155093) (lf 3506559) (lf 118757188632596) (lf 46732801155093)) (node (lf 31339772813337) (lf 10201071640) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571270) (lf 1008906378532012078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 15838699628) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462601) (lf 109955994943523) (lf 114362363281476) (lf 101715094462601)) (node (lf 8523341855) (lf 9371765730346996776988) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 1144014369366474806) (lf 16980353229) (lf 16980353229)) (node (lf 70927023841345) (lf 1130517868967493702) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 8560117987306438590472) (lf 1409392645)) (node (lf 57727112241189) (lf 138546787147840) (lf 9002947947960004640806) (lf 57727112241189)) (node (lf 128107132035269) (lf 112155286667304) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 139653010145376) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217674757) (lf 3318163) (lf 8707745985290935238668) (lf 42334217674757)) (node (lf 134702591025317) (lf 9371648634557661675544) (lf 9445795929609149972560) (lf 134702591025317)) (node (lf 1513262256791060552) (lf 139646432821292) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8523735087) (lf 1130494775867523092) (lf 8523735087) (lf 8523735087))) (node (node (lf 810733704834072708) (lf 13087473688) (lf 9445795896623801139220) (lf 810733704834072708)) (node (lf 499755) (lf 123155503644696) (lf 499755) (lf 499755)) (node (lf 53332287234073) (lf 13690830894) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310421687) (lf 1130511269615927332) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 221195) (lf 13086752812) (lf 118761215164496) (lf 221195)) (node (lf 1630403) (lf 1134992876326518812) (lf 1630403) (lf 1630403)) (node (lf 15101321375) (lf 918844280247222336) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 1153059507275825232) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3506497) (lf 9445624753240890982408) (lf 1105927)) (node (lf 24741897609229) (lf 112155823800387) (lf 8781541992974418231352) (lf 24741897609229)) (node (lf 15772262603) (lf 98961684070440) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 1130504670667014152) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 3309929) (lf 107761669537806) (lf 25840603750407)) (node (lf 65424767508503) (lf 10200907800) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089988771729391762) (lf 117653516058668) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248919761) (lf 1130517865746268182) (lf 17248919761) (lf 17248919761))) (node (node (lf 118208171548823) (lf 85767544659996) (lf 9002947939163911618582) (lf 118208171548823)) (node (lf 1564827) (lf 963856087935942684) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 8264961099116549947444) (lf 1007709) (lf 1007709)) (node (lf 2072827) (lf 1130534359494672422) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 100066497314862) (lf 140753058660456) (lf 1302559)) (node (lf 8412634141899923931268) (lf 86864505962526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490649) (lf 1008923970718318656) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277079) (lf 1153059509289091182) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 9445804897225986129928) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 688195) (lf 9445624786226239815748) (lf 91277957943849737030778894)) (node (lf 114912724082885) (lf 918844280247222312) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621353597059760168) (lf 1130485979237498892) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 114358739894408) (lf 3342711) (lf 9445471634152094990350) (lf 114358739894408)) (node (lf 101717107859607) (lf 810731501447970840) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 14362001452) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662515) (lf 13153894427) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 918823944785068062) (lf 118758396592166) (lf 1253401)) (node (lf 8389107757) (lf 918820090991198236) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 12080283700) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 1130512371275055172) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 98960543318068) (lf 8707691955289546227748) (lf 1351843)) (node (lf 48933166964805) (lf 7527091324072197799966) (lf 48933166964805) (lf 48933166964805)) (node (lf 843843) (lf 117661166649416) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 8559955857719852957704) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 9002749773083725561864) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 109955995164736) (lf 9003083054849314373668) (lf 88858040197222780681601030)) (node (lf 99135754491495030974873608) (lf 8265105202209998159902) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8929278100447367282850) (lf 15033172052) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3408215) (lf 8707601870102859120652) (lf 1138699)) (node (lf 64325255864341) (lf 16912449603) (lf 8560262136579375169606) (lf 64325255864341)) (node (lf 7449698319) (lf 16912449576) (lf 7449698319) (lf 7449698319)) (node (lf 13429788191944845590604) (lf 1130511268139532302) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 83417800140907063963435012) (lf 878287699444989976) (lf 135249863294996) (lf 83417800140907063963435012)) (node (lf 35737953542185) (lf 109961363914776) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 112155286831150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554908639412) (lf 16375832692) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 119307280490633) (lf 112163272884264) (lf 130855037943876) (lf 119307280490633)) (node (lf 139650796011678) (lf 1008892084880932892) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510338135) (lf 8265060179407863906358) (lf 6510338135) (lf 6510338135)) (node (lf 141304359002337) (lf 1130534361642156102) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 9445561702846107680776) (lf 4630683653)) (node (lf 31338833158153) (lf 918844288233209928) (lf 9445777892120896274470) (lf 31338833158153)) (node (lf 128106595131529) (lf 139646432804904) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 137998775836694) (lf 15906676933) (lf 15906676933))) (node (node (lf 10537246859) (lf 3473761) (lf 8560226075896518934540) (lf 10537246859)) (node (lf 134702322458773) (lf 86871619387416) (lf 9445804952201567518828) (lf 134702322458773)) (node (lf 15101206733) (lf 12080021548) (lf 15101206733) (lf 15101206733)) (node (lf 16040960233) (lf 1130517865612050452) (lf 16040960233) (lf 16040960233))) (node (node (lf 30238650343447) (lf 1144003925751349272) (lf 114359276273686) (lf 30238650343447)) (node (lf 516139) (lf 9372080980121890029592) (lf 516139) (lf 516139)) (node (lf 123709622509721) (lf 688174) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310192311) (lf 1130533259848810532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269899) (lf 10939433004) (lf 134154378182736) (lf 1269899)) (node (lf 46734412161093) (lf 9371909845535072895004) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465621446814) (lf 1135017065582231616) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3547567) (lf 1130537661385048152) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 8781587002582412951560) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 13690830915) (lf 8781587028970692018232) (lf 11068532865973856059428)) (node (lf 59928551710789) (lf 900819985864507432) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 1130512367248523272) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 3285391) (lf 127552879132686) (lf 10671480967)) (node (lf 65425170161703) (lf 819738698689396760) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327403610181) (lf 139646432968748) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105577) (lf 1098960780705824790) (lf 2105577) (lf 2105577))) (node (node (lf 100615985488019) (lf 10469531676) (lf 108862657576996) (lf 100615985488019)) (node (lf 2056363) (lf 85764994334748) (lf 2056363) (lf 2056363)) (node (lf 1007711) (lf 98961684168756) (lf 1007711) (lf 1007711)) (node (lf 2072701) (lf 1130511270958104632) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399822) (lf 109962102112302) (lf 140753461313646) (lf 10551960982613777399822)) (node (lf 5839069255) (lf 1134993975837818910) (lf 5839069255) (lf 5839069255)) (node (lf 141302345474257) (lf 15033172032) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424537) (lf 1153059509825962102) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 7674485122781442850828) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 138551552344148) (lf 9002947964452679057476) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 1135017065582231592) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621353596925313064) (lf 1130494775330652172) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 9445624756539425865742) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 9371756720948718764056) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 1144037459110920236) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 13288128539) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 1008895937332641822) (lf 135251071254566) (lf 31337759301641)) (node (lf 16980091037) (lf 10469359644) (lf 16980091037) (lf 16980091037)) (node (lf 6510321741) (lf 9371909858729212428340) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186634747966) (lf 972885277557686299) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351717) (lf 98961684193332) (lf 9445561718239270469668) (lf 1351717)) (node (lf 57729796874311) (lf 900806791725056030) (lf 57729796874311) (lf 57729796874311)) (node (lf 106994141370981130044981282) (lf 139651399532616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 90169080578056) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 548871) (lf 3309863) (lf 114358336749576) (lf 548871)) (node (lf 88255274414891845003001860) (lf 13087703092) (lf 8560181053094384680996) (lf 88255274414891845003001860)) (node (lf 48933703852101) (lf 10603724830) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876131) (lf 1144026463994544204) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143286557491204) (lf 3244369) (lf 108861046964236) (lf 9740205143286557491204)) (node (lf 16308953267) (lf 14362894422) (lf 8707908145663846449220) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 1135019264605519912) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 972862741059141644) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3506557) (lf 9445795893325266255886) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 100065759117336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 1008905279020367918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936101522781798452) (lf 16846028880) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48932092846101) (lf 1134996726899245086) (lf 118759604551736) (lf 48932092846101)) (node (lf 4362592287) (lf 8264952078723155656732) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 139650057355316) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099734106334) (lf 1130534361507938372) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3375413) (lf 8560036922513145774088) (lf 1597587)) (node (lf 100066766635142) (lf 123156241842240) (lf 9445561719338782097446) (lf 100066766635142)) (node (lf 119311039013063) (lf 9371954882630858309662) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 123159664394326) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3178841) (lf 8707610877302113878028) (lf 11476787339)) (node (lf 93091568025196665124454420) (lf 1144052854756982908) (lf 9445804931310846591046) (lf 93091568025196665124454420)) (node (lf 12322920488879407022094) (lf 4295344172) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906676941) (lf 1130534357884059662) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516339658901) (lf 89620398735384) (lf 8560117993903508357140) (lf 99516339658901)) (node (lf 101717107974297) (lf 9371864807339775852568) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603545) (lf 138546787123246) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975162455) (lf 16846340214) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 972878684850667668) (lf 1597480) (lf 118760544075846) (lf 972878684850667668)) (node (lf 1441222253865320504) (lf 9371846795140289593372) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8523604055) (lf 1144014369366638646) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 1130531063778312272) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 9002893888271801679880) (lf 10000375941)) (node (lf 10920940896786378440740) (lf 13423370312) (lf 7674728341350577111096) (lf 10920940896786378440740)) (node (lf 8560226109437932765320) (lf 123151745138728) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 1130481580922486792) (lf 1892455) (lf 1892455))) (node (node (lf 13758603405) (lf 3195235) (lf 8707908114877520871436) (lf 13758603405)) (node (lf 9002857884217955877012) (lf 10200875032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712329) (lf 963870381587218476) (lf 1712329) (lf 1712329)) (node (lf 16040927441) (lf 1130534358286712852) (lf 16040927441) (lf 16040927441))) (node (node (lf 47832447049751) (lf 878300893853155356) (lf 140747555733526) (lf 47832447049751)) (node (lf 1564861) (lf 86871887822876) (lf 1564861) (lf 1564861)) (node (lf 123159866687640) (lf 1144031961552699438) (lf 123159866687640) (lf 123159866687640)) (node (lf 1112522164304265398) (lf 1130504672680280102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10478164998020038606860) (lf 1335340) (lf 134154915053656) (lf 10478164998020038606860)) (node (lf 97926681079912863791333380) (lf 9372080982320913285148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106390194929471084095537232) (lf 1135019264605519936) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3195149) (lf 1130537662458789992) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 8707836055084459556872) (lf 4765048839)) (node (lf 25841409253391) (lf 1144026463994478659) (lf 9076843020541638803512) (lf 25841409253391)) (node (lf 59928551661581) (lf 109955995140136) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 1130533257969762312) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171593) (lf 3277173) (lf 6125057700878335901710) (lf 1171593)) (node (lf 93696104703966975552176150) (lf 1008889885857529880) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632900) (lf 13690830892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 11006861348) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782210711) (lf 89620801241118) (lf 130852890460196) (lf 118209782210711)) (node (lf 4362575917) (lf 963856087935975452) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1144013269854847028) (lf 1810635) (lf 1810635)) (node (lf 139104664395965) (lf 1130533261190987832) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999903581552459918) (lf 123151745310766) (lf 8560036937906308562980) (lf 999903581552459918)) (node (lf 1035945575462789314) (lf 1134993975837835294) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153045214564942032) (lf 1144052852273938496) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473693) (lf 6789041405042750504968) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 134149546344456) (lf 1138821)) (node (lf 125355399856260) (lf 100061195821110) (lf 9445624768634053771300) (lf 125355399856260)) (node (lf 48933166948361) (lf 8265060166213724373022) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892515) (lf 9371954907919625748556) (lf 1892515) (lf 1892515))) (node (node (lf 9740205152083657170948) (lf 3375445) (lf 135249326424076) (lf 9740205152083657170948)) (node (lf 31339638579221) (lf 15033720928) (lf 9445840959008353992772) (lf 31339638579221)) (node (lf 5436432455) (lf 688168) (lf 5436432455) (lf 5436432455)) (node (lf 9224444023324234301610) (lf 1130534357749841932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465171) (lf 3408255) (lf 107762072190996) (lf 29139004465171)) (node (lf 1515577) (lf 83568521379864) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 918834384642424878) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 16846094424) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 1144021518340046878) (lf 135252279214136) (lf 84122774184073)) (node (lf 8523341879) (lf 7896026204447548293148) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 100061195796534) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 1130538759554515012) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 7231952413996934955016) (lf 1409359877)) (node (lf 1035927981061849222) (lf 548928) (lf 8707755006783841157158) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 98959536521256) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564549) (lf 139652339056726) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 3440987) (lf 8707691942095406694412) (lf 42333143932939)) (node (lf 103916265447589) (lf 8264843990133075312664) (lf 9076843033735778336848) (lf 103916265447589)) (node (lf 6510223437) (lf 123151745138732) (lf 6510223437) (lf 6510223437)) (node (lf 8523735147) (lf 9932333076) (lf 8523735147) (lf 8523735147))) (node (node (lf 702645114753925252) (lf 1008913529116033048) (lf 8560172037099036901396) (lf 702645114753925252)) (node (lf 12416614552) (lf 8265105198911463276568) (lf 12416614552) (lf 12416614552)) (node (lf 53332287332425) (lf 112155823800366) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798700558169410289718) (lf 1130494776941264932) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 237595) (lf 98960543219756) (lf 134153707094086) (lf 237595)) (node (lf 614467) (lf 9298077833243826683932) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 9371954895824997842998) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 1098992666543030352) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 8560181037701221892104) (lf 13221666949)) (node (lf 3154485291) (lf 1144024264971190339) (lf 9445615772429915291704) (lf 3154485291)) (node (lf 1663051) (lf 819754091852234792) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 16845438984) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750411) (lf 3178857) (lf 90169483231246) (lf 25840603750411)) (node (lf 34638441930791) (lf 83567179038744) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704933395) (lf 1144014369366392876) (lf 5704933395) (lf 5704933395)) (node (lf 1958097) (lf 16845553686) (lf 1958097) (lf 1958097))) (node (node (lf 118207768879251) (lf 900827138327379996) (lf 7969822184643240591382) (lf 118207768879251)) (node (lf 2056381) (lf 819740897712603164) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 16912449582) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 1130522264866586662) (lf 1024123) (lf 1024123))) (node (node (lf 990895282651873428) (lf 138546787147820) (lf 130857453863016) (lf 990895282651873428)) (node (lf 125907840311429) (lf 918821190502776862) (lf 125907840311429) (lf 125907840311429)) (node (lf 12987084341976450662480) (lf 688192) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3195157) (lf 1130537662727225452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 9445777875628221857800) (lf 13355786375)) (node (lf 11142328842320922066958) (lf 123158389325908) (lf 7969885260326791331908) (lf 11142328842320922066958)) (node (lf 100344827939109294114947084) (lf 524328) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1153059502443986952) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026907785) (lf 3252619) (lf 8707601871202370748430) (lf 14026907785)) (node (lf 135802102669491) (lf 810731500105793560) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 688172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986896947) (lf 16845684774) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026202252887867526) (lf 89620801388574) (lf 101166210285606) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 810733698323693596) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 8265060178308352278580) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 1153059505665212472) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 319523) (lf 138546787147822) (lf 9445480653445977653284) (lf 319523)) (node (lf 1035945575395639430) (lf 8264952079822667284510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942181) (lf 9298077857433082495048) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 7231790284410349322248) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 6789140484234552836104) (lf 1138823)) (node (lf 30239724216359) (lf 13087719478) (lf 9445777891021384646692) (lf 30239724216359)) (node (lf 57729796874249) (lf 1008893184392724510) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 14362001492) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3490133) (lf 7231862344203410636812) (lf 13490004101)) (node (lf 33538930286629) (lf 1144037461594194016) (lf 9002947965552190685254) (lf 33538930286629)) (node (lf 7449747471) (lf 15033172008) (lf 7449747471) (lf 7449747471)) (node (lf 68726792429645) (lf 9530466318) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 29139004465157) (lf 3539327) (lf 127553281785876) (lf 29139004465157)) (node (lf 35737953558569) (lf 1134990677303099416) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191327264458147414166) (lf 12214255662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908754100) (lf 16846258284) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 119307280507017) (lf 109955995164712) (lf 118760409858116) (lf 119307280507017)) (node (lf 12819292319) (lf 918820090991345692) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 7527172402059630149686) (lf 14832738461) (lf 14832738461)) (node (lf 70927023611969) (lf 1130522267014070342) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483134469) (lf 3473719) (lf 8707691939896383438856) (lf 2483134469)) (node (lf 31338833174537) (lf 139648916504640) (lf 9445669805729839185958) (lf 31338833174537)) (node (lf 114912455598217) (lf 5637505064) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 9372081019704308629600) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3375457) (lf 7674737324360576057356) (lf 42334217805837)) (node (lf 134702591025301) (lf 711652308303462424) (lf 9445804936808404729936) (lf 134702591025301)) (node (lf 123709085556937) (lf 98960341893164) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718443) (lf 1130504671472320532) (lf 17114718443) (lf 17114718443))) (node (node (lf 810733705035423876) (lf 1134996726496591896) (lf 101165136543766) (lf 810733705035423876)) (node (lf 499739) (lf 9298167903037351002136) (lf 499739) (lf 499739)) (node (lf 12691760790363645214744) (lf 1135019264605519918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135805995245751) (lf 891802896575283236) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286299) (lf 112161125400620) (lf 127557308317776) (lf 1286299)) (node (lf 1663171) (lf 1144000075715477532) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 109956800512064) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 1130531064315183192) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 7969930263337716285448) (lf 1006706695)) (node (lf 59926403964941) (lf 112163272949836) (lf 9076689898154307928120) (lf 59926403964941)) (node (lf 13758980235) (lf 963869282075574312) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 882790748243132424) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154239495) (lf 3342697) (lf 108861181181966) (lf 3154239495)) (node (lf 30239992635415) (lf 1134990677302935576) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 123151745286188) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105581) (lf 1130522263792844822) (lf 2105581) (lf 2105581))) (node (node (lf 100615582834823) (lf 107212853379100) (lf 91270471270436) (lf 100615582834823)) (node (lf 2056383) (lf 1008892084880736284) (lf 2056383) (lf 2056383)) (node (lf 761883) (lf 100067638165556) (lf 761883) (lf 761883)) (node (lf 2089211) (lf 1130537658029604902) (lf 2089211) (lf 2089211))) (node (node (lf 10551816850382935736334) (lf 100060054863918) (lf 130857722298476) (lf 10551816850382935736334)) (node (lf 1026930679425286276) (lf 86865713922078) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345490641) (lf 14362001472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293463) (lf 1130538762775740532) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 9076897037348888281096) (lf 11208417415)) (node (lf 1466419) (lf 1597524) (lf 7969930296323065118788) (lf 1466419)) (node (lf 130305886871693) (lf 109956800512040) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282128667113555558440) (lf 10403020812) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1543675923) (lf 3449251) (lf 8707610878401625505806) (lf 1543675923)) (node (lf 135802102669479) (lf 8264952076524132401176) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1135024762163740716) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 13154607172) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 918821190502998046) (lf 127554489745446) (lf 13745439023113)) (node (lf 8389107741) (lf 85767544487964) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 1144013269855010868) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023792239) (lf 936856480001851419) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1368227) (lf 900818886352986164) (lf 8781478931584518651940) (lf 1368227)) (node (lf 57729259987013) (lf 8264961087021922041886) (lf 57729259987013) (lf 57729259987013)) (node (lf 942187) (lf 123158724870216) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 6124994647185017716744) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 9445471630853560107016) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 112161125400640) (lf 9445804912619148918820) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 117658348077086) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 1144037459110920276) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3424599) (lf 8781388846397831544844) (lf 1006739467)) (node (lf 64324987297813) (lf 16913031292) (lf 8707836089169320017990) (lf 64324987297813)) (node (lf 7449665551) (lf 17046683688) (lf 7449665551) (lf 7449665551)) (node (lf 13429720636300764741676) (lf 1130512367651176462) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86321931657363) (lf 107212584615960) (lf 140747421515796) (lf 86321931657363)) (node (lf 35737953542169) (lf 918817892505059352) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 5637668910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 16846323828) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007061) (lf 13086916648) (lf 134153572876356) (lf 119309428007061)) (node (lf 1441187619047702584) (lf 10469507100) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794719) (lf 112162400469046) (lf 794719) (lf 794719)) (node (lf 17249067233) (lf 1130537660177088582) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 7305793433487435923464) (lf 4630814725)) (node (lf 57728185999397) (lf 109964249694280) (lf 8781713119864653971494) (lf 57728185999397)) (node (lf 119311039013001) (lf 4295344168) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 137999849668635) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758472331) (lf 3490145) (lf 8707800028486463782924) (lf 13758472331)) (node (lf 6936804533563976614036) (lf 9297870665461944008728) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 1135006070465789996) (lf 15101206733) (lf 15101206733)) (node (lf 17248936173) (lf 972858891627593748) (lf 17248936173) (lf 17248936173))) (node (node (lf 47830836387863) (lf 878288799225069596) (lf 118757322850326) (lf 47830836387863)) (node (lf 516123) (lf 6641539521041959993372) (lf 516123) (lf 516123)) (node (lf 119311441666201) (lf 138546787287086) (lf 119311441666201) (lf 119311441666201)) (node (lf 135805189939383) (lf 1130534359360454692) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286173) (lf 5637693484) (lf 135253889826896) (lf 1286173)) (node (lf 55531042086981) (lf 123155772080156) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 112155823800384) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 1130538760896692312) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 9002947931467330224136) (lf 1543626759)) (node (lf 11068532857727317475340) (lf 13691805772) (lf 9076734934150581715000) (lf 11068532857727317475340)) (node (lf 59928820162629) (lf 963870381587218472) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 936833943771676680) (lf 16577798375) (lf 16577798375))) (node (node (lf 86871016292486) (lf 3482023) (lf 129751902421006) (lf 86871016292486)) (node (lf 65424633159703) (lf 83567179055128) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 1008916274136809516) (lf 48933972254741) (lf 48933972254741)) (node (lf 1908945) (lf 1130537656955863062) (lf 1908945) (lf 1908945))) (node (node (lf 118208171532435) (lf 13087506460) (lf 114360215797796) (lf 118208171532435)) (node (lf 2056347) (lf 819740897712635932) (lf 2056347) (lf 2056347)) (node (lf 680011) (lf 963869282075672628) (lf 680011) (lf 680011)) (node (lf 70926889558125) (lf 1130512370469748792) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86441664369572064459407374) (lf 112161125400622) (lf 135256305746036) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 1144001175226777630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441489) (lf 1135030259721961536) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490073) (lf 76974940848136) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3440975) (lf 9445372553860781031436) (lf 1122313)) (node (lf 12282405043) (lf 139648916504660) (lf 9076734940747651481668) (lf 12282405043)) (node (lf 130306960629957) (lf 1144024264971190312) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257865) (lf 1130504670935449612) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 3391869) (lf 8707800029585975410702) (lf 10134659219)) (node (lf 105015642742935) (lf 819738699360550936) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 16912449580) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 13288824902) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 48929945346057) (lf 1008893184392585246) (lf 140748629475366) (lf 48929945346057)) (node (lf 138551150149788) (lf 1134992876326207516) (lf 138551150149788) (lf 138551150149788)) (node (lf 8389402717) (lf 123157382692916) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711704186634616894) (lf 972885279906660420) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078370853) (lf 107214463991860) (lf 7305793448880598712356) (lf 29140078370853)) (node (lf 44535120453641) (lf 918821190502973470) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 963882476215369804) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 91268592222216) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p37166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c046c659277100060468001011d08b617b822ca6a70eac01983c8832306449a9540d876650329d4c7e30fdd21769d4885ca82300cc9cb540d809e5032a07c1ef0cb60882a06c43907ad502e1d6865709ee0f7aa04c39b27cb16ec0f2480385a20a7440193e4a5bf003400e92dea80f0adc0995405916a201aa01c86b27ff4ffc33954018ada120a9ffc8b511a94ff63088712a72f0eac31784dd079114761da8425272d146e28d856b0a394cde03d9336a7f71bc4320861ca7f3137c1e453998c824e629fbc3b325bd4fd632b84ff07bd4fce9e3805d27e3235404587c3916a1f0a9f7c19700d6026a185c66b00de0fb2184c30906a20c2a9f6c6350d054e260f69388a7cb07bc9f253eb8a1e0fb29f4c00d02d54f9e0f78237043e4eb404553e58c9e018c11043e7876a0f9a3eac8dd0fa90b2603a83ea858b0b241a482c4a7c716c42f1531d80f64c729f0c1550b7214629efc50d07cd35969ee8d6506ea32da9eec36b06ca0d9c65f53dba7b61e643cb8ca0a7b732643ca8c9aa7b315a42b183990f1505c60b8910d030a461a0b8c183031244520b6c171003205b29ebc31d0e394f569ea93d722c608f48c453d78482090c8ac53d5a016400411f8ffca7a707d4024820aa7a30e1c2d185528e3b2be41918d628e2f1c7430187168183007c06092e8a79f179421f85e6a79b164426193cb8f42179a9e4c9051027237c409481790b2205a9e3c64d0cf14f1612782708427191410942f38de21c520f3c34d068e16d40f342ef85e60bbc1b0422f872e08ba96bc2710ea24b5a46bc84b11ad08160f6803704b208129e1c0ff02651d263ab87550f451d1637887188bd71d143058748820f06e408385768bd317ac2b185e8a783245c424c34510b2212241ac8f710694efe1d9864107b14ef63a187410602145a0e8c1b703a14eee2da85e291c723ec47153b985a608829dbc01b0c394ed61d6806707bd239e46e88e6a7670b1c19753b1809e04ba9d7c1f70cd218729d6d2db0f7d4eae04487fb8ff64ea647d87c0a74f4b6c46753a581124e8e43388f90f7d4e8620b83fd1cb94e7e7b582991d914e76273939b9206224e47b8892a7330ecc21d9397808a0f5a9cac61d0eb21bdc2bb539380161fe447c87a4a7230e141d043c787560f1a9c7c8f910cd4e360f682048de71d64379538b8756189420483c68de71bcc2bb53898532189c01d820690771894206867890070c9440188f910754e1e07f812ea70b11442be846aa70716ec1cd878ca5c30e5c97045538aa6172a9c0c7570b6e1cf43c5537f83620e3409e81daa6fb06c41c880d903b94d5e1c29356a6f70dd434d8762a6f317342a9c3a508e722fc460885483cb06e40f2446d88da154c23953778af614bc2e353758a0a4dce3db87f0a6e306bc2e584e103891dc62ca8770826f1d543b787710de218ec30e41318262004409b536f83ea010c32182b504214db602783d28f571f043d4c00b0f561ea21f7c07907dd4dae2e6878126d3242c45b47dd91ee1f721f7c3b50a2619ac1f753678c6e0f429b2c62704094d8e0fb9362a6870ed49a1536385ea08b29b0c3990f114d7e0fb866304554d761438360a6b709fc1825359809e04ca9abc36b07494d561bd8212a6a703fc0b7478f8eae1e3a41ec8dd10790fa61da83e888ff18f423f83d0a6a3108c9a248e9a69e19e23e7c8fb0f9d1ec63d888e8a69f4d2c468534d8c8a01441ea534b91f61fea9a4c28b06550fa6287842707d14d1e21493458cc24cf29a1c50f084e0fb258dc4df1635200602682bd02651ed63da8800a68300a4054c1bd01514cfe1da83e8a67b0ed41f55337876a4cda998c01f02e51fb699887eca677128c96ac7b90fe5220696a8880a6731d5c11786690cda1e3a99bc66f07d54cd6336822ca66707dc11744b7896e178a43dc87b2663243445b532f876a0fba996c3b50cde0fba995c58f096e1212994c90d10f5236e47788daa64f16442c98baea64b1bc438948318b1e12123dec7bd10614c8e2c8837b26431d543b8531f91f6217298ec66f04594c6e45b889b921a226a98cc7e311711ee63dc8880901f2404407531791fe22e298ac89b121a23f2451c8c111451ede3db889ea627228c4608838a60f06dc983531190c622d43ff530f905623dc3f2530d82aa06aa983c599260d1e263ab8788a61719e4984c85d11f62342983c37d03a14c1641588f712054c0e2ff8742a60307fc8ac52ff8f76241a97ec90b11f94bee0fc81fb06c14b8e3a792e2a5cb0e0c97252f9909e1f8e48087e2a5ef4bb41d04107820e079297ac84f1053240441452f3876e0ee42bb52f1899a1412977c1af0b1a0712976c8ff109d4bae1bc8127039d4ba60e881cd06f204ca973c27106860b92972c27905c94b8e2c68760a5c306e40a981e4a5bf19041eb52dd8ff24b6e47c8802a5b3245c462c3a110af1ef442b48238f7a208a3d3c7a7118a17f296bd2d10f014b5646f8912a5a709c4968c913103f237c40f4819921a2062967c0ff00514b360dc81e691ff240447f52cb909a4b2648687eca58f24543fac8c10fe9242e486890aa58b0e943f4c90b121a21323ddc7bb0fd14b0e2cf85cc8753184430481b903ca05540a98746839f06dc0e743a787520cc41d352c1835e16041b481c48ba306c42d1838703b5173e2e8854f0b9d4afe18c8383074d) (ReplayFast.packedGroup 6 0x47ae24b932f0cce47aa9f9c03927e5528e31783c8a9430d1c186549f808a18dc1ea467d8cfa457aa4ec56d0bcd526e32f8682a9330a040845497850a0422a4ac56d0bc5221e036890090bf221c42f5341a92a433a33ec6c9241519ee0f1856b268117b633e85ed0cf55256a4793e6a92716d40f153e7a7ce457aa48c8cf0ce5482e24b84952415523e037933ea68307840f1835106a615b40849340a91316ec0f4547988ae02a279bcf371e7215da903c461078d48069849404a3ff4804903840923fd510ea028625007a234498f83c8a80b189433b53fb8cce0fb29fad405281d4fce230938aa7cf12548ae520187fa0fcc90053bd8c7a0f529c2c6dd0bd14dee364890ca6e302f40145365872e4ce62da92cca5d3164c1bc81d0a5cb0b2c3a550f18b260732486c495092643c2480c669282923ee33783ec91f319841f648f78b024dc2478c66d277923be02d93e691bf10149f948dd836e4ba2046c64f0119229e03388a6919b07dc99c48cb87665222464c401288523061d993fa917f0eb49fa486780ce219a45ac1ed26c922ce3a7937a916312bc9c241c5835e07120ebc1b103ad07760d881dc8ecb1d3c3b2420983da0822103c1ed040d071e0d781c6839306bc0e441c1835e07020e1c1af03850f0e1d583c2878b0eac1e248af86224b920efc1b103bd076e0d881da83b306c40ec422383de088a10ec1ef04390f7e1d683de843f07bc10f477d8ea21df23c1c7510f051dfe3a8877e8ef71d443bd47618e9e1d823b1c74f0ec51e063a8878090b31034a3c40fd90b203f23fbc8590fed1fae42c87ea908b230442247ad91821eb244bc8c1117d21de46088969097230443b47df91821f7a3d9c84b0f651f1642587c4908322d442047af916a1eba454c8b5115121ae45a886a8faf22d43eb487591be21d2405c8df101521b647b886c905723dc41548439202210a3e4c9010f9121c64808870908f24344234833921a20ca13ec8dd04f922b646e88f0910f23bc44347c791f61f1a268c8f909a11e9647c87a48bfb23342fe48ab919617f2446c8c90bf915864598560911722bc2b0484791561582422c8b10ac1210e456856089a3222c2684841911a13421a2c8470689209642183448f9721141a247c990820d1213ec82504f903f63e580fc8f5b1f2407e400b8f5a002a3d2c7a500151ebe3d7800a8f671ecc005548d8cce0f9aa0dc5932775503e033940e86170ed418553898806506a164c3b5059108be0fb822e842707d410942058c5a08123b8c7550ee14df62d6937ca6db08fc9c4536787664db21f4c07907d14d560fa935488ff0ecc23f536387664d9a9a1c07726c54c9e03c93428df7163c993410983760422129c7590df507e60fc82528f0f1d5c3c3478b8eae1e2a3c6c7570f1908a60fb822888b30edc22c41cb836e072a0e6c1b70399074e0db81d2842307d4108420d83ea0832107c1f5041d089e0fb822687a70ecc1e943d987660f62347c75b0d1d1dbe3aa876e8edb1d543b6476b8eaa1daa1f6c3b507d90a260fd828889ab0ee426a420b83ea082a0f1c1b903c507a60dc81e883c306e40f047738eaa1dca971c37725c50f561d983d487a30ecc1e854398cd650e2a45c07326bd4e061cc9380a7071d5c9c1534d87664d32a44c47d07a908ae014860d0455521e0a58028a90b10349b542218c9e07bc9d38220a80f03fca0354838216069aa40c42f267951fe212933ca8fb01bc997546f8ac20d14a3788b0a7f310349fc547b8cd64cf2a3cc03d27f151de03794758cce4cf2a39c42f076a1434185541d8c7a5072a38c8d10ce551be4608846a8db0a2c099546b91721722116c06d045920264258808a84308e4a10546980da026aa33c0ff270e00a4063859727ff115c24442eb85d60d82431d3ff10c55196022843b27dd518e0fb82f5044d4dae01e883b26124fe247ac5a126d5200e11c88028fb323d43ec489f8ac2227c282408d847202349d3d3a70cf15186036945f8cda5052a2ec625278d516e0fb807b0cde08aa060c597018108b60fb822ca7bf19ac9ef5459917222464808890a7f30eac31293f8a87f016c33c943f2895515e97c839ea8930eb4a24545580f64cb21e4c3ab0791514e3118678a8a307bc110542183de193ca10544f83ee0bd403b8226a89b0be49dc533583ee0bdc3368228860301dc0fb830126694c760fb931ca89700bc0c2808aa89313e41ef54478ac2227e44f88f7115d4c7617a931ca88b01d499754438c464f1a116c66d0459510698493c691af1f1446b8676a87f235c3e2543d90ba022aa16c19b285950ee40485fd109623329f5c07927d550e61da80790a260fb2a1bc66107d70ed403783eaa86b14bc59448d991f62362a19c62f09ca1c2aa18c01f01bd50be0ce942d8082026aa06c637281950963cf85b30bcd20fe486883f0689229e27c83ad046e196ca12886785a2503a29bc86711f2229c29b542b876a198421883eaa85307dc98e5427831e026a1ebc3b307ad5096a0283de8fa323e43e8542385aa1cbaa10c2d1044150761d9804b283902360f7808ca83f03dc0a453eb8cc20ed421693eaa80b5014435541d89020f52a0dc05d2815506637a836091eb212c47a48c791f6231c2fe47b18f62218a475c8f911d5505e33084230c6e1a0aa0ac1f70455504e42e8086a7730664196408f83de)) (q (ReplayFast.packedGroup 6 0x4a4ab17c40b081241bab16d2812092105c94655c3ab8621cab15c37d0edd58a6266852709d557362cc95ccac1f1664b07562786ce5742b12d01b242608ec8f456158b325852af5c3792bd522ce2be95871165588e3548482ac431334423561f8992164ca1255f58e7a57d2b0ec4dd1be156b6ad695b8ac37215c2b056198b264baab0bc9110efd5856093960eac27031c98356118b2216cc3ce85e6ac1f0df40e7560d81b2582e35a8270ac13031c0e656078992580ab02c8750fe5580e2d8853d0bc54b4e35a92d30f0558063368228abff1c0c15255fd89a60422af2c5af072a1cacaf255fb80e6089aafcc24f042e09b2afbd5c3120557d60ad8306abe70e542d78780abe312fc2f455ef851a20faaf6c82b054557ae09381caabd318fc107555d84e2557425255e786e6558438187eb1212573a37bc6f709a957960a38783258e077aaf1c83f101a0972af0d5db04e1577e03b8226abbb18fc10655db8fea2082aecc21704d50a4e14981c8abaf12f42c79424abab20543dd81c8aba7190c31f8772aba3093c13055cf8d3616243b255cd86fa4c82ae5c589116557263819304ab8f042c27455c58b62179aae1c89309d5570609c8504ab7f1ebc45555bd87121dfaaddc31d272156e61b887030ec156de07380a8ab6b12fc2c785e2ab6715b424455b1890a56be31e83d6ab5b211448355aba5ee1d82ad4c71f02720c22ad3c3a12b4b4bb43b15557aaae11a2ad1c45108d156863cf9592ab3f042c09c81a4a60b0dc49828760ab3b19a4114559b92161e02accc8990f7a0aa2acbc7eb113156563d09593899217a2ac8c5ad01b2077aac7c12705850b8e10b82e2ab1b042c0e7558b88a21292ac4d4950911561e4839585912e171a96ad2d50949560e2da92e0ab034f2412e557f903e09b29e0c7510e5609e49e0557da58e0772abdc66b07cd55e606c85ad0ea21ad4252887d11061ee442187f71226077c27e8782aaef16ac2289570aaeb1ad43c0557382220712982d305054955c63c08881094911be228846e902f205c130556f90962452ab6c845122955ae44984e6a7834f043c155698b560f743958525099a1402ab3c72b0efd559613c883eaac70a54131556186da160c05b811b0391557e3318228aabb208c441555b90ea1f9aaacc66b07d5555e4258906aaab190c106555388b215da3edc7e30fb55546026820aaa9f04e438f8306aa9b18e4106514b841a082c2ff800d2829408e2c981d09ff301e499f4ff7a2963fe403380651fed3fe68a5902300c63fe28a5c05900b601748a5554b80b6100c32d808b27460f7aaa4c6392a8f010c10755458ff60002988c03f29e64c449cb52cf80e24b3aaa1c65b043d55063e188d528a550c6038943102e554fe31380310f821efc9a592db116a081ca24836d049e54eaa9ec05b011154ee327805b2892514413c838b2a731f2440d8270aa6f16cc3c5553580ea51d29fcc02f289621749fc54a389ca528aa99c073120154c63278678aa5f20fc4068260aa5b00bc20794caaa57012410755078c8a541aa7dc04d29f551b6319946c8deb1bd41445529809a190c15e8210aa4f2274280552580960f4aa91c6232a4300bc0c188deaa3f191402883d8aa3b193420280312a37189c285551983f20d82a8bc3612a2b1a340fc55138066022a2f6c7c311aa17b2a88c6110c021c62a87c02d0111543601680570111542e07f82b30265542615a8210aa0f01441eb550591aa1f0c0445503805a1924285c8d7011111d623a84790a13142c2848576aa0309a4a2454ff8c6e10d446554fd809e4fda465c04b119553ee31c94f985660842a7bc07b26a153ce14d94f2a9eb18cc1e344298cc210a29d6c655005a4eb2a79c631040d481e3199206a9e309fc18354ef90ca1f1404454ed8caa087aa75c63708721a0aa74c5912641539e32a805b275b09a404493ad043d10a621482c8a9cb19842168682a9c701dc9af54e1a82a17fc10754df855e082aa6ec06305a25142a6dc893111553663218210a99f00fc1fb94cf040d5306a6088d0a9af158c28c54d58bfe4cf20a7c14f0211534e03581950135534631c820ea99f4d2c46893c6a99b15ac2f147b5807e18cca65829910ca1ed410354cb89be0f223bed3c10ef95326322820ea98f05ec87584f90a6d5316021820aa9874db431388e8a9834d2c103542b80de50aaa5fc30f034d52f609383792977165c0e754af8c4e19e2a36c03f28da081aa24c64f0476087a246c05b0476512a243c4870ace12321e2c03d07895106312944127e5480690093f2a6830e5c183520b8c4a52ba875c065289119f633e88872416457c9a0890d921a43aaa5cc3610d171a2c05147cb90261f2aa5bc5cb108622e2a5ac0ff26b152ce13f82be915b1cbc45688d2a6f74c242f6532d8d1a028e05181f8a417457c33e806d12024cb490553418cfa4cb6036932ca0f7117c9c5467da0f619f48af934108624dec87543c589be0f12a58c49522bd19f69a0907b086219f29f3c39906c141ee867907b27cd52b62c8876aa3d71f8c96050ed86960742874c6210ce5439e31e83d8a0f7457c037907b23d6439a83dd341084a0fc48af94ad21da43a4327862501da41eca57c86327e50bb6176816ea843018ca1054ad80de457c24b932f0cce459aa55c667265d52a61cd94a78b764b32a52c58f0905) (q (ReplayFast.packedGroup 6 0x23f448496cb1189521e0a89486a94f0e6c06694a6ae934b2c0ed42e39066206410b831705c55d1e47f8762ae8316341bb974103895d1629f81aaae87085c8b75741a5fe4b8ab9fd6272e7b204c3f3573b992e0c5c6d642e385c60d0c135573980ee5052b9bc5bb25c15cd671385271c395cce38982c2ae63048c0958028ae5f1c4c162572d8b5a4dfab95cdad06322cd2b94d2f907495c9e1d292cb03b95c9626696bcae471394a214b2f870a0e1c5f148cd919a01cca534abb965e051c55d4b05824200a2141cb051b5204fc5fb42538506094a3d8c7b129455c8616082c32e3f013410747df8fbe21525d5c5890b1a2eaab8ec281005157869be83912bc15c6e13582d703ad5be639d96f8a2e7115422b81f8a1bb46dc8af823522e5434686890cf046a4372b8cc38707062fdab8bc04929a15c4e1c29712ae2b4be41d3571387063452b88c28306c15c3e1d983b508855c3630185ff0e8d5c2e46d87fcae135a549bf5707a5960e7ab82c04b07b15c0e00f816ea5bb4b74103547d889a51f4221570180da089ab7fc0a703f10aae1558360adfb16ec1cd878eadf71c2c473888cadf31cd430e56f78b520772b7ac6ad27055bce42b83a4ade3051cb77c5a903b55bb619183a68dff1bfc46356eb8d36422ab74c84b10294d0613f9340adcf0de40e756398b2e58e247ac75111e90ba61fb82e8ad531064b544b1b881e2c6a726c64f1c99556e1b9955aaceb016cb3a5673880659ca9fcc40d27f1533e31994cea8830ff4a205201881248029d6c0612759030600780c0ac6f1904b1b56c18b3a5b02b72c64921d15b8e311967aad0318c4b4055f5873257d2237c4af08dd58ee2ca963aab1f0de4ac7557386de55ca246c41909195476120951caa03016ca805207806e481aa65c03d29950bb608282ec81fb06cc07e47ad83661eb2420c3b1108113461d884d084fb07cc13e480382f2200a353c3730d4d5b562d796d4aacf0e3cab356b986ee5ae2a7ac03f29e9550e0339542acc7190cb3155b98b0a56e2b70c40f2821528e01e94a2ab9f0dd4ae753df876a4f7a45fc065117d1bd615686f4ad4f1904b5356df80a25322b6ec5992c55527e21e949e91f701ec47d421380a2084ab6dc3952592242c2d796d503b61c7c09c85188d4f162c35356d98b16515c35356d78b160e8c97c86a6adab0e543bf56d38b0a044c1bb81c4aacf169cab356d18b660e643c556cf8b1e12f42f056cd86ce0e7ab1bc3d10b2e58dab65c5af2592242c0ed82d50efd5b263cb85a10b955b1e09e85d09d1316742c085ca9d0f3a247438576a6eb4dd40ed56c58b5204fc0ed56c38b964da43bf56c18a464bc2b5fc5bb07361e2ab5ec4510b061582b5dc153072e0c0ab5cc58d038d5ade02795aead6b165c0e856b38b5a1e2c3c383810d5a4b540ee548987365222b58c34307065ab41cf56af8706093c1cf83452d5b0b3413542e98066189446f864d0c4a4f1c01988d1119e4c7c9c783c90a4e59fa173c2e906760b9a117c22f03c9590e2d284cd2c86140ab55c0310c4e237a37ac1010de9512602d9448ad5318944319410a8db4d2ca3656a7809e0f62a1bc43d286d5a9601f863307915a8e03580ff031e05bab50c13f02822fe2b40c29f040d59f631e9680a76f4e9c10f538d85a20882785cef71e160fd477f4f93807e18cc9c64f79803a4eda21ac4352cf93dce7b983f908163e4a7b9cf7307fe3de258dc18516354d260ba9348ad3f18941e3569d883e59f2b4dc0492bd15a6602695e8ad0f037c07a54338e7a0c323d8c7b12865542602195e8a8972174a2555038c8654223fdc7fb26d953ae3209686a7574b749c64f1d8cc253aa78cd3ab27193c4611980889dd71954204823524013b962d781dc9d2b003406f485f90be0f1a726c621047619da0dec1bd03723a547268e7780e6037a726c6d91d2a1b4c36180e71c9a39dc78c8f111dd63c1420b805b0476540cb48861f0c463b94b318f1cad2f16341bb8762ad2b4b2c1d14e958db23c143618e95092e3c62b49c84f073d5a4620b86270482540ab47c81310a55a3606c8e94914f100c453568b82fe13e4aa556778c7a011421b9676ad13137453b568788660f42b42c4f32cfd5a0e3e188d528095a06219847b07a1547602e951cacff01741ef567d8c7a59dab3dc64b0cf159e627f8a86aa835504044567788f60f52b39c05d047a59cab3ac2372ce7062404556718c121aaab37cd850f2a361ab36c2d3189d5516aa28204acd7109ca3a4e5b87e6396ab34c46708220f1ab33c5a32c65507e27982cb00b205dca0f56658a1a0c1aa05c38707450b663c182d904d914de27b85372815598e15a820c8d4f02dc0e346a38d461a9c30e566187720ed428b555b895e15f405b81c72ab611ba428c83510a1597e2c09572acbb4c1c023960eacb712e41e6844cacb3057c0b28028acaf16843a881af0b02210ab2ac3b3076e120a237c57d08dd594e35286a10c39594638787110c39593e1cb85b902ce0792b26c59d0b42376ab25c60b0bfe1c62b24c44d088a19849975647872e054c0f056458b7205540f1564389461ee445056418b7205540f2563f87261ad496b563d872e058c0f0563b8d52122ab1cc1d329fa121ab1bc64129fa0f5c06481d2ac6b15c42b68518ac670774132c7ed0b95097e132833504bd58c693c905907f2) (ReplayFast.packedGroup 6 0x182c2ff8712af2f07d40fd9796ade70dacb799766b0b30c8c64e5857957a14c460c56b5818e5ad2bcbc6190c0e5e5ac2ac8ff2b95614e2d1838730a317343f681dc8c230de40db86112dfe3ffac27cdcf0a5e36eac26cb150a62373ac25d69503b961261c89666b08f0e149ab97d517b961162bf857d0af63812c21c5231b9d58ce2d183872c6561065988529163960fe16186f12e675f3cb99583d8a5614c470b583b8b3a1402c1cc52b1bad5c0e00b9702b06f185c306874684cf0e440d88266b06b16a40a381deb0671a9c97c97d4b063185c3028718b05f0e241c38c26b05b0e44b6257c9816e5f22c15c24f04d960a6b6f95dd05c34f4c2434267a59220cc41f81d704ce0b8255dc279301d0a0e55d8282b04f190c38a4c1d820a0d8255dcc1d1575545e00f82852a2d0bf61cd81b70eae0df497d8686820b0bf4082485187062142893c5b70f194496118915ea24344948938235224160960ff8cf885134b841974105820a1be4144582384f20dbc0d7824f071609c4a9c881b103a15543f1880f106a072412d829905c960860ff8c96b03f06bc0d88b44b03b0334b2340c98b2e0494064581ba5b2559a968c36b062256e4147d2ed272109be968826e822f06bc08b828f0391606618e8ddcae230e3cb88574386265d0ac0bc0ab260d5fbe13c97eeb02b0d94152581389f6076a064c0c9039960461b58762a72b19ac9ca5629822a58a2c07c24f06da1f22c06c3710ec9602e18a82a4b013203c3e4829504b90d0e1a187ee90a30c4442857ef86de5fbcbfc556587165592c03c27925dd4c3e1b797f9261e57faaf6cddd2bda36b2143c28706095eb61c497ac8e131c246d657118b4e5c42c02c7e32ff1600ebfc92ff2b71600618f97ab2ae55fcebf98d80afdf046cbf757ff859a09b2b5dc6a90ed557b61888d7e9b5f0e0c1c48dae84af095c41f48ef8806196c47752efabda20923c7c3990f1d409e330861c8f97133427447b38ea238d20f4c39703d10a3e14c828f0f96096a08bc36d022d062e0c587e486870ddc97741178fc21f9c41f881306860a3412d410f821e045c3d94273ac8e054c81396ba84df09cc19e826eaffb1a4424352ef8fc623fc977829d25c5214642888aeabff046caff485190a20e7abfdc6c927055fe61b7858702360712bfbc58d02365722bfac38307455bc61c696f0afe735843ca8d82afe320ac3f857efa61e0a92bc9c58d06ee5e4cb5c57a5af4a4622bf6c049008e0afa386cdad1c6a1c263958e268bdf1c342f78708afd70d9c12e57e986ce0982bf3c00d025d5f969c393c8afc716bc1ca81daad970e54b654ee5872a3b92bf0d3c900860afabbed77d166940b611c902cafbf39ac3af8e66afbb127c92857db8c7218d416257d9adbe121a60ec141027a3072bebc6110c121d1abd6d2d90f0155f6af983950b5e55f29e4c2bf2f9e083a131d3c904c55c46395878282c7058c0ae80289fff1d64b884ffda0163ffc11a8ffcaa2b5eb4b6e40a7814e5452bb0d7d71c651a1e2cc81b72b9a5d843439382afaf38d43ca8ddca6071bc49818712afab0d9c1d257d38fe2062e3ee818aafa35f3ca9582beaebf1bf4baf554f8b5e0e54964890b2a9d5f3e15f864305855f361cb8304af971144aae57c986ea0984be3d3c90ec95f160c597c38216583a9bac5a90a4e4dd2969c5ab25a545ce8b98360ae7b16543548772ab7f5cf4130421b87121e541d2421984360864adf5753aea6096abe0c24f04b55d4e0859752af7f1694994889b2f7b12942af8504af774bb497157b988be53d20f4c5b902ce07a2bdbc66b0e855ed639e94f0af671eec48a57b1842a09aa3d5c7ab01155e76b9e825aad5b1fbc3f987c9103e5ab2bc9c7eb2f39409ebc98306a0430e441c98c26a02b408480a823f204d5ebebcf945f060d5e36bc6900122de08ec8c457ad856e583abd5d2f907451f6e3ed818caf4f161cbd357898b32583c15b8772aae316acab8572bae565e2463657a98b0e0da4bd3c11303895e9611a916eaec31d54b5f93830b761994bb05765aeca3772bc4d7891b595e8e1bb92eea6eb13349ba57a187ee412abcfc27f06055e764848764af37079403892ccaf3323f44859566af2f1c4c160477d859a1df2bb8d77120595e567b78fcb048639babc9c66d2f2301cca0a578faf1e08f411b9156af1f3ffc1188ffcaf1b5e3411c823720155e368bb82431ffd5e2eacb96288efb0e2c16982670ef95e2618d8b34af0f489c816823d23dd5e1611f9156a19b01cc03b90ccaf071ab43c6578180d605babbfc06d26655bceb798908a5e3149c978577d9bee14cc70e577b82720c32bbcc5af26fd5dde2c484650ec55dd639187290f4e5242bb9d6012852089c03b851aaee3407c11a906eaedf0e0c18c83a2aedb050439582e6aed705940f148cd8b760e6c4665769850203fc15f52e78b764e0cb5f81e5259a1ab438f8139019a4b9abb3c36b0ec11e3e39e878eaecb2cd41918c96866b0cd41cf57638d220982b8dd68f2c4d1576b8d855d03b9570638f95c0aec34bcc09b575f83fa0b02baec0ab038d5d6e3548770aeb31ab438f96fcaaeb16acaba575783320792baac9052b9d553eb6a954f03b55d4e0fe82c4aea307ecb8e574b87125d2a923c467248d5d3e97f96b8ab67158cad9574d8af24baab8dc1b125922064b8d883eae97)))) (q (q (ReplayFast.packedGroup 6 0x231acabd93d06ae0d6c99b830cb2ab0fc41f48f6506ae0d6c76c96651ea20c0c168823718c564be3ac87570cd664bab32d4292cca23eaca9c05902fa3b82ca8d3092945653e7b28f5d1ed65c8c75b594d889a4cf2ca5c03320f540c63ad8759076a40c246cc8d90dfe1a72ca4d61d1cd5651e3498003118d651628887590eae19b43a0550b809a542ac9ec7590eae64f2ca1d37b2dc15ede3ac87572f6d65061fb94a2b27f39842098e62b27b19acc9dc50d0e81646e312841126a5609e3ad875732354fd63ac8755204f0ad4c134e3f8eb21d5c3a0874309e60b2c9fa93b4836b1d6c3ac83b5204d06ce0d981b51c7e07bc3d7593981fe064c0b759378eb615d41af856f0ad23e3c7ba83b5272950f6a1e9352b26b1d643aa8712b267188446f55239fa2548c763593189263f42c8bc64f28a559a601686212cd1544e23383c6811b016c0464ee18822544a3a5c05b076a1d6c3ac875703ea645c30e861f0c8664c4c998ee10e961434c9a4ee1a71a3b82c9ac7590ade1d5c2b987430a3164cec9887590eae3b647e48f831f8e05f43a58033011614343e08fb7263e5b82c98c7590eae64c47e48f830e96103c2868fb6b2631d643ab841908223e3c7c0992f8a1a1d2ac96c40508223dd2c95c6210ce964a67db84051cc5649e7c883f91cdd648ec918f8108123e92c92cf6308023d7ac91c40d08263dea787cf0f08263c1ac90c50f1ff1647ec8f83fd08123dd2c8fcf9507ee3deac8ed91d07ee10047c0591d9f2e10347ba591b8cce1aea9e1c18f278564662ff8740b22f1d6c3ac81f50766191430e59158c52137422f83c2b2273ee4b3b8fa4b2233e647c183f91cc9643e31286231f15217e22f862b10be12d2c86c7972b79642e31283f7278d642634282590d3d641e15993d2a76f193c9db59059ffa090411d9156b2070e1c2d19378b203213c42a98ff8fc623fc44b98fd91ee4b8ac7dc0330c560f22c7cc04931ef083c2ff9738a84f01ac0209426b1eb096413489aaaf0f5e1c11b8231203d63ce06384869e2300c478853b58cb64ed2c78d15922de08cc80058efae524b02c2ed85d2b7963b647d8302b1d708c481258e9a03e1d7c80e51e9a3d2406c81b8231205147a6c74823d046e47a2c74d1f504664892935d26b243608c492057e780325f9ac73c1c331cb4c642e457fd81565ff2c71d57327525b12c70c6a90f361daac6fc1ff22bd637633083e6abef56e438195f6b1b70dbc0e241df872a077ac6cc3932d851a1e1be8686ad570904b555673806259ca060c1b7018162be1b498aeb06b0e34c1a4bab8afe2eaaabac3932ae95a0601d9680acbf0dbcb2f58d78062457aa9dc23b2a755abe41096aeaa7f08eca9f53c1871e4f02abcc3952af163561c78d0cb1870da4c61559b8b42566c2e552538a1e494ac69c389070a0e0c68d58d1b14661acc67d04308124192a1acad50a5633d229ac5352869633616094fd057d632e1ba8760b1930dcc0e357b3af664b02c63c2c3068e0c1aba5d74b2b9562be1b998aeae8f0dacba358c5802e0034065422b83ee08aac61d7ab038d053e090814e984316842d1859d18414bfe97f95cab1830e1cb6253e791721732929c07907d940c6337861c890312049f3502fa05e0fdc8185249a4920fe49294c8b991631dc2918c78991714bc2948c8ab17f0da49bc58bd8bfe0fb2c2ed85d1229566eacd88b6b1770d4496658b986a20d1c16058b788e60e9ac5ac467211162ce2cc8772b163111c1d983cb0c3923d61c488f4b15f0ddc66d58ad882249dab6bc3732dad62aeb9881ceb1530ee430b860d0e86147ac53c369038d628ec51928307f24a72c52d8a320860fdc82658a3880a104493758a18afa15ec6df589f8afa15ec697421b86d6086ac4ec63f0d55053e269814eb1374d341e893670c820b129fec63b27fa1aaab90d7210c161c4ac4cc6350c720b02bc4c37b2f11625e2bf857b1ba1625602782c4b1271cac6eb5891a5965f52c47c36906ce2da255acbb70a622ad2588cb11161e14ac6e54b118a62148c588588d87125bca43bc87710a92ea62c0857d0af62ea2c45cc190a46307ac44c57d0af6295ab6cc3732db1621e71785231c4562161bd96510ee55b0e2d096c2b1070b4c631588186f204ac02581cab0ff0de4ba882c3058207d4b98587da00e46dc8d2951d22bd08be3368301045d61ee0628028b0f309fc1cc8302ace30e4461f42818c0e1854355414f8502053a132c5ff2ce107662d1826503b161de1c383a4b0eb0d641a597e0b08315fc2c0857d175d5e96c20852b0a6a37d28bcd7a522b145968bc91cd046a4592c39d6fd073650e40f258718afe16042bd8bb4a48f491c92d586f9b8a33643538b9e960b011c582586d87223472c35d2912552101482b57058c7a0f429f3c63d2e09488e1a88347058d47ce02082c6850f0e6439a8286a3cf0da41b3836b16d547963f681daa033168c13281da85570abc15550178eae09fc9f35015a032479480b8235048240528f2d019048608e480a5017a02e08ec8f25019a032479c118823d2029479e9118233206940668f991e7046e4062c34d83d1662148c5945843b086375ac33c6d1088d618e1409862b0cb14c429a8df0b0c70484084586182aa14fc28b585f8afe15f4609571d8afe15f46e352fb86f206dc97d971d06c1617644b85ccb0b7) (ReplayFast.packedGroup 6 0x4b6ca4848bf8eb21d5c3a0874309e60bdc9da8f508e0b23c47a746cb98fa31dc3818c528caf1b7c1ed86cb0e0a195c7db93c30891195e38286cb0cae1b7c16193f5087e4d0c7568e651cd6189433988d1119e4c7c9c79941117e3924725819f2a153ab63658ead1db30accaa84ead8d961c149a193f50986195c36f82c31d5a3f1c76194a310b64e3c45f967f1db213cc0cc85469d5b00cc02e93f50cae0b0c312992d11a2233c46a931f271e1f0c45f8089058608ec75694a31dbe513c7ab4ead84763ab4a278eb4a6870b0c9fa86df1f06643c32b8673119e4e3c45f8ed3033210fc72c967f09e6130c2a347058d96195c36f82c329f24fd43828f83321e19cc467938f117e3b4c9d08e592cfe13cc0cc85488e0b4fd436f82c331f24e840cc99230e0a542c9a18f1eb25b0b0c33953438c4a195c2728673119e4e3cc968e488e0b648c31286df31f206649d093f50cae0eb41618705269a4d0c7358e49325f218ca515343b25e4d4a382c625058617fc31f93430e0a39ac7e78f5726a64c2472647058c4a1b9c33988d1263e238cc8d83c907861c14ca38e66b2471b7cc7c819927424fd432b82c31f8e3994c91992f90b64e3cc96d67f09e613242a259238586528ca858ec2b1f33c4c16186570c4a19cc467938f117e3b3aa7cc6570dbe0b0c7db8f810c4a53e476b9403117d53e67c086df1f6e1b2c9e18e630066189416198f929f20f1c36c86cf263e3ee47dd991191a25b92c7cc56f07b61c7c2b985150cae1d5ca028c7f18f2233c39592db281e317417a8f4ea9f315d42b785690ae608ec7a793430db217fc74ccfb92a563a62365c6df05861b2c7db8f63098e31ec12180f31cc53d9e32199348d971b2c7b34fd5b22231ca7b3c6df0d9e3f1436f849f01d63a8a365d4f90cae0b0c31286cb1faa19cc46888cf263e4e3c45f8ed127423954019823b0db25a7c7a38f6708ce63e473f4fd58cae0b0c1218673119e4e3c45f8fd50d9e39a424f80eb1c8d644e01980888d971d5c64f86cb0eee1b847964fd5a7423b3a365d9131faa1b2c78d4fd58d9e3f52c89c2c30eaa644c63e879518cd644e3aa875709864f6cc88cc6d0f2631c2a7cc6df0dc23e44a7c87772b6f1b3c7c354f99f063d74a7c8757193d53e6121941181e639629e1c0431f02189432b82c326de3ef433988d1119e4c7c9c79941117e3b0476b82b327854e86021843f27dd4d3602694f89fb73d9c1218e66811f08dc0474e9988ce3a1a404cf911f8250447ed43e59e36127c74c42c385860fc49d0934d07ca202436f943ba8760ffc1fc8f7aa87739841f98e5887cb0b0c1f893a1269a0f944048e5d1eea102c36f8f94a7435b7c40488ad0aea15a436c9717091522b62ba8569090a5a6c241480990120b0c1f296df3221202616183e52dbe64b472e83f71cb10d769d08e61080a3e52161c2c300d20f94079835d2dbe202436488ad07e64e56750849f1f5522b674e849f1f0d2026c8f88ac86bb03cc1f295470c721914c8f8f988587010c1f283f101360d741d986050c1a084407983f1069e0d6c404991f05864fb4632cf99115b3e0c1f98fa686bb0fc4021809b06ba15d41a7835b115a4e54adb943b18ca084aadbc57506ba0fc402188ad272a026c1f2834f06b62024a1781a12b6e5f4410555b78aea0d74adb88aca72b03bc07480a8915b010c1f8835b0ae607d40149395115950ee1f296df101123b67cb8fb707fa644a456c3e507e215d42b4950901e603b4244934d101320244568f9707e63e92456c40707ea3e52404cf751ef60fec7c043e587e20d742ba856906b615cc0fa83b507ca22b4404804300de23b4a8480f301da039c24480a9269a00a4c919395a7de50bc0844c65a7320b0a476c1b511d922b645681b507ca23b6b6f8f82915b0f941f8841708320d7c11d96df266e3d2234fc07b2cd50d7eb6f835e87d31a1434f435f9ef63e041af8f8b07d23d24a14807b11f60b2ca3a84f30a1a3e1c7c7864911da1b9c45643e98c9e016c47688cf25b6514416583e9325e3b4c16f8f8e91db64ac476435f876a0f6c3ad857506be15bc1ab856906b607d432193f520624e54c9b83051eba620c7a448ed8db23e12404c3e52dbe39621f2c3b50eb615d43ac835f0ade0d5c2b4875706b607d41d599550c4a10444049031272a1874323866711da015403c807500de0f94725830d1c8e394c7368e6905be09a40f78d131a36088c3578721287523b6caa841103ea202481883f1081a1024aa38e5303de1d643ad83b50c3a199c734856f0ad215d41af93951cda398473186470c4a0eac1ab835b07d24cfc725830d09e60b7c63282391caa4fd473586e70e5e23b4463868529ab1b647334c658eae31943bb8ed58dc239ba161d42f03420b0a404d9550812103420883bb07e20d5c1ad86430bfa3984c918fb1008601bc04d93ef285e068476a8ebd2cca3d844018f4c8bfb190c31f85ff0c4a0eac16494d500aa01e403d806f1c96394c7318e671cd6391c32786cf1cd21a1413485fd327a39b22fec1ef0dce0b7c2fe88090445043e08785fcb2ab06d41f899551cca01bca6a81b532aa551c73241b583ea18e40da5955881e102c1d583f11f4e3edccaa93f5327a3f1c7e4862f0dce0fa476c805932ae50a47a882df0cb21b3c0758ea31ea207bc3ab8fc504d2088c68d88050d5e)) (q (ReplayFast.packedGroup 6 0x8b603388ad05861d5445f806509163e0c32682c300ce0f6c2218447163617fc32187251f1e08b471f8f48845b3e2c7c186210cee234c41e810b045a6514bbf994f1da60b2c14e817906491c96032848b1f06188432682c300ce3dec33b88cf115a1d543ab872518663d24a9984951d392c6e245806700ca3e0c310864d058619dc46788ad0eb61d643aa875716363e3c61987251e92269c9d74725a71e4b6c1d681ef281e4ed4392872b0f4e32843498c88986719b47bd4b1b80ca019c7bd875b0eb207d44d3861d0cca19b62498f86891718e416181f51865019603388ad0cda2c6c63b863900ca019c16181f5326a1d6c3ac8fb118f613944cf848a98ef19b4032803d00ce22b41618c770c8637a43268df32e463ec26f9d07b261251726f4cfa71f8e117c2728c8098ef19b4032803d00ce22b4161952b18ee2c6c7d34c778c56193433b88d1263e41ec25c8e848cdb019403382c30eb21d540fa866d1f5218fc6198fa70c9a510c27287131f6130ce3ad87590a6e31ea336c06500ce22b41618f671bd237cc61984e518ee267c71e866d1f8538f63ad875903ea5a6c31f848b1d1537ce2308c8109ca3f3cc9886bd1f8d37a60328f6705865104c85995118673f3cb4d8e909637117c642448b8cfe1872110c0ed163501961108067115a01942458c331d0a0134af48ead1f5130ce033969b16363ea229bc67f0a6d2c6e03388ad07b60b0c3aa952b0c72111c45fcc7d18ea227e34d8c3289170194033848b01da3a12245c06500ce0884b4c8fa908ce122a365c34f0ad20acc0cd813101da074225cc0392a250196110848b08be118425c80648cdb18e4a958e8c8973013431c952b097114de4d3861c897357a4746406588c2117c1618ed9097231dc1df83c100ca14dc7458e4500ba5414c8540658586509c0328537ad363c5a032ce7f1d16019473a44b988c23b64a94804d00ce0f6c1618443088e0674aa884b9270e03b473f8e911d1639d4317806580ca4e3424985371cfa54cc7474537892a39c225cd529009a12e4302820e89730d3c2b4809330fe02f40e8448b80ce0cc2110c0671d7a0884198c8ad1909088622f84611d8a5a6c73940679ece14dc326833100ce148436f83db05861d643aa875703ea643c25c8f8b0cf2233c469938f107a43ac769848b09c23ae411084491cb21b2c9c4967f05160acc7c784f30a4e3d7433683250bfe4b92245c5210586122a25cc4b90a6f0cc403385210dbe0f6c1618f831ece3f1c26e848b98ee03cc224433180ce148436f83db05861d643aa80f308920cc47c18e6500ba122c32195291d861c6c58d818509be0ad40d485371eca3f2411b83011ea1122e36f83311f0603cc033852107b61124161961d1f8d0cc632680f300ce0b0c1988e5904763d2436786d91f0e3e14b7288cf271e4e248758f8f06023b4a198c3310c9a1b7c033852107b603cc22487590eaa122c81384b98db2019c32680f309723f3cb548e66897303cc03385210dbe0f6c22482c30eaa1b3c25c8e6b09ba37cc382d7df1da912e616184b91fa25b94468931f2cd2127c32bce9101c63aa225cc2c32c39122e72a86d91fb6122cb548f6a89170b0c2ba85690c8654a4a958eb7091612e473f43318dbe019c29083db01e6112416185750ad2090c72c94d50db20cc432195292a5639242458e450973137c2338de88663396429083db08926522110c043069e15a40c79387036703bc0e840678586195c45f8e991fae06cc7c08f631f7e019c12182391cc651847a740679ec63efc72086230c9a0f6c3ac874d0ade1d5c2b9945311a2233c46a931f25b64e3c3e19941113e3b04731870500ce508411093b51dae0b2c27996a283673f5c74c88bf0cae0b0c3aa8757066210fc37084b9268606cc7ea8f6e8367188c32687550eae514c64f8c9d11a2233c46a931f271e38f47ee81b31f214d0e3aa87571cde3f5664f8c9d1c7b1e4c2618c9689731b84198843f1d323f5c311864d117e1b7c16187552f2a1b647ed875f0ce6234425c931f1c2238f472c846701e2391271ecfd7117e090c7ae966901e239fa521c499108d1d8e9ed8fd4836701743e183ad0e9a654c44f80331c7a65140d943319fae3a6432b84ab05861d343aa87572686177c6fb8dfd1bf61e44311864d075a15fc2d085c7116e22e448588ff0efe1dec198833f0ec61a14b7288cf0932211c3748a430f4d4d0e16187550eae37f46fd8dbb0f2a3cb298dd31b0b913f5e36f8f129dbf03cc7324ead88ce321274ccf671e3d227e326803326a6654cb3f83c7099a16942288583113d266602e802f0306022a336d2db0eb61d643ab899918fe187433686651e923e1c35a954298a715d42b785690ae61b6474c48bf8cae1b7c16193f5117e3f1c7eb864d321e3ab47ab8c53119e19dc11d80f31cd5314e7568f5700ce19343ac875725b64e3c1ef84f30e8217ac33282cb1fa2503c24f823b1d52039c73548bf8cae3c9c36f82c318a622fc76c8ec2917f3e0c7568f5100ce196c3ab84e52946216c96d938f117e4ed433284f31f8a17ac16582230d6a388a629cead27ea0b0c326990f18a63d2476c992f1d693ab63ac87570cda0bdc3a14c53a7ea643c32682c30eae3b6475693b509e617ac1658c53281e08ec76f941110c6650276fc0f31c913ab6c87864d2805314ec87864d0586) (q (ReplayFast.packedGroup 6 0xb0c01e803906be218c16183c307d6137432b43eb9ec61b2c760435f80de10bca1780ed1ce5000e04783b500ce12ac45682c30eb61d640fa8e651cd2396431086670756117c30e86431cd60fac722835f21d22344467931f11c623ac83d991529460f0c0018e631c9223642fb86471ca64f4c14582b30e0e395411c85f28c8f199ca14807b05964cbc279850d0e5e39b21afc35f1cc90fae31093f3263e2344339835f8c9e394c116c07b1201023e03382c3011e399472c8649045a39142fe93f2845b019c07184971c8d023e03395470bfe0fac04780e7092e3a72047c2c32a8e190c0478649085e08b4161806706be191c98f93f30caf03b47484647917e64521afc06708be192431082c31f7a0d7c1e185fda63e08b21afc45f07561924310868505865b94468931f11b2000c83d422d91a243a2047c043041e01bc2ff864329023f1c0338f8308be12ac4568fb7011b1374701406780ca019c046808f1dbe06d41af408f811a019c116806505861d6c3ac875503ea023c7ba8f99075618ac31c85fd29f64fd475d8f9f2946139442d86470c3a29f43af86db1f45191e323865d0cbe198c7ce8fa11e961a1437381ef0f4d17f6032835706b63d7c2fe865f0cc63e847a58305046e620a2fec1f50eb21d6c31c88d30c39023e04681b51e250236033808f2b6e023c033808d0bfa195c3678e688caf10aca3b8f1a8bfb01941afc0f31cb902360478067011a01943678f9c811b023c033822d058602349fa86cf1fa200cc1d586210eaa1d5c1af8f5503de193c11d805b1c9a5aa446888cf1f764c7c96d8427327a5a7ca288c7d18fe3f4c349977486bf50a416582f71fa6192c37386732d52233c7dd88eb084e1cbc27988fa811b023c033822d0c420d7c36784270ce20b0c1ab835b1ed2090c04693272cca0c0c76d8f5518ba0b543a5435f811e019c3678f6904860ed41af408d8cde19ac7aa808d1fa50d7e7dd82c30eb61d640fa835f0c8654a430e8ec70c8e4daa1afcfbb32863f42047c067107626440798649045a0b0c3aa85fd0e0a4c7c37f808f0a42109c779824318fa0d7c019889f2d3d023e116862100ca0b0c0fa8809048619dc46788d525b61f0c32b8f8b0c8640c4c9b808f1e91195e31082c3006612e4b4f86571f7a190c6294657858600cc121818910b259d477080570cae07d432195290f6120267ae8f631ed62164a948eb68dff019c11689911076192407985fd0e0a4c7c16186ff10123d74b708f6290131d541218c9d0dfa4c7c3af86e110111bfe033822d132220ec32480f30bfa1c1498f86850c420b0c3aa8521084e3bcc121835f18fa26544cb86ff31f51c163248621058651c22fec22d0c420b0ca388e59045a188434882c3263e238c25c8e452a564f4c32185fd051639ac26e87050bdd20ee4c880f30c9208b431082c313362344467931f25b64fd441d89a51cb239ac25c94a31c8a641c72449a5a7ea4c7c116862105862694a808f491eae12e4a518e7d320e3ad24d2c22d263e4fd4324862105862c6c63b81ef0476016ca2882cb134931de7a48e9b0972038c73e4b1b8c423e2c75484b901c63a424d2c6490d0a5edc98f862116361b9c4d288c696373e3c75584b901c63a4a4cdc22d0c4264b24c8c0651e0522fe98f9910907715bc2b9866f285201ec98e82f7267a4cbc21385188bfb398c21385fc8f6340c475a4653a72e4c2441d422d8db23c5a033cf7b00ca3e540da8fa70c4a22b4161834f06b607d40338e85064a3ea425c931f11a208b47d886432a52598caaa90312fc23d347268e60845b3dec3aa84671c223dec31284b9263e2344b728fab0ebe1b347da406780ca3e540da8fa71ef60b0c02493d3041e0a2c3218fb1045a0acc0338ebc845b01947ca81b51f4e012410786431f6217fcb4d8fa91ef618941d588ad05861d546f4822d193a1d643ab865332763eca329d6e30dce192c46785f38be630d44c886930f4d17ce34a869b13361e9a116cfb11ef61d547d284dd190230dc34d8c9080cf1894a5187b1263e17cca38406580ce019411688bf0ca63e9c3128b1b1f6231dc74293d31bd20acc75e9941263e2344326992c9bd33d8412180ed1cc131de03388ad045a22fc3298fa7064a3ea432682c30c4a30ce43184b89637190c107966300863d841218e608ca7019c45683250c7222fc1168067115a0b0c3ad875903ea3ea43648fab0ca61a14469861d0cbe198c7d98f4d16365c5c7424b1b83de18ac1d6875708ce12e442d938f0f4e4ed43908e1291a70054a6848bf8cda1b2411688bf08be118403388ad064a3a3407184951d4922fe45f866d00ca1d6c3ab866911a6125458d80e31cfa08ec0738e4496373a6c738823b01da391a469ce8b01c6125475148bf8cda019403388ad07b60b0c3ad87550eae125445f86cd0cd2234c7e18fcb1d462c6c9fa80e71f8e111c3af8dee96373d447b2823701ce3992469c22d05861c92334c6690d7522fe033883d915a0c92392c64d241519b62498f1a891703b4746422d80ce3dec336822d0d923e0a192c75b0eaa6272116c0671ef6019424984951f0e3a74a998f490476039c72c42218d763e1a032c065045a3a04b4d82211f0908b6032822d1d7254a47c5804d00ce3dec45687552bd23e142328c870ebe3e44366866c845b019c03288ad0eb61d54116989d1f09) (ReplayFast.packedGroup 6 0x1d040b591e32cf2451a42dca5112e61254249957c9077137432584c90cce20ea41ec58f2ca920ee32b85d70dba5c3c523466d876a0ecc36e84428ccf13241da8f2d1e063c1c366866c8c9706dc4af45d7876a0ecc2eb44dd876a0ecc26e86670baf192c41d85d71e163bfc1f985de90770ed478183f707e6218c78945d79076192c1db83b90bae20f42ea85db0aed20f61da885b10c608822ebc3b70772175c2ee85769077192c1da91b310760fd42ef91ca8c97192c1da83b31df6468c8c98ef707f6195c8cb46678cce0ecc1da919309ba20f44319199080a400c07991948ccf137441e88630cce0fdc1fc900b01e646da333c4dd076a20f443191a9081a2a4c2e788b90cce29da431c6dd0dbe470242dc40707e6469a41ec4dd107a1b7441d483d876a0ecc41e919307fa466241ec3f3081246a241dc3b50766468c1f991b28f63044c88a45fd8bfa0ed41d987b090131044bd047b18e9640fc1fd90408e97101c1fa904a8bfb103c2fe4693a5fe1a9a29bc1f103e61f2226ec74b152614dc26e85df8bbe3c1478386572381137629b8a47098a46d43d881bf004e005452383b5076613142228099025e1a4c29b801d09ba24b42f193bb222616c40bd816b22791ec634985370f62137453b47b1a36a17748e547a7813211123a5c5370b1a4b0c3a58a5f148e0ecc45c87e311fe5ae4b4b80ab0d2212ec243474b8d261d2c45c87e311fe5ae423396968e9714dc2c692c28d2714dc1d99195098e291a325c64b0c8e0ecc2eb85dd1df63bdc979464b8766465229bca470c9614da32bc5db0baa4bca29bca770a6e195c349852106ee16345498a870a82133449a97a702261bfe3f2889309d11a4e29d8a928caf12bc34984ab0dfd192e52385370c9612ac3a5865714de16343d388b90dff23fcb4b83b30fc61bfcb5c47a78a421b6a32bc4ab0cae295a3a5c64b148e199c349c8b90d2614dc290858d15261b6e2cf85ca8d2712ac32b8a5e8a6f1a4c25585e909560ed41d9844508861a4c04c86db109e0ddc3cf85368e5f0e241d145378c36184c3028617154a14dc49a8a3107120c8c1d146938d262a4a32bc58f0cad1c16232919a8db712ac1d986da8d2712ac1d9859f0d2622e436dc7e311fe1b6cb5c96970dff02ac348848714bd1a4e37f858d0b9612ac1da83b3088a2a1c29586928dff16342e584ab07660ed4222875d0c0a185c36586570ac659843898a77076614c449a818f06491b6e1bb87e311fe5ddcb5c46cb895e297a349c0991269192e230845f0c95199e3f188ff2f461394971465d8eae16cc97945df8bbe3cac2ef85d30bb23cb49794657876e0eccb2a84850d2202ac325d74f2d2d137626e84df2e81191e1d991a28bfb0ed41d98415080649b2178d3f30812218a175c2f105d517de08a811116a517ce62a8b4d02262b0227bc06d2859022602b84170111122e02e80311e310fae31584b8844308848e191b507fa469a1e4d13f227a17148a343c3a1b643642e290e486630cc489d84fb23610cc627c84f722890c96192910f09ba446a192c4e109be467a161c0f72725088611091b708024692110c41307f646a20dac97d01b22792047c03f0791019e8758ed080cb0ddc97b9696807b1cac64f4039892a124c7534003adbe2644a2d8039132206d4001807f00ce0b0c01e8f831ea200cc315845f03de016c1e3885b10ca1f1404482371eca4fd47e398271f8a023c32a8064811f3a8c24b8fc480cb3e0c31583ab095601d4c138fc50d0a1e9c3738fc90cd664f4ca6403d8072000c03382c30eb61d5c01e8f490476393446792db00ca1194740952b01c617fc74e95010441019603384ab066100f603380391322000c25588ad0586117cca5931f11a2393403282431e8e4fd4874864b0c923d647aa993d0079019616180030072019c9bd994a807326440da83b500060b0c3ad875903ea17dc7c28fc3006600e47e686670c3a190c7e780651ea6193c11d805b2a8101962fb8991007208b47e640398bee264401c945b1ea500e62fb806700723e142308e8d132206d47e1800300660b0c11d94e701c63a9201cc067095622b41f58991036a019c25588ad0072000c019807f132206d403384ab00ca11349c5931f11a218944c88067095622b41618325327a4764325867280cb26440da800300ce12ac45682c318ea0c947e1823b266e3d4a001c00300ca06d4aa48e5c800701940018f02811b125c74f400380ce12ac4568003011a023c1928e66811f17dc24583c30be6023c2fb8fb903ea1d643ad83b51f9a199c30e86431f9e137403384ab115a118470145f780ce12ac41e45f3876a1d6c3ac81f51f0a3e1c31f86670c390f0e03384ab115a0f0c1f5c3251f090f0e161864900ce189433988d1263e4fcc25588ad064a3a3407084971d49023e0218067095622b4161835706b610bca3983c3011e4fbca1484611d9e365c77782df1e4d023e78b969b1cf502360018067095622b401cc3251f85000e04780031e263bec033806f008612ac456835706b607d422f8039285240c432183c312023f440468fba878701bc217947301364fbc0d0830686bf17f4c8a40399e36019c22f862100723bba01ecf570eaa3d3c26e8e050d9a1d7c7ad403980ce12ac456864f007208e4642403983ea1d643ad83b50cce18743218067058600e4431938a8073))))) (q (q (q (ReplayFast.packedGroup 6 0x42f2753c99d13521a6c4c94ea589ae3a42751c4d71d3b184c30686ba91eb1e5c47a4def8a421e9c6f74e99ae0e6302749c5630a3d2d362988b4c9d2328c43cb8aa49d1b412474690549d1f2a943c98a9e934f118422f908a8cbb0edc1d989a6869b164432e834d2641288e1c397d4936b0c3ca78494d929a26d43538a229d1b0fdc837465d8b221972745d195316a46e24c5d62f2c5924fe4c5893e931f16842d1898e934f165c4d34e8186d20e9273fc36b0aa539d6c6092cb281539c62958552951704fc5454b53b1ca5fe24abc5810af6255a4c5c4dd1315299620290408fb75e9c08987da917f21d445e476987ba1282343c52b0fda630230dc7992ecd135e30d8027003a135c45f879b0d0e1da4b6e85990b6e29940b589852dba16645328b529cdf21c42374b539bde16fc2a3913f150e04fc49a4a65a5d660c245fc4d71382297c53288be93db0fc44f648bf895e167c5188b530b9a22e447f88be93db15342fe48bf953e572c4e5486188e60e8a42dc4af0b99135e45f8e6f12be216c3cd83b50766135c8d991a3148e0fcc43048bf9cde257c51883690b022d4c3c883b70766135c52385fd0a4222fc4f689850b4639043f792c90fc622dc0e385c9015658ec36549edad7e251e9708946917f28c41b488bf16a5135e51883690b0206bc26b8e75117f166c2db85bb150e26142c081af076a00741db83b3004627b406f8e4101b21fbc96487f721ae3a5c3f188b7038e02acb1d86cb14be172422884f50ac1135e00e83b30046158c2ca86cb14be29dc4f6859f117e261406f8e4101b24b243fb90d51d2e22dc26b96bc917f0ed41dc88bf2d7e4b84c1b4e6f946239bc4af858106d224d473f8e750b2a167c3658e7114ed39fe49a85bf004e00742db85bb1bde05ac5438985027e39ee2a3913e9ceb1d5c00e802325e627b40dc80df2d1a2612737ce6f146139c629885c926325e9a737cb5310b539064c2937d13d938fe3f6937c9c7b1aa4ae64a658afe15f45324e058b924c64b2f47ed8fda17226f7c9350a562a1a6f4c3b50b720554b2798a89b2f5b7436b877294fb0e141cf49a5898216544d24a6faff2565c275492d925a492481a48c5a60a242419d88c494af093c51fc0d92bc127061db83b30b2e13044d3c0c709092566192911492a30df40e949478c1a185c3a3874312870e6cb20492f8b2e5822496d02f080a1044922492986d656aa48fc37125ee56e245fc5b930c1218e04c81ac8ed31d540db859925e5191e97c81c48bdf0dacbb744e38b3e12bc45941b38366138c2c885950bde1da432384e514de28fc52b84b310c30ed48d9886307ee47523b4c027002a04bc88f45ef89c6009c00a812f0ed2447c0d985950b22148445f89290bde12ac2e788b90fc61a9c4308113123d218649485210956173c45c87e30d4e27022f7c1b30b2224a42ca88bf07e21d741d984af0b9e4a0445c84e529461f8c49688612cbe239c2f7492994de044c49748bf94ae044c49447698366138c2ca8591004e005409785790766255c48e895912a21da43b68691223e139445f84af250122fe29084ab0b9e22e443895a28ed31654302801500464d543b4837b1286032c4a38115224644d412c908089c70ecc8d18027002a04bc45f84e312ad22fe0138015025e137453e84e389ca447a0d9c1b31e564bca0d9c35b069e000c6cb81b309c6269c0018f4507663e4445f8eca934f000c7a2819f1ede0a6c50344e3858e067c16041b39b2e0ecc7c88003069e0d6c013801514ee139476581330582138c0d985470eae185c30687411fba000c7a283b51f462a94543872b09fe285c77182f5134e3d6c11993cf1cdd138e53b83b31f22138c6cb8521036614ec5498757154a16843aa8a9f14620dac1c485528367009c00a83b31f221394765812f148e0ed47d183b31f220d3c1f9992703663ed26cbc3b31f225a247e04c9182b6145a63ed013046645fa63bc6cf270531d6bc798f098bb1a6caad4c5591fe56e2629c5a132192d4e3cc8a9e969b044cc734b1ba6d2171a26bc4d70b911e9e1da83b3098e1e9a560c7eb2d7929461c396d893ff2a943ca8a9e934b0edc1d996229337234c26185e90f221e843258a9e92e716443aa83b7077225ca42dc85b153d26560db85930cb9253e2c88593149a13744a74973837225ca4bec331227d23662d8851691a7291c2fec5fd11b20ed4469897d07ea10342039292932316d42c985e492fb0ed41d9897d24e2104c936497d88020fec93c45e18b2216c42f049738b6a15da2fec0f30bf923662fe83b50766234c46c926f253a03cc204929091b303cc46c927707ee4aa246cc3fd07e64a0a469c3f10c1a1814341489fa8b213a22fec89f07660ed445686df0bf922b6c5184030832103c938489f915a227c549852f14ed21961fa8401208917f62fe8864917f139414f89fe915b0ecc45688bf08060fd42fe84010dbe411245fc8ad0bfa22fc1da83b30832103c36f9270917f0ed41d988ad0bfa40fc20686df209d22b62648864913f0ed41d998a520ca1b7c432c3b507662194821904d07e6415a432c3b5076621941ff840b24dd21961da83b324ee0fe4948485b89ba257a41dc49323b9192e26e864b0b26257a325c4c9107617a48e083b52366199c26e85d70c961834013801d076e185c1dc865d0aee16c42da885b0a82) (ReplayFast.packedGroup 6 0x17f6a32830c8bef1b7479645f398fe310430b8bcc85a70b4c6ab410791a254c2081c103020e0d1c0e745d7863e39d20e1c1130385097e0ff825e817f005405f987a89af00540619370877344dc800817722190ed65638c5b063e31ba100c5f70be50076588801c804f00449f440239c261e5c6e2401d9b9a37542938b12802b005454984d7004e234c10080230c1a1c7c2eb85fd14622a941c4801515261e5c00e83b5077229dc2bd901902723a4c975420194622a9400a8a930f2e08044c789570b9622dc9648e40804728c45528389002a2a4c3cb80232d85185eaba92c726f918362eb802714622a9400a8a930f2e291c53b8a070af612c4302c365320517f60138015148e150c2fe402794622a9400a8a930f2e131c3d38def004e175cb1980cd0cd9175e100898489334b041d9c1b3021652fa1a6c4ff234d008e00a8a93311227044ab40158ef628c400a83b3004629dc52385d70f2220ec365895f13fe269406589cb14be0ef405b9084840300744a3834d15263a945528201069a00746f4895f1526255c51883891d561b6c46188571d010d360dc8a31003a16d44b9834d0e4a199c97942018c962a4c7528605003a192c54989471bd20ed41008eab234d080600e89471bd22a1c3258a930c0a29dc00e89471bd22a34100857b0a4613348e28f0d1e121264a5b46058c9600744a38de90a860074302960f033a0df42cc9615076a0eccc1896dd0ee61b54c334605803a192c4a38de915263a3c00e860d0c0a185c3a087a30e26478c8f0899d153e09fc193958e8c9720ec3bd864b12e6175c52647a7803a14fc3d346cb9336007429e82010d951dee3bd801c90e7224c439483b8f220074b0c89950b261c94c18962a8ef715044cd472f8b4e1d44266857b0b8e22dc485889b0efe1dec280833f14851b2e2d98ecc8cdb080472b465da37629a48d2465787121684309c57f1cfd177e2c096c908e606ca2e7d1eb117113761b2831f07450ede1b593d0845716cc3c34027b112255c25d865c803b009c523801d13d906ce1b4872e803b009c4cd84c903661e443d083b7003a08ac4d48656876f192c526422b876a0ecc4cf41b38d9608ac4cd8027036616c42a441b38992005401185e70366163c2c980cb01e908ae013801d803a005404d41b38402007401185e70b221c949c180de804f08043098605076e0ecc0d985cf1336131429d8441004e1e4437180ed01ce08ac99596110d5508ae392897313a619b2013c1b30b9e266c220853b098a0804013801d002a0ecc01184dd0dc603b407395e90456424433e85df23aa47748d18eeb22fd13762628201133614ec3d084dd0cae039c50b46cb933620ec2ef466d804e00740b589352279173e49d8a931d4a06cc26384d70f46269472f866d0a421b2c2e788b911861f8c42b83b30dae03b44b0894d1d160e24bea89ba8d972a4c49d84d70f462694365466d898e19b272fca9309ae1e8c076930692772a4c263893a836706cc5498ea5076a0ecc26384470dba3a420d9c4c503663b2c3068617133614ecb088741004e00744b9816b076a0ecc2238e5f133a4d7c1844e5f84020ed472f4a8b892646fa0d9c3b5076613142238201133614ec30286170e261b7454585e70b2606cc3928ecd8f1a1e1c1cc9836951716cc3928e90927f15a42b785e689bb009c00e81b9036e05ac26e864b127e2a2c7664ecb876a0ecc26384470dba0cbc19684c707660ed4223820112762a4c7488ec30e4a16cc763c3990f193b0e2c8837b0da64c82748c83b238124ee26b8201076a3a448ee91b30926470248ed17d23b609a487144dd923a137449d48d38a42234a75ec7932b953ad61b997a6926b24d44c2813f150d3ab6bb88233048248f263ecc7d22d93aae53b8523150d3a9e846916704b2475a751d08722ba09648d5494784025bf42dd8946951b16842ce8a8c953f2a7c503870314ed395e4e98e57237629a624f90d893a7080472b8493092a438241dc201076a20ec8d9496192c229a435389d29d3b0ff420b903e9cbf46fc8d88e5b8926476a72bc201076a469486b84972359285e50b8039272928f624f8ea0942f08041da8f9d011a3e524d4c3b507663dcc72f8e5b1cad267ea1d8f951cba102c7ba499d942e2a943958a8693271e442f3494fa5fa572a100c2011d462a4c4ca8e9c9283161426681152bed20f61cb81e484033a8c5498201097a1b0c41e472593fe28c2233d44725e108061008e9c869b266c2a0859113fe175c4a742018402119a0d9c1b323c108067518a930f3e181400e80150766008c36186c912020d3410780cb0e4a3a9c100846508be42cc8508235212d080600a8605041e007448086c91d462a4c264899b076a0ecc4dd820123fe28f429d844701ce19f2100cea3076a0ecc1008259132608d485089412145264e75183b5076642cc85c894187e6217a392c0150046032c302820f1d462a4c3cf834d1282264c8e683b5076608d4915922f214e0fcc3924993876a0ecc8ff921324064824392909c9283005401180cb0c0a083c1da83b3133a25044cf89a91326579c05b90c7216a4274a6790ba88cf3a8c54984c90c0a007400a80232c221b0c3648901041e032c8af846724664ab485f8235133a250405b899288cf0054302820f22be0ecc7538ea904b226ec2339229046a49e2754d0a5046a)) (q (ReplayFast.packedGroup 6 0x533c9e3828b0e9a234498f871b0c763ee483d86e11f49019e14d808d08c600e479685690be6189c0338f5d1eea08fc32693c711a2233c46a934b271e1f0c9b690eb2ce63ae476994271cb1019e31384b91ebe193403382411caa19cc32688d1119e4c7c9c7885921d63adca138ed080cf193431382e9278e521472a88d1119e3adc333938f00cd12e631387590ade1d5c2b9823f262212e436a82e91f3e1ac401f86270eb21d5498f934b040e0a2c38d863b1f3641ec3708f948dab1d5472e8e6b299e0a2c38b44b989723c0a358c8d12cf623c47d044b9847e1ed498886270c9a533c9e3828b11a2233c98f938f21d61ac407684b88d63199c76744b98eb21d547648e730e3612e431d8ec48ccf03fc0c7804128d917ce0018ee88ad34cdc046429b811a118c14d803908c602342f980030cce3cec11f93370ce23e5c326992911da15a49a588d1325515a67cb86713252000c79d85750ade15a42b9820501da3a1a333c5f3000610642008413266e3ce472e8f95047e59dc7cd86cf1f3a1924c9588d1269608140768e828be74cdcc9242d1a69e4db214dd3373239023623180391e5a000c1a7835b0f4e17cc4a3808d05a2199c14d894d1ca2398c735840d1cb21904a7e86d511960afc7248e670d6239124a6c0030aea0d3c2b7856906b615cc20c84111e763ef47c0864129fa1b5446582bf1d823ee474386b18532096461746679ec6106472a42d19ca610647a7429b80060d6c1a786fd05821e9c1ab86671ca2398c14d84010d623974a1c83031c960b44627466780060d6c1a786fd05821e9c20c84051e763e5c018874d29e6199c3fc943925b6508476b494788c600e449dc7a718f517ce79686e108c63c3c01c84630f4e15bc1ab875701ce4b342f947a7800624ec3d38f329277000c11f82391e5d24d642b892986225fd2477d5590a2d1e9e11f82351e8d1d367b1829b1f791c96779829b1e3d199e1ad8357060a3d8c7a786671f7d1ac673680031ca239541ab835b1ca60c14333c2312cd9192e0c488ee8bfb000c2fe8f331e820a7475945fda73e0a6c14f8eb68bef01b4a1742dda9fa190415f8714852b481c42e950e84a3016c7884107883231ea01ccf2d0dc23cb400184630072189c3108928807317dc79680390d9a0a54231864b0bfa199c02d82cb0006041ca9888d1119e23549a5938f0f860b741288f4285bb016c00187572f6e17ac27993b51e72094601882072692022a083c4631e5a00e436682950bee192c2fe8667020e0b7435884631e5a00e436682950bee192c2fe86670c9e07bc9a58251118d0b7679680390d9a0a5423185f70c9617f433382dd0c9e0c3c3aa8757149e292c33c8a1d119e0dac1d092db109a5124391c90b2ae91ac601c829508c617dc32587230bf9094679680390d9a0a5423185f70c9617f4333875718fe193c001874d0cf2233c46a92db0f86512435882511f563cfc7218031040e22d4044836d2a75199e165864b00063cbc7aa81ed0c4e199c32494af000e01744688f4b2f6e3d6439188c70d0a1e9a391c7570e4637f2325c0030476090479745fd8bee118c14a8f2d00721b34001864b1e7e3d54327805b0bf9192e2fb8463052a3cb400186490e4a016ca28864b25b6233c72689298dae3cf2392c4630c9217dc14a80391e5a000c7978f4d006252bc46888d526961f0c04487251cfa08143d3c6d71ea51c9601c80e31d35199e0018f2f00621924a8d464b8c9217f6a2892db119e52ba2fbc5f708c60a5479680390d9a000c7298e691ca2193c3138235295e23449a580611c8e038c0018e511c8a081436b8e668bef118c14a8039000615bc1ab875701ce3bbc77492cd046a17ca030c26900c24eda231c5f71e250a562fb8f13007217dc14a8f4d0cce192c20b8409327a394c7a487790bf90a5679686cd0006193c14a915f1f56189c11a86d70cea3ea446888cf26964b6c1028e8501da3984a8080e31d410a561fe8f2d0bee1b3400185750ade15a42b9874908c60a54c9e87251f3a3cdc07382351d3e09a462442959e5a1d242318409082e0ff414a8f8f1cda3e843bc87a688c715bc2b485e2852b3cb43ab87550dae102420b830f000615d42b482950dfa1de42418f851e6a08d46378c9f193a32141c4846312511de63ac87550c821c4a14acf2d0bee00e436b86cd061e19b42fe82951cd517f61ab835b03421e9c19685fd0d950a56373864f03de000c3a687550eae39a47288e3b1cce08d4342992b11a2233c9a588c725b600140038aa3145e2a7445a8207043e1de41b583a1052a20eec07884e8f4f000c1a7835b00de0684a1693b28cdb000c31386231e810236c9f841708323e9201ccf2d0d9a17dc99b80391f4e3f142498f9880733cb42fb93370cda000c01c915f1f2a3eac04682411cc2039c51e408d8eae023201ccf2d0bee4cdc336803910761e9a469c0031e7e0904734483b8006124c79f951d1cd11e9e00185750ade15a43ab85731cba3cdc7ce8241011b31fc35a8c408073039c01c808d1f391deec2a884e8cdb19b499b86cbb23e3192336c6d7266e19b439280ed008a1b2a392c35d1f4e39941ff8f988d9715d42b4848901ea0f5403685ff282919b62ba856f06ae15a407180730912505411385ff05ea0f540f2800f01bd199e7a88f4b07fa3d32325cf4d08263d3a306c64d295d) (q (ReplayFast.packedGroup 6 0x25b61c0964112d9259e29e85b10f225b3c4b38a5b2db2271a432cc2f134a1e446f48a7314062a844329381142526964e68a9a8437086c08789a512b5273653998031405269654d896703f626946f48aa1140657d4509827906224c3c53949a58b1a30bcb79421b9536256c0fa821b05022a82087c95b021e2a6c140c9c700260084aeb8a5b0502032c05b96ea92cf0e1c1c1838512ce560c4ea49239246246cba0499b923644a248cc79f2d7d1d0626689568c8f1aec371421b8f2a1634c46821b0dfa213c4d282c4868712fc5884305939a5b6453041eb8b6a0792087c95b06d2183c0f586190e82375455083891bd2246454d8a830b4e0c14087893114ee266c0d9806514fe2134314890b0f0256f434287270e425bea087c5a71536163448c8de907120da40f595831302502c534806514fe191cc61884d0272051431492c9121634140ee96d52be6280c04f87270e421a140874305953607dc0fd830f06120c1409c8347072e5e5c4c08a030686076a6eacdd514260c5c4d14dd5954237a46ea8a832ace284a6eacdd51bd31e5454d4dd5922e215c1c4895b06d20e82261c4c32775373626493ba98cb16cc6324d6b89925092682c1f7064e5e7c1a3979698cb1e7cb674c4f8f2e2a8230dc57f0c3529febdd83a294ef0da4bd597a8927b24f4bd48a7e94130e5c0fb81fb02ce50ca4fdc59531c125b61c3838312d927c6a05884d109e4b243f197a92e5a28324a9c5a10f011e763ce96dc92a314c442c49458afe5bca495ca77151d246e4a2891b125525164a2895313f5249e2cc8950924b249c4f88a09063e2492620c6b501b25792617ca9b1247280c3818a728f6314c43d8491b9246046c48d49538222254a5e6c1f7003600940fd816b2f9a05ba589d5750fd24e42588c58f2b112c16c828ffd22ee08cc8b1498d870e0e244c64af1ab724bb426e4945822604544a24a9f953e2a965529131081644aa552c3f907fe44b254fcff11fde0fcc7f94a938f925a4a4f9c36f3001249e4f983150622249a4f9c923063227ca546d0cf04b2437a543ca2d14ef1e6454d468f8d4229dc3c685630ada4c841a5868e94ef0d1c1a993210ace1a3a537c61d26c122b639c899c90cb0c44bf746618cc251123a5c8ad31a21d2c432903e94d35a540ed4a1d802e003450e4a5f8e9e1614421455f88d6157c2744a4f8b6a1e9a526c3853065291e4b987e0948704fc2959018947b1a6c4dd4a31a5964df250ec5b50cd203740f14a178c6a4c92503c52b0b9527fe06d801493db167442c49d389a6057c28c49cb8e721ccc1ae49c18a563a224ddc36b2b4a0e924d4c79709b925863cb89608c8f0da432381b2934b042c3efc7e32f4506360c687df0745267e96485d0933b16dc3c3499b87120d942c68795300126561c3898fafa6076a4c2c37b0edd25ce964937c92c30e24b6149578b0e255a4afc4c50bd1255e08d8a6e929b04fc9ba4947806208cc02d93ab28a124ee2578e8a91e3193431283f70ce502860508047002923b696688d3868e074242ec1770be5023e31985f310ba023a465c075267d21662bd85ca8f6b13342ce85028f4f163c25f85e68ef3168c8f285c88573012415c94d88ee71d1c80b87408eb7012c24083d90e9b19043b946898d12029422c4725a6c20ca200ac015259d1b5600a98aa8d970054c4246b1802a5d42351c01525f519ee00a8b048cdb0054b984163802a058a334c015290d187600a96f88bfb0054b2c4573802a594a2b7c0150d4512e600a965088c7005433d43e5802a519a09bc015026d0d7600a861c80530054014435b88165ee2189c64f00b6189c11e8031062651441a7808b062a5304a98434f8c4e235a189c64f0c4e08f49d3430780b654fc12842d380de51fa168c1930a1e10842a442c1a89654b2033c193296900e618382d100ce118c01c8f2d00060d3c1ab835b0dc23bbc7748ef306263c1c20b84091c9e3bec9cc947305821c9418282d31e4d0c1e01c846312760b4699b82d1110e039c18342d1807212e41ae8f2d08c6019c99b856f00060d6c1a782bf0bfa34143ab8d6b07ca651403b82d112021ad446943e580060d6c1a782bf03463b3c5788e4f02ee3ac2168c00307ca3d7c79c8f9f1f423aec16896e287cb19b400193c711a24d2c1f28e511caa4db472443e58d6a0f94a918f688adf000c1ad834f057e4cdc33887590eaa1b8438a87790add12e61ae8f2d0072118c03393370ce2000c3ac834f0eaa0d6c2fb84b9058253f437087130adf18ec9ea80031e063ba47278efb1e0e3c5c0188df2897300e4231835d09721d5438b93370ce2000c9ea8f031dd23bec39294ce89734cdc25c935901fe3b3c7798e4f02fa2c7225cc00302ea3c0c77496ab1c9d0d76796803908c6019c99b867109721b841ae44b986ae0d6c036866728ca03cc36543e58eb61d5c33443139e060ff4783430787ca3c0a16ec4cd05371614afb408d808a0f4a033c0670072000c3ac834f0eaa0d6c16e829b0eae37f425c808d08c600e40018759069e15bc1ab835b0ae60b046b485fd266e23c428a8df50d620c1c18946b18eae37f403b94271202234c35a8d2c8627366439583131ed9199ea2f8307044d17ce0188059011515a639188fc89730a6c63d40678536023423180391e5a019c7c0933700063cec01f8f63047e189c3ac87551f2e) (ReplayFast.packedGroup 6 0xff48d8405181e6438c0378d96805f01f48e9911d239237a4808841911be46c4246918f045a00bc8b580512a06516c8ef917d0c4608eca1f402f80fa474c46f91b1045a47246f49011083244743138241005e50fc8be402f80fa474c6f490110482189c46f91b1091a463c116911d23921064017931d228a0164285422d8c9e19248be822d23b5123603e91d3239237a4808824311be46c420c911d28b645f42f6848c91bf44748e48de9202201f48e9841911be463c6f9c2430bda266246fc07d23a6193488e91c91bd240440c28419005e37cc8b580512a06477c31184e111be531c11d914531ee45f26f9c1852d5537a68e48d0522d637cc8d8807d23a619346f48627223a38ec8c7940300fa474c326804521d64514a6984371c87039c8df8e41892a438a71dc23f298537ce8e48d0522d601f48e98de9084a31ec11a8defa66e45f26f4c07d23a6104c6eac0f3237d341602294c8958b107c164460d880a18324f8d337236101f64f8807d0dbe46fc8718f1d153712548d8407d93e201f480886c7a1c650dc6ea407d93e201f436f90e3237e125454d407d93e2438c03e914500f2375224fcd050d8e127c8ed407da23a47240c289f100fe04e40d2807f23922a9c8b58de922fa01f41198423158a1b7c20a91be9bd3438c03d8dd58dbe365e8d88d05892a46fa553c07f2e2e1b7c07a49f193e245ac02894d093e327c4a45917c93e3039c8088233154e46c421195350852476c8df80e3211e27c4617c6d323b12a9e55280eb237d2a96073901104660ffc07182510926423c3e091db26961af410291d89543039c8088233006218dc006807100ea45148d8968b239210e41eb4a9ba6a246c2541d68123bd0c1e18380e3211d0c1e0668f211e4a039c808805b082e5a441834a798486404252dc88723b6463c52d8a73885e10fc530ca8b2361296e11f916b2dbe10ae8e48671234210ac079844288570fc421591bf14b645f43278235047245ac8c7950926de47641af91de94b7189444391db0c920bc4529c0ed211d2926050911c9433161c08d84ea942716242288560941b003499f4a0986fa62ca469c1e303c2158c4694a03806650f20b7c011001a05ba4ffc0f705aa05e40a449f188ca18b4102970b32112756b2f931913810b7608d82dc93a7327c64e879518dd27361b4855282f70da4426884f25921f8c2e8817b0389271e35489bd898263ca4b3c2432a41018e031896685c70e2c17147b58a461ed22ebc3650bad070e2c381c28c43090cca943e98c420fa2404c40910112696324992a8d1f1e6c34746898b72274a179c63505e5077e2d781de88ef11dc344499b885651da4c6c38b25cd261e1b69808822f0dcc08b477d84d21df210cc1ef043126061c596ac92f32154b57496d80b654fa199c3332d6106ee0dd951692cf08e49c6495b8b4e4f0249ec1b12af11b561bc86d490a30d94428493786ee57fa498c39325a50aae2dd98728007000c15549258b6e272c3c549238f365d6a48dd3e513fe52a2430c8610b951d0e1c396708e2b5d1c4274713862209e4c0a44d58b3e4de225ec36931dd0c161be85991b2d0b1e36986dd2b990a062d9878c84371354aa941fba1ba434424b81f703ea45ec8b38235239d04b60ca81a10a31043e1b4858b038900960098025043604bc087891b185e181c30c87132235043e4ad828103f6086c087812d0e2a0c3c30380130a760f5c18282c712610c162c68743097a0c1403297fd31850c161c383831302593c50642c783f6086c0878715061e256c53b838707120e0c55089c70e7a284a140c1fb0436043c38a830f127a256a0fdc1fb0c0e043c09686190e26086c0128013025e07d416383470e2a0c3c29d83d70a4216c44ad83690f222194539878d0f1614343678281126e29240898aa50fb50a06432828112b504b610d8305025a1c563038013004a18640fa812f2e5d04b654d83050436043c4ad812d124a30bc48d97410f224e04432412d8c0e004c01286190e2a04b4617899a860b0c3c10d810f12b6259c1828923127b25b449b4305843624c4182871f127a086c08785b10c0e004c012861903f607d40978713058e0d1c4e6496d930e25b249ec9a512b6086c4b3830f06d226341d1884f0fc624f41828967061e269438f895b06d20e8c42692c914ee086c30381f70026009430c81fb03ea04bc3898979058e5f8c1a3977b13e126964ad810f04360c144b3871f061e24c4b27891931a629dc539430592b6086c4de8967134a0e241c38305138d27363cf878a938f260448c8aa0934b0c3c1b483a3109e1f8c4d296d3126126961b483a3109e1f8c426890b0e8631944d2893c937b086c087895b12ce26f44c3c38707120e0c4c38aa7141228624dec937061e25b653b8a788e87294c34989bc860b183c30c830512da1d0a4d2c5ab2b7925b618789670436043c4ad83a7109a213c48587e3127a5b54b278980860b086c08785b1002600940fd81f50e7a1e7c182832a92cf086c087879110ca4e04195810f0f2221942d8821b002600940fd81f5060b0c1409782c7068e1e3436785e890cb37a455043058c0e1864389421b94e6043c10d895b10ca0c9c4b6830f0a7a16c44b395b50609259e4ad810f043621941b48587061e259c193896d0746213c3f181c5318614f40fa8a7f00ca13844e3825922c1)))) (q (q (ReplayFast.packedGroup 6 0x1448b594fb231e018c8d888a722fa4d7c0398aa680c700bc01d91d30c6e013c21183d680a300ec8e980512362108ca7b917d00c62a849a24063a1c600ec8e9806300d31b7c8df4063805e00ec8e98051236253dc8be8233006250348e4841529ce1b248ed40518076474c028823300c5014601d91d300a2018e8be948b093e438a028c02f0076474ca0691c90806013c02891bf29fe10d484791d90c5a096424540518076474c24a8aa521c500ee017803707e201448be945b2362193401d96a723be018c21991c900d245ac12096ab119206240bf88cf231e45149c7807705ea5a140c840698076547a031c069237d00ee028917d28b646c4031803b237d01a6028917d28b646c401dc49521c601cc01d4063806e0fc4017843308fa11ec8e4908f23b2018c8b582412a8a05d40bf80692289018e23c847d006e10cc1e5805122fa01fc017804f00764d3400c8077035623740974051806e01f41e58051005e018c9a6916a80c7018c3e188d50476193c01b83f1295d01f603187c311aa08ec01b83f1005e5a9cc8b91de80c700dc1f8806304a245aa034c0ff009e11f423c88dd270d018e028807d005d014611d803707e200bc8c7831322d607d40348051211e54a48ef862300c6451405080f121c60fc48df8495000246c40c48421239101a6327803707e200bc3e188d528a654a48ef405180b60fc4a87403b805e013c01d824129c245aa01dc03b1202476a01dd45b2362193401b83f1005e013c02891c90076463ca70916b28c645140bf90eb274617ca028c03708662a2a01dc02f03125aac8b586452a565a6484791d9005a64ca01bc02f009e53f48ef86230076014403480372022541c8b5803129e64d2c46895af23b226948ed8107278e46c403d9474820f10642028417239246c434f91be806f0d3c08391c900d2014401d802f29fa477c102802f29fa477ca79803714a508169a588d1119227c2083c0690bee00ba034c02f29fa477c028862322fa541c8b5810700c60c4c8a29011031e01a2083c02f020e541c8b5917d00a200eca7e91df040a40442028031236253cc16887f9228a4b6ca104205a2fa00bc083950722d6013cad791d900a200ec0ce8069228a5084402934b040a294a034c04f07ae181c07f806b00d200a2083d17d005e014401d91c9020e10642008413202246c48df9677133647648ed89a5119e4b6ca10942722890146017918f00a201f48b5405180a2463a034c04f26ce03049c3405180a24044034917d020e10144f84107807631ea034c051202200c401d802f29fa477c311805b00d205d40cf91c908324fc4a98406980a2404401d8069020e4722034c06900a24044017804f1e463c9c9b383d70bfe0ac42028417236246fc23a83ec85630144808805b0c9e00c401d802f29fa55048ef4069805e013c00c935926ce04bc15896b480a300bca16806900a100ee017803b231e01f48b58241046a404427b917c80fb19149a6403b847e0d3a017c07d23a600ec8c7802f048608fc8088d0522d500be18391b10a160f548a2848d0076463c03e91d3223a00bc8ef8967100640448be888723b603cc545402f8a160c1c8d8803b231e00bc03e91d3223a4e648089507080a26643fd916a8a170c1c8d8803b231e00bc03e91d3223a0fc421d8df320210f561ea848d80fa474c313834e87ab0c1c8d8803b231e00bc03e91d3223a259ca329010860f00bc2108307069f541c8b54307860e00ec8c7807d23a64474313936d047e4d2c4688674860f01f410fc21f23a50b0ea2d917c807701f48e9803b043f193411691b0807700ecb6f916a807700bc10f917d069e404403e91d304820b0c84783d51202476c183803b084210cc530430780fa474c017834f2022090488e8307082e1f4c8df934b08fa5a04a7591de8077087c8be802f069e40441ea890123b601f48e982410586423ca0e91d90d0a189c88e803b03da265ca5788d12696231cb4082070dca477c14586410e310f5603e91d304824474017807300f601dc87191b1228a101424a885d237e1f04219934b25be2a0a1a7c04508760684a3442c3843e45f4017911d0586477c9cc901107aa0d3c42e950d228a4334a3143d580fa474c88e8307082e1f4c8df934b0a150b0e10f917d005e01f48e9911d2d021fe43e882c307aa0c1e1f8840523624c74a1488fb283e4512161d11d2d024d2c468807d295e474a10fc3070096423c0f796df22d601f48e98235043e0b0c808805b2a1e0d3e03e834f23a50c1e0f796df22d601f48e98235043e0b0c808805b005e3c847928307211e12348ef864107ae108421991b1237e124c24a896d2a1d123603e91d3046a189c246911c860f5b7c8b5807d23a608d410f8627223a0c1c8ef848d91d25a02183c07d23a600bc32083d907ae11f421091bf23620c1c72042c3a23a00ec017804508764e6407381a128ca026c076899723be438c8a28055211e5a0404f82c2843f5b7c8b5802f00fa474c10f83d5a0220114246421f87e201f48e98235042a00bc02d8405082e46c48df83d5001a012cb35908f0a161fe496d821f01d62472285c02f040a59f48ec43d5ad3a47641ea825907d303c484743d5ad3a476403e91d3046a447401d8215116a1fe43fe92db11b6087c36791db123a0fa4562845b0bfe0f52246c3f10342026c079806f237e) (q (ReplayFast.packedGroup 6 0x162028c0150076000401b8057088e11348088051231e46848e98621228a143c019802f237e0224871808b2a1e05d40c1908f179a2922028c0150076000401b8057088e46848088033005e01dca828015000201448d0802f280a474a02bc001234200bc00a91d30c4a015c8d8864d261600dc8088057236201740178001234200cc034808b02ea00548e982e90c9a00ec22486251e423c94c8d969f0b0619e44678451271e59fc27984cd0b4a222c3db8505027204fc0a085470ba62f4c41e8c6280d300548e980572362193400091a1005e5a0a02bc01523a608b403e803b084e472400a91d3005e00048d08037202200cc32991df0c4a235c01b9011005e00548e980012342015c9fc911d2a1a3b848478175031205fc023918f280e451202cc059265e143c8a24037805e00048d0801523a603cc8df8069002a474c3278649006e45f2034d20114a500be01791d9013a01a4808409d813a45f400a91d31e463c9c1218241231e02e48b54069805e476401d806923b600548e9800114e610aa04ec015013a474a034c01523a601a48be809d847608d4808950922d501a600a91d31e463c9c04e80b9110e45ac1209010805f00ec000801523a601a48be823b202210ac217843f005d01a601d8001234200548e9862500d201448b58241202210ac076843f211e0bc48df40698002468400a91d30c4a01a448091db0c9253840248c33211d027600a91d3231e296c53c4069802a474c7918f27002e003403690110486463ca6f820f0bfe180411481f905d500ee00091a1002a474c3128f231e4e00ec8088069048608ec120918f22fa45ac028809d237e02e48ec867311a24c7c07e40b98c7e57a4106800f001a0abca0a860903f20bac113409d817246c400a91d300a200048d080330c4a0bc4478908f11a2027498f907b23b102e600a91d304760b0a034c0bb0002468401d9011006600548e988d50f8602e4847812f237e0224034412f87d202e600091a10076404401988d50f8602e48d8950d21c60b24337953d22f902e600091a10076404400a91d305d2642c05c91c8817700048d0801523a618949e38679236200548e9864f1bdd027600a809d23a502e6326805d119e23549c787c32cfe3b8427981750a910276120969b22d501de02d805922fa4c748a24051802a087a01dc051007646c2028c0511bdd018614295fc80a300548e980012342193c028916b0086018411c918f26de54248ef91d9007646c403780f3013646fc0d0835f23910186028916b00c254248ec40618002468400a91d30c9e189433b88d1263e0fac5294051802a474c11a806111a20142030c01523a600048d0803f263e01dc00a91d3046a00048d086250d861b648ed91bf1dd6018484780e121c501de8ec907b1ba9014600091a10c4a54c201dc0f31c8500be01d91be802b0054808802f00024684028916b01e61b2407680e70da646fc243891d211e476423082591951014600a95492021005600091a100a21b2400a406382ea0cba00ac063002a463c017917d00b600048d0803300ee08cc8b594fb2a9a447415a818523be504ca51407780c600548c7802f22fa016c00091a100ee45aca7d911d058218bc8ef82b52a9901de017917d23b601dc8df80f1211e4eb403ec0eb21c501de017917d00b600048d08033052a539c034908e80c700bc8be805b00024684019806322d608cc36f91bf052a423c364807680d3038c8714063a39218e4a7291b10dbe46fc3648e5a802b00bc8be805b000246840198f211e4a08dc034916b00c600544028807263e1f0c4359675011647240ba818302fa44748a280ff27d620048d891df276a18bc2d283c726a611442c184d908cd0056017917d046e016c00091a1006653bc034916b0002468400a91b100fa45149f5807923924d1cb7091bf23be553415e911d078a5c5c230908e80fb01a48b5802f22fa08dc00091a129ba19548ed86bd23b20facb8b908e802b00bc8be823700b600048d08033274a00bc8be8237281e0b34aa1886700d245ac9da8c2f0b4a016c00091a1006607bc7908f250c5663ec1e384cd0b06114400a888b0f821edcb3a8504802b11442d2914503ea00048d083ab1e423c9426683bf0b06222c3db85052996447405d804d0f520274069801521c501a6017917d046e016c00091a100663c84792863300c601a43e087bf263e4d2c96d938f29ea5a947c982070b060a3414b807d237e02e421491b12a86503c9da824f059e041e26685a508a251ba05cc00123424b6c01780b90d82476407ec3eb07d102ee26780fd2d7902e68be91db123a53b203ec001234200bc8be805b00660a541ad908f23b21af403bc0e323b6539c8714069805e45f402d80012342018c11b991280c700048d08051881601a201bc88723b500bea4590e30dbe46fca2d8a9a800300bc8e980012022039c363402f8002404401b8437237e00bc01dd1b1092a039c871402f80024044a1b8425006e474a000c03b23a6018c8a28001236201e49a84001805e00ec8e9805122d653ec8c7804f00c64514a71917d046e016c0f7940d239206240fa810b1e423c941d6840300ee438c0508015211e027401680010f56192caa587c10f7e13d43e392db281e0b3c16687ad2a3e116c05c80bb06e6093c1a240778076127c8e94063805e00ec8e9940d2392) (ReplayFast.packedGroup 6 0x2a12231d56b111511261d883ad027e140a220c4ed0aa213c2169c66b05a510fe319840f140510d6bb08435086f1e643cb8e38886b5d846f187931bc910ce1c48751049e0d9c549442ba4d241bc11b923c885310a494683f9254910a6208840524e90fae9eb83b487d3114449e43e5875e0ec442143d58a6256e414d89070ab2225c4a843cb8d6a55c21e3c3c7062a0c646b143c795f20c4458a43c59bea14bc70b421f85d643b40544185830a087a16dc11f05d5041e6bf8e1d0e0638ca047c65b0c6600cc04785f30f821efc98f934b25b64e3ca7a8f93040e503caa1967f0b060db4127827905b6041a1e1c0c706fa1664354973d138e56cc24496390ae258d4210851e86bf17342d085a31855040e0db81030aed0d761c2937886b71a443c895cc869f05bca694307a6c20c1a1a2c2792b910c4e29c88a911e50c1eb7e899d02d9004e009892485ff004c48d40a18026028217dc01314390bd60098a6e85e3004c4e542eb8026135a05fc013017d0ba600986d485a3004c36542cf802662c2166c0130cf50b0e009866c82c7004c0b142c1802619a215ac0130c390ac600985fc855f004c2b94289802615ba116c013097108a60098462841f004c1f241fb8026230209bc013026d07de009835c8053004c01441f5a8321dba0dac399045106262c785e30ada031cad88342825f072c0e683470ac6079207ec6b514ad02ee2c88d6a81131654b5d407d87264b5a03bc5932c0500963cd911e804316d400dc59109924f2a009c9a300261b4c36b812f0026006c01086d70d8601f2010c6d90dae18543038a4f0b6a179c2c886aa8027006c00980212952039c01280518dba5fea010c0770042004c30a860f03ee1aec028923e80ef004c07986df0049014601080130c0e07dc9198497092643dc91780e7004a539436e85e9045a4902010c01300ee033401080f30c2a183c00d94a90d76014203bc01b0026185430781f500ee022407980e721de52a411a86bb220a1b7415a80bb0459022600980250dba1b2407e80bb00fb4e0c1164077802601f401286dd0d9203f49c1807680fb004c30a860f03ea03cc07390ef295208d435d91050dba01dc15a40218026009436486df004201f41198fe9092e41c203ec1f521de125c90c402583ee07d405c402183ee07d4919915f0466416a00dc01b0042037c03e80890db20092044c013011102e6b1280b9247208cc83540b9848208d4814408983ee07d48b2407d8036008406f80130da61b7c36490df00a346e424b91d6804b1b0c0c440138172022405c81f703ea004c3648b04802702e40fb81f5160a1a4401280bb0dbe573405c801300360084028837b2eb6032c07a80df270601f2028c6070c321c64028407d845a01f2028c691004a02ec36f95cd017207dc009801b03ea00843b5876d0ac616541a380cb0f1a03d411680df00a205fa05dc6070c3202ea05cc0250d22181c30c80b90f4202ee2c893210ed60dec38c40b9817602e436686dd01ce03cc0c440bb81da039c079869103ea26ac4f280bb0d923a9c158849722be096484440bb83ee07d486e90d1095e12c424a89df13ba3a8c2128486817302ec07386910c2a183c0fd81b529521aec54b86b5041e02e20fdc02501da039c07986910c1e07d40fd85952b66121c3b8876b068e0dec9cc92cd05a60f0c06c896312d23a8c0ff94b083f703b407380f303f61b8ca4f8289055e24ec4db428983ea12bc25889b7147611047538497078507ee30a860f03ee07d435d86c92952437486884af01b225d205dc02501da4c1c07380f30d2207dc0fa89d91362289c0fd8289143e02ec257915f055e1b247544289944e1654ad9848726421dac1a39399259a25bc06c83c283f726c44ec80ed03ea1b343cd8a370d6a3a9a0c4c1f703ea07ea044c79100f901461448328804b009436e86e10d9a1e440fb81f5011207ea012c18900a20b0401289b114661a6c50f95d700ed0b062648593284a01da0dac0ed01ce07d40da89c305632a3483c4189856202e4364812e81731a440fa921f017203cc07380ed256e4424865825908ca26dc24a848703124a9a158c1f7058203cc07380ed05860ac488190c531ea48da158c0f301ce03b434881f5092e41fc1588465136e124c243818921f90b0e0fa915f092e43d2160c1f703ea31f215ec3792d690ad695a92bd092e441a158d10704b243d2157c1f703ea457c157825920fa430413490a4855f4acc919826921fd0a5e5189356852b4054146c2f9065109469bf92cb257d08b61078a2c843f269c842420f989e2a3a102c31d2db107be05b973f0d4d0646b16898b2562104483141898c1e0b4a0c2ce8b134e1c120bfd787244e47f4119903c825f07dc0fa916d23aa08d48bf40fd83ee07d4920921b046641ca05dc9b1129202dc50f40b983ee07d4921921f046641d204ec3752b961a6cac0408b9d5a5dc48f7823b242d0226073807d83ee07d463e86dd160901de4328a2c80d315fcac395b880bb164c9dd86e1132101662bf87991375015e964890b2fc656a4b6a4051950e24ac513403bab3a58043c340378a764f8a017c2ff05f60d8200ac7510ea61cc2000c01523a600048d0802f082240442048dd4805f00548e9802f0bda005400080370076015c2268447237e46848088033005e474c04490e300ea014402d917d0cde))) (q (ReplayFast.packedGroup 6 0x584cb5a810b153a0de43ca8a05053629d20c4c17d0a421d441d583b1075a0ebc4ae81af031214f453a8a850b0e169c44588930f6e13a427385030a02042c08d86fd02721c7c3958a05142a09fc19398c6831305f429084b882fb043c52e84bf0b1e4eec4c185af03620e243a8817d148a0ec41d785e30bd216c43c89595153a0dac189818912ba163442384750fc2213409c83b303890c4e5428933062617f20c4c0c9031114960a396f126e6140a27dc04b27ed122e23a83e589f65b521e5c3472045043e08783e52b410c4e542852d1265043e08785b507ca0c4c54083cb14f61e542c4848b0b2625540d789e30a171d441d883af0a15122e1f28dcc879716442f24313821e0f946e6848b0b06159408783cb0b6a4b841f2845b02fa2a8c18986188a2f0eac1d895b90e064e72245c3cb0972043c1f2805c8797043c53a817d154629141e5817d09150f2e1c483af0a4a27ac0109645153a03343ca84ad07950c4e17d93e102aa51ec28b410f9546183c53a83e502fa16fc2c1810f0b26260c2d7848b099256540ba96030a4a0c4c52545258a4a2a12245ca450a6624ca087c3e5099256542f48791130625740d7858307121d441f283b1075e16bc29c884708ea122c30387e1027224cc1879483021d183e53a858315461d441f283ab07620ebc4c181b10b5e211c3f0888f11fa13a408586150b26183c54e87952b725b9c50245e58f421792307c1b102fa0eac1d883af0f420df4b6e86fd2c6e139c7bf888f0b5a211a2b9c75f09cd0f963078aa30176587c4ae86250b6615cc22d817d07560eb41f292e11232188cb8683d123250f962c5879f0ae6148454e89830e9e06bc1d883ad070e2a142d483e508ea22740a38501142a1c7cb6846278e3e1402312c17d0ae61522311d3df123118761f295268ae7183c2b98aa32c3e25722b9c53d0a4215ca30cca75150a169c3ba875102fa0eac1d883ad075e17ac50a872b0a022274448884309d206bc7c6810b12ba5494878460f8c1e187430c456f8eea0b2c2b7461d8eea14f44c185b525c217ac0008a850e56285230cc61d0eba183c30c461d953a05f42a4861d0c1e0e24290858914ea0eac1d889830ae624cc4ae8af10b262814b73964f0216285427488770bdd1886a6d84e88c3b183c3ca86199306008454e460f8ea216bc30787910f2a29d40d8852107560ec41d78583108e1f8444784e70dfa2a74b6e86148c1f16bc0d883890ea214841d583b1075e18642c9860f108e21344478a7509d2042c0e783630749186630c858b0b06255230cc5af03621d441d883af108e1f8430ac95d0d4e2722307c45b02fa0eac2c1858914f61e84ae697052345181e0d883b1075e1624b0d84b68bfb16a42249373318117de3a883b1075e169cab695668be7055452045ed86d20c7ca2b9572893f036424f453986d20e1c0d883b1075e2114423847510aa1f8409c940b038a5ea4187810b034e24e20bec17d145e587cad085210a8212e62b9895c82fb12e42628a2f02fa0eac1d883af153a2a8c4f58a750f2a16acaba8585121e224447f8a5f2b7206bc502853912ba0de429085930ba7571c0e744b9804212e22b9ca7512660eac1d8858702261bfcbd4456f8bd61cac000455184fe0c9cafa45399306506c4ae450baaea16acab644f787ca227428144edab961a6c482887508e1136644884e889af16d42c985e6897305f44c1449f875a0ebc2d6933b03b9119e3488a0882fb119c4af87a1098a05f423385e889171d3c1d883af108e1f84b69895c88eb06c41d883af0ac21fdc0ed417d953a16b423a879f093e2574517874f0f2206c41d883af02fa297c1f285890b26295426296b5006e0de453585d713f905f61c3879108ce1fbc42781db096e06040be83ab075a469c2459196896f0daca05449f8e9e1e440d883b1075e16341bb884710861f8442687ef2f465e9c24f81792816289224fd7e303b60e1c51c448b884a402223ec5930bc50c4e3ca83870e9e06c41d883af10860c4c48787ef302656f2189c36b0e9e06c41d883af10860c4c23c4475945e119c4af85ad08e911ee2c784b688eb1e4454e874f08ea06c41d883af126611ec42387e111fa5d9c53a95b909c22814b0c97a312b911e61c385fb0bea243c3f7884f2daa076ca11940a88eb11e451a847914f611f454485b1126616b41c3846708ea06c41d583b1075a0ebc78691a7232e158444584250fee224c0ed959f09d111e6499847d08f22574b0c848b0b5a127a245c48b14d5127e3a781b107560ec41d785851116224c2738703140911e62c6874f126606c41d883af145e0e1c2d684790ac21fbc3f581dd2d72033405584c5013203d2246c7910bd1122e2c984c5006d11f62d481b107620eb41d78933153a1d3c23c889d0a0604e423d856111161fac449846708fa257404c81a502165e8a23ec3ab076258645028a750e06139a23dca9d0b0a29d223cca9d03620ec41d78a5f14e911d62bc8583096e298a233c541126614ec29083ab0762119c4488a850b52112445287f7318211d453a847b154611e44a58587022613a223cc5a9089222943fb98c107560ec40df879d0dfa11e4273447b8b52112445287f7027e5f8a23cc5831442584c4a544758a76119c54285210b52112445287f7318229d40d883b1075e297c51a44678a7616b444e85210892) (q (ReplayFast.packedGroup 6 0x10c421e897b014217f45408a0f0ea228943958797067d10f6b079307021602ac1d583b1075a13a44478895113621d4c1d843d116225da21ed60f023e4c1c055965d075602842fe843d0e5622c4505443d875622c45334431ac1e047c085965d021e0eac1d883ad14da25fc27480a10bfa223c54c8a111136169c3958500884b043c2f28a6d0b06296210fc10f084a15e42a78557308a4bac10f8a94884b043c1d583b1075a10f40858125023e10944c48a9514f617e42fe84e92952286c4478aa911361cacc1d4425887a047c092810b07560ec43a7843109d2223c44a8899113621d43de85030156043c212852508e22962281c127023e0494085810f0a0625fc50085fd0e0628443898a288a07047c09283ad0f6a04e44c184ed8bf2234a218c10f14da25ec2fc85fd2952283c2188a810e560cfa21ec10f07620eb421e8a6d14f625ec52a859d084a04bc51281390f3226fc28193152b9510f6087843d152a29642768471145113b608783ab076257ac5008703138a139e273939b2b9d11c608783ab075e02ac4e2869b13ce11c4b749626887b0eac276898914c628d429c80ab018602f4160940913de2aa421e85d28a730eb41d781cd039604bc2b1834702724b3406684af2c8513b62ce83b1075a1094af584ed113a140c09c812f12e225ac3cc853889db0eac1d8889111fe139c38189f913ea26bc3cc95ca884b1d3c2ce80ab018602f421282c1281213b45108a67137227843cc833f049e1ad4395807d303a282a276c3ab09da26cc4d689d10f32174e458956f2ae913b61d583af0d3611c443a89052b963af43cc8a38884b0eac1d7897112ca25dc3cc84ec853707840c484250bca0a6c2d485d303620eac4e789bf2c1e074c0858ef90a3917962bd857d14a9174e0c481e1084a0a6c2d485d310de223c45b85e514c6181e25785c88bcb0eac1d883af260e583c055810b09d22954238835b0b95174e2d481b107620ebc42385d307560eb477c8f011e1a39e4a8f84211dce5c1412c8f148ba70eac1d680c31df23c04786842107a5109614d85a90362043c1d583b1075e2a545368a592c1e074c2c1810b09d2223c77c8846853716a40d8810f07560ec41d7874f05364bacaf585790156211c437852508c627142128a588a4b0eac1d789b3084a2882231c74f0bc90a6e2d481b10ba6087e0878a6d08c628020f0c189021e165c06392eb03a24c1c49780c906920d1c08f815103c225fc54a85a514da28040d8846283c3042c2928a9d12e21e6414d415183a20d1c2fc81e111da054410f82c08bf303742fc45fdac8e12a42fcc0db00510a6e1d8897b053625aa292c59d021613cc1d583ad0362174c53d851d1df23c0478685250842019c0cf98ed1435174e0d8874f0afe174c2f2c799087514961d883ad0a49174e512846313e914e62c2851688c71d3c1d583b1075e161438184628a3b0eac1d883af0af6188227bc2c1281106260c4893289730eb41d784a110f61722254c0dd2c7910ee1d883af036252da19fc59d07620eb4c1d84b90f6e0cfcb0b433787620ebc2e5843b116e0ce419b88468313062453a444992462a8a21ec7990f2e2aa221dc3b1075e218419f8341296d10e61ac80a8886329ec3c98a8086670ccc17244258d3611c210fc56d043d06260c4852c83a70df42cc875b124e013cb5383d90c7a28220c4c1d30892062427984a8831315ec2d3875109e617ec1d583b10bea17c42fc83ad075e13dc25c8189111e13a4273811502ee52dc3c987770e0e239447188db11a21a74218851d07e219cc21c8421084a108c83244398876413421c904e887710ec21e929c8a3b043c1d685450a3a4a7c82680452b5d147628e906920ce4fec00695ae8a3b01bcc5e851c8863043c1d583ad08621514942926f208601bc9fd4431875617d42f883ad07e219cc29c926f208610c49414539821e151a254c10f07560eb47848efd0a723bd2224c1d3095e15ec2d383ab075e1124055846b10e251aa224c4a90892252a254c57b0b4e1d441d583b1075a0ebc3cb83890b9252dc45b88b9066e226c44888610a0605e427444498af6169c1d583b1075a172445b88b91186226c27b889110ae140c19f833709d205e40858927089228d4240c797074511263c9848083a711244ae81d3153a2a8c25489828a7310842a244a98a724e0c35696bf0e3e0ec41d683af0b4a140445087b9294e12a229cc5850f220eac1d8853909d2224445c89ed0a5914e63c884818a5a167424088588a5b043c54844818b0a1d3c1d883ad075e22dc461889b108e215c281833f066e05e41d18a2e83a70eac1d8859906fa14b42ce857b03a6174c44a889110ea22e42e587912b9a1a442408e3d14cd12061d583af302e11c20e9c57b0b3a13cc1d583b103a65b7417e86fd09ce224445c85c9095e38f44bb41d38af60df42cc810f07560ec41d7879110b2151c45b88b9112213a4273810b0dfa074c50484811efe3df4423452d821e2a644bf80a1a8124c1cb0780a12951112608783b1075e06c42fe85a9027e112445287b70fee076c1a0888b0af628a227bc3b1075e1d442d3884689730ec41d6861c893f11ac43984e887670e4424f4313abe60aae24b8ee4821f043c517418987620eb427b417da95254d4155410f82fa2a8c08795d714b905f60878a5d076205f42908189125e) (ReplayFast.packedGroup 6 0x572c98b885a800f0e1cc48937c800b001429682ab000e12e400240158cd611e2002ca2f0a5a167c0024007800e250c21d4009819a5912002c00506d20ecc2968581035e0ec41d794b70682154a003c983000a0024218800680130e1c5174007945e14b400385d1259221342244007821e28bc290852d0b4600142c081af07560ec41d683af0272001c004830f08ea069c0d5810b038a1f844238ef905a63c02004c5210a5a168c1d980050b0206bc1d883ad075e0e8c426884f108e1f8c78081c50cd6042c15581a50122026499e4007821e28bc21384f30a5a168c1d980050b0206bc1d883af0002001c1d1884d109e211c3f180150389001e1c785fb0012001c2fa818105aa1094396401587563be40008139021e28bc21384f30a5a168c1d980050b02042c00a8ef10746215444b85cd318612ac05585212c6a14b4155843b034a16dc04a812d013256bc1e985650911043e213852d076600142c0810f07560eb419f90191e1a3be4780850d084215342798f25075a3c04004800702ea12640a482df266e3bb224cc3ad1e020e3c2fd85f50fae23cc39882cb05be50a47764015800e17d416a89ff0fb20052245c3992f6911d6155852c88930eccc3b443b871e2a8a213c52d0876109a218c369145d109e002852d0b020ecc19f83390b460d042a98a2e871f0e3c517852d0b420ecc002858107620ebcb2b8751035e52dc27087eb109e0da41c483a32582061c499438f82ea0e3c22489830a5a0ec41d780052cae243c629858107661d440d785a1296e0da421884750fb2109a224c52d0b420ecc002858107620ebcb2b88b90b9a1fbc487831312e10e3e002852d0b020ec41d783b30ea206bc2d094b70a4213843f59657109e0e3c0a98499076600142968581035e11221c7c52d076600142c081af0a16275c29685a1076600142c083b1075e595c45c85cd096206bc28589db000a14b42c083b3035e17dc1c783b1075e1d442d094b70a4213843f59657109e0da41d192c1061e042c43185f3034d112628589da876728bc224852d091617144f583b3130612e4b2082aa897310ec296448b8a5a1e4422487971546167c00285810a0612e4356878d0f1216dc38f848b1509140e296879715461e6454e8005076212bc52e892313f60dec37e8a0512ae29d2224c52d068e28bc3cc8797153a2a8c224839b14ba260c4f584af07651386002852d0b0206bc1d883af0ea216842b0448b800a14b42c083b1075a4c6cc1d4479a65e0fbc03a948888e31adc3474005821e001454844258fb20522211c71509b9107e97a871282cb5b7c80a400592ba05940028a9d083e10ec0b293072c1e0aac53a852f148a0f8416d441f86fa5ad41d583ad03a6464a17fc2eb260d00160b2800505550a66188891e84131e641b5857f118a186a08ec39b05fd001653a8a2f0afe1e64002810b024e28141d583b10e0656e49cd84ee800b059421284710f320dac291852f08b605d42bf875d0756002400283b1041223f448189051212224c43a8857083e13bc211811d051611e48cf951f22d20a641d344798eba1c5a211c5fb075617d42f887cd0f9e23ac468872d0ce6000421186f108f2285c8cc44798c820f64c40871a88470eac1d691af233e108c8e8441f8a5e15fc3a783ab07620eb41d786fd0e0613841928eaf2222211c2e0846b222602ac20f95eb13ed082622d80050bea17c41d695cb0ec256e437e84e1064a4444a8f910b04124d2c4688673222e108e211936288e32a8c53a8a2f0f3211c223ac009000e0ec41d781b1070e211c23a884d02920b541d144718afe1d3c1d883af087629744a194bd130628140d885a32b5910960b2842508772a142918a7488630ec41d781b12ada10c20a8c92f018e165c064811f02a110c61ca848a884b10940b28a75025e1484231843b0f2616842bf874f07620ebc423843088c7049c0a795eb05d6056404881a4887706c44c1443191fa56e4502442787620ebc0d8884308f110960b282ab926614c453a421f85561e020c4c24f00f905960b2852d043e062219bc5b90bf2078c21888ec843f28bc3c9865683132a740c481650a5a257419b8a2f2c26087a1e1c4c10785087e3cb810b0b421d4408783ab07620eb41d78425043e15f42e388b71172211c43884690d222824b538f7d1ee23ddc213854c884b1e5c08585a1095e087e10f8a54866f583c4ae4189945e059429687970b421dd43a8895d0312043c1d883af08c60cdcb078a7b0af652dc3d18f28866f1e5c2d087510216049c10f89fd066e1094b098a7a866f10ec19b897b0622593c507421f87560ec410f446387560ec4544960f021629ac10fc57b113e2162097c1552c8259141a88347043e04bc0e780c30aca04242fc421f824a047c2fc41658a5a06244ae8165043e2a74551837d0b6e29d42bd80a11306168c224879b14ba573435086a505e21e1c35684af097109462d18250887b1ae44564431817a0ac210fc189150905965428aa30a5a059410f8a2e82cb14b44c1875d0e9e0eaca04816502be52a417585f914ea167c218810b009e04ac28e8a050e2e1c0c7c444318afe072c51783790f32145c502433f87620ebc0d885a3296d0a3e14795ca8537134c0af81232931087e2d1857f08c506260c4895c83c305340ab82ea831306240f0829b043e583cb2e811f084a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cec5e28d01016e1f02212c7490849140e68084d3870a5f52212c0b309a634d45d683690b021092269c33f016615f4281859f10b622e43f184d28a070e142be859f025a216c4618857099e5f545b644cf949a340219fc0a10b3e133c28187912d7e2c8c5d687390e6616043ea82af10de380c19f8d708a07133c2cf80a10a0602ca2a6c47100261a9428ac86f0d75140e69a872d1759133e05080b3099e1e442be859f0a062ba45be8cb1016e2d3469e4503a7061ab4b5f87330e7215f42cf85030faa0abc43794a7107a21f43dc87e3117a17242988d752ae62eca281c38527022ac456a87d5055e5b6443783c6899f15f42cf885b11721f8c05084cf09a72df43538cb0899f02cc05083df8b3e15f442d88c310ae22dc99481c307be1c6c95f8b9287bf2ba438d8ab0816737141ef80b3099d12662cf8498899f5c746f1859f309a172445c88ff19b2573c14d86788933155c66c43f19082140a1efcdc501662e7c6f18c5d19b1034e06988b8866f55d46f241c38b721e3c0f486ad066d02ce2df84d30166371206bc0b7169902ce6928705162a16e46f286b50166364c0f480cd107a21f4069c7e330dd02ce5cf984d0afa0e4c35a875108a2167c0d78a2b09e616fc2e488b71172242c99488470fc61e0c41e84a10996373c38f872901a6035c1ed85150386133c2a680b309320fc41ef470587361e6c23893812d7e004c352984d0e0a21be1bd87110ed921a60898d5c90cb593c14d886910c921ae15881e490d30a6cb2788690c9a55d448788ff2b962b341888aca90d30dac147939108ea2b62432cb0915f62cf418883651625218e1b393908e9316fc269c0a109a6040a147c36b051d13b612797ca853716e414d84ed018602f42fc864b8562078a276c5b9053604ac27682b10bf2192a23bcb1b2ae90cde066883c82570de409581ca820716e43aa95cd0b324c1cb2e847702060cda269c5b9036e1e8c3a48599260e583cb2e83370246040c26984770d8121762cf85568c974b341a9864b11d908461618926809b08440268049124d2166c5781c6908b16dc9c0803a8f832f143e08e22907b167cac548078a62380a402c5632801200e2db878e82c34cdcaac830880c305840304801a64a0b123fed15f0ffa40cc11992208ffb08f4c7547fba2f21fec11c97848ff7458c11891768a9f01149df442b8856153c81e823b244d05c60b88fed2002061c80447d98fde4b243f188ff116e63f2272c959238e13948cb47d78afe15f469b47d588e20bc40fb86b913391f4e6848d3d02362df23e8c5810a5e2d4a3e7c2790222602a3e6c419081a41023e3c45101b25aca3e0c59f16991ef61bb87bc8f7f036437247bd921e63fc48a47af92a24c64b6944438886011422547ad85e226723d5c71f0d391ea61c483851aa10b462ca82d08947167c22884af09451e96164851e8f3b15ec5d947938b0215ec5cc47779ba6359cbfc8ba28e7f361c39f8e228ee71b8463b47718b426172382c7050eb71444a0446bb8f361aea3a9c32b078e464239fd7f917891cde022804f03491cc602781348e5b160438dc36906b91c562ff83d88e0f47448b491af2a3a403a382c32b078e461a372c5a330a11b06a888a088d774e0436083c78d760f1c6c946d595d21b2e2988d3c8d8f0d44c1f46bb878e1aea0b4c16902c200a2360d3810656464235ed37d1a491aee583831f1aad1aae7088d7116460f54701469f9a2e353c2f78ae88d3b5afc36696fc8d1f36c418c8b388cf7345c18c8ae88cf3358c6f187031b9d19de1c488b711865b2c42b84808ceb1594a6b467384fe0c32336c73f0e6e3de2334c3891351153e2a7842a890b1214b5b84888cb71ad46924657ac622024532926c8ca70e241c998d48c9b1934585831115f9193e1b58d888c9b0c6418f8d5887ab04541ea442988523a32325c5670151134e00f84d32aa504ce0078133124d19261b289288c8b2cec2988e228c7f15f4709463d8af615f4701462b9bf60ef47104625863e188e29888608c4315ec2be8c0c8c3b1c0c5f8461989664dda30ac3e1088915a62b495b88c1f0e4406c83aa87bf21a41ef40698b3e12bc034426f8d6a09bcaba45fb803200340994101803e0404a8c43338ed61bf438942718d5a295a0ebc385027a0ccc0eb87f325921c7c40f884d04e21e1a2fbc57d0a5e0ef42e488bf08d90b56c3482d48beb15ec2be8dfe8be704e442845f18faa002a2f2c8c306ca24d22e9c54108f511ae1de846a8b8b17146bd433587120cd22e8c3cd090d17163818e168b8312e428145578afe173498b95ca8a9f090c816453996f22e3c10b8b5484e31ab41384333870e0c6409e81d70fe61fc4964881f106a2134199452d8b565eb2292c6290e16239c270451d8eb24d7228bc109005108663ca8e2e800b001410c400b800a002a285c0050f49140e00288aa89c3001444644b9800a1eba24cc0050f5111e63ca82aa88eb1fa4aba4449a59210ee9be8d42830b061474544318b0a1c0cc064427aa4a4d9c87844258b3e0d7219ac3851a8d09c619a827087670e144f943b19ffe1dca1d7c3192e110eb635a818887571ad42579576871f1a6c0f7433f8a62381216fc5a1095e11449be80d90d6a4b5216ac54723950b4e35a97ac85570e240d3c367258a55d2087c57f021d0526c0288b8825b12bc35a88f4821f) (ReplayFast.packedGroup 6 0x11ba3dfc0ab2c0a11ba3c7c6a7016e56fa3bec3750d361d3c35380b70fc21f9cbc9883f1026558a3b8c4af31c91dbe3f18eb48e9312cc3e8472f87261d4455d472d8afe384238dc69500091c2e56a853119dd1c1645c88ff1a9e572c65846ed8b3e4c6434b46e9a6521a1a359cd532b9632d2357c59f0d2d14d6c3285351639173e45b9329294e1a1a0bcc1790b9d0eae1c983aa825b15f4096434f832a0d3a355c79912891a7e3a78a1282f716040bd46978afa216a343c4af107919463cd87d48c9f0dbc3e746458a4627b22b7c4f30add18fe29389408c1b090430645df8f2e177a2f7c39b1319170e3a8877c8b830d9c4bc455786d229fa2a6c38714d1146e291872e8a2b0ddcc80420182ea0802278c5a90d0d1286066807c89030e141c18d0e87b70e141c38be084a70e141c38be483af0e141c4838717d102ce25081d704a6134412984a10166075c6088d3526fa4b2442684d330ee0dac67442f18afe0bc2129c1d704a61e4425080b30046304469a8b230b6e4e0406c83db1b3d094e250848104a6384c30b8d3489b70364b3340d18f3611c40684481894202cc60842f186d62182129c48108e21e6c35d86b901a30dec128822d0aca1db435282af05e2094a059c0b30942075c06884d18f323842068c0b309422c8c068829b0d5503465d6859f1c221ebc70140b38e9212840eb80b301a21e442e1802327065afc69a8bad16461adc35c873305e20e14157886f0bda35c2068c4a103ae034426844d5870a0e2469c44d19c2634d41558ce6899f1ad469a44b78b020da443044a1895e02ca245c4af096236d2212c26d092e09aa128c37b045a1dba0ebc0b3036712bc6e240d18f360e6c2a640b381a2075c3cb81b31aa203443c8938103ae06cc0598ae917ca34d468b83870afa04f4365877883af34940d9c0d1016606cc12881d7078316fc21a41d784a21e6459c8c290f224e042db87991b621a3c06c81d684a31e5c3c8825118560f0401143f194620e7a1e0c57d0f2e168c3228e3e877f0c7c1b2839e84a309441df93810b6e18f41e085311b4a03641edc31903ad0f062d18e3e877f16dc591847126fa1f1c3f787390e660bc43f182af2b9a21bc5948ab12ff22be2128cabd182215f42cf985727022fe418c85c9070a230c42b96cd17b506ce06881b304a2379416f802286731a9c66e42519b8a03440d980b3162a61342be879127020e442d187790b9204f445b92c907e106ce0598c0681a3094419c80d1016606cc69a85a31a9e155c65841b397c22fa45f385a10aae2f5209dc31f06ca5eb2068c339313e0ce469a81b3099e0f0421283bf06720e1c2d185cd116e4b240ed813b30a6017c45c889110e21dc447a86510ea206c422888430dda27a469e853101a10f0619c8ae8877f0ce41288d5083670ce40d985810afa2dd20d9c4f306721094267838704a235440d985a30b9a22dc45c88c325921f8c42b81db07822df20d9c3870b462b844908aab0afa1dc42e69853116e22e446192c90fc6215c0ed92c1314e06cc07b805f13fe00d405785f081a315f406886af077e568c45886910156282449386fd021613c21e0c369258205e4a05433984a202cc19c863f0c2e18821dfc3c1077e1702128c425099e168c1c3825107b61f5c2e688b711864b2442b81db02722ba4b63838709ba353c25b830f1a2e122c68443db84a2611419cc42509a2133a128c3391a6a0ce426784250f364e0424086ad07b609446cf43db94ae2b4219cc4d5084a133c2d1857d0b9a136c45b92c92d8e16dc68b878f0e7a1ab41c385a30afa173445b92c903b604e499481b108a212841ed851b0a3e1484265884706724f4226dcae909ab1094267857d09a30364c2944cf8166304405984cf17c901661c28058899f15f421280b3070a2f6c1b384d4890311c43cd899d115a1ccc17882af0a2910966928dc5016615f42cf85cd116e4b249be8c0687e34df45f943df87221efa1aec57d0af62c7a19fc1130979070e2678e1281f714c45d940d78afa035a059c0b3067e03ec3cc8d4f01f60cfc2df843501660e1407d87990f220cfc9c18e110d5a167c2288cff049e529caae40fb81f634d407d833f0166167c708857f06d60d7207dc33f016603ec0e183df084a15f42cf885b1186215c6a7836b0aae17bc65a8ca507121dc44d48481072e059c38f89b519450f7e1c283de838702cc19f83f1084a15f42cf885b116e230c9948857038613442ab870489a332cc68c83672edd1096564885d15d50fc6059833f07e215f42cf869f10b60dac1b388b711864ca442b81c3257e333202cc69b00b10fc62be859f10b6230c42b84d326ae2b5a1efd64f053621942be859f025a216c32688c310ae137432783a281f70f7c279871b01f615f42cf885b1186215c1f88b7f170210941b583890ee226a4240839702ce1c7c4da8b6e87e315f42cf885b117223fc3f188b708a213cc0d792c12f5255cc0868d4f0e9e6044bb388470d2e1ba426888e10e1503ee2be8aab12422bb457581af0b3e11443a888f50ee2216c35786b3116e22e442387e311fe1bb496098112ece03ec34b84db07e11c6e1c2857d0b3e04b45e2857d317d1c162f78ca48d3f0e142be84d487bf15f42cf885b116e4ca40e188c310ae0f7c34f442596fe17bc5b8433f884a0cfc01180b3084a0cfc3a487970afa)) (q (ReplayFast.packedGroup 6 0xe6c2dd940929525e6cb81816f0d4607e644c81f8845b1cb411647d7828204fc5fa41d981ae13c40ec87710893076406b84f1016601640508e091c2211246b84771a81212a4a54815d05d604ae09585f8868315fcc0841d980b202cc60888071c1218f409f85a30362172c52181d9116e0d041c3889b1b7e13343da849b296d1db63cd847104a20bd62ff82f48c7f6304c3696c489e301640598bad1c122704461885709e23712303c79b08e24e0cb5f86b9055f1cd415a82af10dd173e08881131ad90bd635c82f4845b0ba445b92c91b8a63046084101a7523ad206bc63d045a016408080d705d2230c42b84f1adda321224cc4d319cd112631f8e02886f1dc43f0422d80b2008a080c0591b89035e0598e0900b302cc02c8791020210dc43980d7089214acae686a52dba0bf423885bf0932151c44f822c893312bc224852b0b3a0bf42be84f10b922f6c5f888c3063e215c4738be488930bf42be8c1f095e60f42d185c9089222da06bc873086e040402c80b308e21e4447993832d7e1ae406b859d0a56173c1bd822d0eda1a9415782b50931173e2be86071172230c3f188570fae21745b485cf1711035e5dc859f095e33d406b8e1691e7167c47984af0afa13c45a38bdb01ae306244fc6b905ea227a479cc1f11e32ee467a86a711af11243f04873886e01643c888d72b9a1a440808797016638bc2959817095e16742be88730b91235e02c81010f2e15f40598bc51c5e167429584af0b9222e43f197a91c45173e18f88e6886f016408080b3086e235c25785ce91d70334aae45cf8f224e0c35687990afa38b42ce852b0b9d235e059805902021e6425788d691d34b2c473c36714f9235e2be8e2d09e230a221bc101086e01623b8c89b25e106ee3b886a6831704440c54105820a5462080c101037602cc02c879127061ab42be98390b3e12bc2e7c5cf0b911d1e3a38499a7061adcb5f839b03721d5c37c849906c11e3e1bb869b049e1e3a24cc1f92dfe12620ddc0b311ae375a099c2f50d7206ec157851d265a04cc0fc48d78a5615f469288d7180d23962578e3e90bb3424ab98b7c907b050439592f08203016405983c1107a21746f28dd70eaa15bc0808d9290bb379405980590afa2174c1c8dd7027e0e54376483d816601644728e2f0b3a20f2472c0b300b216846eb883d8a5620f2471c7032c5123865cf87b11b9d235e09f83910ddb12bc3bc42e98b3a281a069c0e3260d016617486ed00b20284069857d0166235c2ce852b0b9622dc46192c910ae630446fcbdb11b7134c5f248d78afa33d460f870586ce12bcc81405981a615f4059870500b2167429585cb1172230c47f88572b96134c6a740599c5a01646a1470581a602cca1a8cf511ae15f438248d78afa16742e588c310ae4d5c67f46ed8dda034c0598bb90afa167429585cb1186215c5b488d589a62df2376c0d301661bb44e088b90fc65ea43538cee8ddb1bb467a47058b3a1c142e548d3870a1372233c6fd08ce11ba24cd7032911039643985c681a70ba4059849911a6235429580d306f216ec1cd85bf29525e6c25780db0586072c07285472369235666a88d517361bb637686a69133029c46342d58b7e0b5224cc2e90166226446988d5014215f42ce852b0b9622dc44d9329281204e4a5480cd0d0e1ab4b7e871f25e212bc24c8dd091ab33540508dd90b3e043a469c8cf0afa2312467c0b31bad2266059889901a715f42ce852b01a52326910823b24b1231ebeb96fc87bf12bc1ef48998afa1bb444c48c5980e223c69248bb81b26122432c7e310c922665cd95731abd0ec633283b08d67075c26e42e9918e231444c857d01660ba4717859d0a56172c461885731a61f7418c86b28fbb333c2698d1a8d67167429585cb11761f74430836706d6333c68181412f890ba646388c5113202cc467857d1c5e167429585cb116e22e446192c911fe215cc6088c909521acc2cc9307017a0ba2359c6b309a64d5c68148cf81662264462857d1c5e167429585cb1186215c4678d0b063e0e9a467c38509a6137466048c997be134c5f448c7918a2f1446280b31c5e15f42ce852b0b9622e43f188c50d4e3402462c899118a15f429596c91186215c1c497d50afa14acb6488c310ae5bb461d48c5913202cc0968d42916b22d465640d381a6172a460c5c7116e242c45fd57516f922d6ae58d449163624c6c948ad8eaa0402455c57d115312bc23b451b895e1cac28d48a7895e146a452d5672aea2dc2360c4af2b09040698380bd2c1e0df42cc81b7072e12a417582e902021a84360489f82da5a8489f489d872a290a44cc57d01665934c1c85cb116e242c19bc3371a49223e1c88a42911b1ad45f2488b909a5f521d7cce706ce0eba43dc383070e2fd21d7cc111b3e168c0bdc387075d05e61b485810b460e1c0bd85cb10c205e480c4697975a55cc6b845e58bca1a5a0c0c713030211ba43bcd010f2e3362439ce6f117120be4598c288303212c417417b86d221cc0bd940b0fc206044cf4873a5820da40bd818728152196b2f8b9e90bb30ac3cb8c0686730ce45d1483d8afa20f45e287710d4e3374bd48cf2907b1e5c66c8b9f107a373a42dc38714ed21061979191076a1c76190871c907b12bc06b47d7aae61a9c65e47d5871657e203ec0d900f91f3e12784510f8f1ad4aae47c190ea) (q (ReplayFast.packedGroup 6 0x3162152c2a9065e5d9459a8cf91afe2efc1528c96855304cc456982f2eca0c14b078cf902161bf41b3839f25ea0aa46bf4939865e5d9464d8cfd2602360a099c79b026524d61c9960c92671cbc487492b9c6a17ac3848000924b3ad43538e00924307fc6bf455587060d9c1cf8555109d2476abf891285b316ac35a87511216206416c883e92130e1418883f08aab06bc088827903810a9608881ff12124432150c099097603d2136c3a127220e246a642558732206444d826d042a61e4ae0935a838320a43f181c503820a84152855504b209544c3491bb06a576c9e24909aaa24562439c8731afd2206b62972d1b5101361be85992ba6013242ec0992e8920b6b8888810ed11be6518885c8a3b1e6c71a41179a9233e406781170a3a1be4b9d83852db11db622886b512111cb622888208a3b33e41458117070a033c28e872d0ed91ece35a895a8edb38d43b687b30f220d941458bbf2bda36b42cc837d039e5b74c0b810b0dfa096c38947b386ca0a2c5df95ed1b5a308c47a812f1c4d1db671a8751049e0d941c281b10eda1e445df8dad260e573413c80ab0d2254ba3b6c1b106b70a2caf68dad10c61cbc427425b849e20b44148813109e09841ad8862822f033c28e825b022e33e40d78385049e1ecc403875118461db4970964f1046166c71397251c3920464798bee8f67360c13f8327100e309c1cb8272822f33e41c2824f022d1db66119647019a582a08bc7b3022d096e067825b177e16641be965d039e047c2fe8c2284b7033c28e825b019e1be65df96151afd096e67c825b177d1a968af846523e9096e1b2859906fa073c983810b015621cc12d87912b9a5b7434886fd2c4e204441582a9b0420aa212dc24f06ca218c427880f04b607fc03e8c9a8a3b352467c851d0d4a2efc40380b70b160d9cb8984710f361d5461181b9128652a41cd96bf27060334b7f970d0d5a1ae49e281f710361be43f1836103920dec0f9472dabda5b62352d71308e21e6c2cc80a12c2a0df4ae681cf2dba4c1c34886a502161bf405595ed2c4e203440892c9103220ac3b68bef1aaa0364c1a93c50e5a35e23b6c3670e260aa40ff8c608a3b1e6c1cc851d19f23524b9b8c23100e2efa21ec8e926f90ec60dc94a907365afc9c196ff076103463cd843d01a10abe238879b0eda4f6439d82ae8a3b06dc983961506fa5734b6e868b0a3a1a9438c44a1a5c2591c2cd84a09233291cbfc49098ea21334ab6971091eb0e24c0d48f3a5c2591c2cd80cd2c7d227e1b585892b4d2266048802890e7606464b4833849e20ca2e7c2170b9d21be090812900511576964855c90d7335c05b8b9c90bb502c1d1838517c507ce6bf811b1c3907c60f881f3107d1d6e48c875b2b4120eebcc95ca90670274af788fc8bdf4e444268819106617ba410c5a52c4111ae085810885af160c22884ad08d501f62d7824f0d6a01f20efc2d703bd1da62d28451095a1da23d6c5b910d51df60d79561099a2b02396c6ad0f59173e1de91708b83093c3be42e385c6213413dc38504f51416381895689730c5c58343e38fee1a7a13dc317073d07461c4972881ab0de4b73812305d60742067cb3507c6033c06a8b0d15a22b8423c8b2681ab2cd41f180cf15d22b5458a82b50f2a2cea067c79f2c3e033cb5f9383281252a4ad0871f0a221ab409c80cd0a4203545868ad115c22c8458f83850b4a13349e285051146208206acad515d2173c58a40cf9646587c41d40b58e9e06c4396869b049e0dac1c287ef25921fd440788ff0f9221342e097e92fd6573c13d88e701aa033c05a863109720c5c3ff820690772ba441d8acf10de2ada41dcad50b9f1a6c0f78ab087c72cd41f1802116710f8e59a83e3164a2b445708ab9017603f459343e39076173c44c85910f420f8c55e8af915d221cc1bd93210d222ac40f78ad487c71e842c884c92b9a217400d960f260e17a40e986a104a216c4091854905d619fc04983e3088d173e41d85cf11332b5c5758abf01fa2cf22e7c28b10ba173c55e4873959e21be4038aac8b9f0a2c2e7886f15be2b245288aaa90df0e445588ad506de093cb6c87d703fe2b0a42ec7a109920df4b6e801b2046583c2f481d32c9616c42fd8549265e03b416384469077587c05d8ad715d62afc5598807948e1a9a3ebc0b72f3a1a9a3a3c3670f2a5d2a15ac58905691cb61c2831104f220ec47341178b1602dc08b96d888670c4413c84328d2f4b64ade463f8b16629a207d2792552103c82c4607955a2c3c08d8aee8b9f0fac58a43c9a49e42c42309260856b0e1451e418b804e07643c880d700b202cc2df872d05fa0ad4099d5cd0d4a1664238837d036e1d5c1cc876d0265009e02c8bad03b21e4406b80590166009c9c186b90e5a0f240c5837b075d062e2c08e090a56367c0a0818b1ae10f2639680b3004e035c02c85bf0c0e382429585470262173c88a402780b202cc2df8027056b05b4704852b0fae39ea013c5bf0b0207643c880d700b202cc2cf872d08e238242958c11027e18fc3f792c90fc622dc2e4869709560dec2a3876d04fe0f249ec802705f20ad49c397ce8e5b076402c84d089e335cc3cc8d5a89a313446e243af8e8e5afa18ac5c92f7e22da0c5c315031655ca0ecc0d7045a13c40ec805901420ebc6e2422d8892076406b875700b202cc2788e09045a) (ReplayFast.packedGroup 6 0x4ef40c846f1a1ce111a367c1030869198608195dd0dae0c3c0368435011515161a494a0851b0044006817284bf574412f8d068117022c121cc99187231b4641828f188d01b603683ef0519041e12181072e7217fc10640a7814e30721f7c0e729510a3603680510d861a743b99409051a0c0408186f10d9e0c042dd810302ca0fbc22386610e9624b428895ed25c21512378c243192d1b0e36186d727050a360369409051a1a72367cc9918721a6c641466199be37e434d8dea846b198411a82412055198691d823320d9090e33086cf0472090c81446cfa47208dc8354107820e1b3c11e823f20d51b3e81b824124c9041e8fa92130486406a036c06d27a6041c64b8d7f30324c0467c41c186da07fc34d8ddf1a96218cb4797c0820f0ca46bf8c9700da4f4c07880e3020e1b74364872505ee33e40ff9157219e07048b34107992e01b49e980ed160a516c08181070e2e1c1a352c6a50f9a103a352c407082610548224661a4ca40dc11d92248ca34164c35840120950aa6c6790568443199c1548c6c80e737e466f8d2b1bd60ad46dc406d80da01cc11086df2a9a1942110c073044203cc330820d041617fc00694152f1a325a330d3d5192d0886110807300da194664b8cf91c1a35fcc0c81ff0d4a4252039c06d065201cc36f86dd2a9a1b249c08c971afe194407398250cf9194607a86611c1a33e40ff915f0ca2119484f84932131194690c8493241101ce194806d020601cc26386e10d9e03cc9c0936105f20bdc1978c970ca255442a181a48ca333e470689212c4a1a6c719435b9a46377c177c24f013901ce0398221841653140dec00f001a5a1a039c329061e01b4081832f192e01cc04c80e70342088435686cd110e4e040de867c8443200c371867d291e1e440da81ff0442337a039cc9700da03d4039953319f2383449082ee80e71b8c3c88072836b360465d8d6f1a0e0a3c6b04073861e06d40c28c97160a39dc039800f0e2a50520dec1bd06b643440ff86508d7307fc90e91ed21e6070613481c086b732ec6838a5717dd0bbe8af962508ca424c84d823b1fc109360078e94837b30e45e88a57188d024e04b8093005106d6607835b1b8501b6081806d04ca1b0c36b81b500c606f20dac1b5266a1e220dec0cf020601b40de86d70db21b0caee86910eae325c194872507324e043c685630d72039c0cd867d039a0dfc67c810705de07fc1268d811ade2e1c5d597c88d73325c36995dd1609199e19083231ac101b608182650da61b64036465197b20364657406d992e57743fd941500e601b407a464b81fe4ec230ad5fb2e0203d2293c6670605147607194a8875f4e1c0f2435b83aa35bc69983650df10b3604884c70a7e185213ad645029e17e209bc2c10aca158c0f281e306a203742fc82cd0211040e67c8ddd026e040c1d7817504ea5cac1ad837b2eb61e441c49613177e29dc70e4275875e04dc1bd81032e7a1bf428e96132c9e2efc70e82751c4d14761ad8c2301fa352213aceb50226161cbc541df872a1d4412786b501b21f240ef8274875f040c1d7813706f65d6c354892309822cd4199892b029e59142fc80dd012a031411384872dbe1b745828c96875f308c1ad8137020635241bd975b0f22185a1adc13706f6040c4918e348207040c67c43078b4e20f2141c6b51059040e0818ddc834f1e6c15783ae822f1e6c1ad4103834e04dc141811702ea0c1c1c4851d2e56383408196d9177d040e70e877502ea040c2f587091c4e151ca8a852724c5147618381a7115a38345df86a72c9e1fac70e81af0ea2389c2d39724860f045c0ba81370506069c1838e35075f0dec9c180d10d720eba1adc37b08e2250c1d8433384fe591c0a984a9064e036c43781f68507069c28e879b05061e441c48e0d30662efa141c137115a0a6c49541a7834e37720fbd7e10345069e0fb8137019e0ccc0d3835b050636b21add719184638d40688bbf11024ea449241a78666033c6a481b7026e0dec3aa835b0eea0e740d396dd2b9a583c98386f52971069eb8c8791034d0d6eb9581370a3a5b74388870f1c6a1944b8c88e7109a4b244408c228667352409b82af10e50c1e09b82af1c690b861b6824f0f6504de09b8cf8854b1e6cb9b89432d7e27ecb86874483ef05d408b41f384260b820e0c64b188d04de6bf8ddd1a920a9409b8307038207dc6d7836d02ea093c5df81af1b5a38d41ad81f304f21d443c88117104a1654354882b066507de0ba879b08e2250cb5f93832e1a1ae40fb86f113f6045a0e0cd49060e0a946ee981f06da57b4b8c8bbf1b5a07cc13c81c1127b213c473493bac960d1c49c42a59afe0a946a4464b892e637a152c13702ea0a9432588739c6a03f461142a5ac8e4b8415286a90982038cad94117822e38320e8c1d12ff1192e18381372e6e3774439864a927356cc24381fb0f15192e4738bbf109a213c96487e32ff24df460b4307826e584c0ba82a59c1a045c6ee4283977e24943f092c9050504de67c8d7f1bba04dc1528b351b5a0c7c2aa8bbe85075de4611413799f20a9409b80a1260e597449580d3017a16e432541379afe01341528137127237746a48c231b5a06c42194137860a0a94195972b06fa1e6c23889232b9a0b1c36c86c306fa1664b2581d3026e0c1c4ce8547050651f4bbe914e854b0a946ee42a9863e)))) (q (q (ReplayFast.packedGroup 6 0x1f8c47f830f2582629c1a0861b021602ac34886fd052a0b12148c27502520a42149c38509a6213c3f182ab178a16fc2c098a7015638e44dd869104b20a4c14ac4c12fb10a4e3d1916c852309d40aa80950349097e12f83792d6a062c136818b05562c9c15a8b3c84bf479c12f8b69070a0aac5e3857f0b3e2ad42a9425fa3ce097a136cad1025a2b6212fc25f0b3e09b456b8ad92aea1ef4569426d84be34041c282638d6a061a12fc4d304be11d459e859f0a2a2cb212fc385097a044c1558e22830f16042d0959b2f5a254c0c397b284af148c69e424b8f32361211dc23b048f009c17e80d6848733bc2978ce08477069c59d42358f225d6a07cc5810f39001607c800484631e645e14223862e23d2110cb6d2ace2d7a106c581139907e63ab81b905da07e41b0420b870e3a62053c1b90eae0e6c9c196bf2952029ca0441078b1a1d3c1b680b7020e572c47e8907107e1eec14941f3872256420e0c58d0e9e222c03282573185041e34d80b704c6572a045c4c13051021e04a819b0a2d01cebe3825c805b040c01680731ac231646c197f319763594683824f0116041c0ea881115ee199c043410780e600b46c181032fe632ec683807d17dd022e0398d070206359401697f31b063584af6808680e7377408193dd005a01cc0838e371932022c6a5410780e600b40838c47193606d447f95b9191906d64879574820f040c9ee831d04da2134427890b11fe56e46a495751c3d01ce367802d9afe325c0168ddc80db1304a0483ef0d3a1b0c028830103e60a52016c1c1005a0c746a48385123e3872016cc97303200b4260806d0d2207cc3c8810300e6335c6ef81ff0ebe06d41cd94090a3a0fbc34e805127060c0433286b71272041cc7441b58206377c3a78d2319ae093c1b681ff005a13040f98c0503620e4497782791b220e6406c8271036901ce03981c1820638ca0dac4c122be1b8c3c695b3100a038ca0b890c80e700b4260806d0d2207cc3c8875f00e60e6ca04851d07de1a7402893830602199435b8939032308d480e8107a42a08ec8f6407380da1d7c3a786910f22352467c8103005a13040f981ff00e6308c52b86ad26c21b8c08382f323f1041e1cc802d098207cc08193610dc61e3417b82f32b66038c35c4073849e07fc1c2810327ba00b426081f3065236b4798980680db606408180731bbe33ec6a593dd00d901ce01681070f2213043a7837100e6335c6918c0503fe093c0d8839104ba578c4068279103236441cc80d9278a1ab49b0878d0e761cd42b1856d051212240f98190820f1304a0483ef0d3a1b0c0288107266a07cc05c407380e635220c8c0e321dd01ce67c837100db07fc127825d101e24f2016c06d005a01cc0818c390ec631b462c8c471936090c18f824f2bda23cc067407380da040c330807319f632ec66b8caf19fa0dc4045c31d010f11d41364073805a0754036810300e6341c6c181b5049e57b41108811019d01ce081820b00da0c741b6826d109e23fc039884d1216022c1b6810304160c74136884f11fe021c039408baaea383a043c84d1216040cae595751c6d01ce6a595cb1a6500b6036810300e61b74369954d005a326461c876318b2320c5e88c470e86090c3a783712b961a6c0d8824f11fa57bc90d402d80e6553436486d30dba1b7c01681030cc2021c1108191019e08c411e808b01da527c048935f24d648dc91690a908be0964672408b82fe418c83a948b092e3faa043c1b5304a47f2039c1030cc201cc64c8c3918b2320c5e88c470e8608341214073810e01cc65d831d19ad01ce04381030cc201b40398d0717de01f46c14087810e5314330802d00da040c0da820b305e4f741d0884d1216022c8ac40878cc201b408180870382326461c8c5919062f446238743041b1d3c1b895cb036220ca0e0c191047e08f43d1906e83230d6c18e8d81197635bc1778d06810f1984016806d020606d4121820b305e4f741d0884d1216022c04386e10856452c8fe4087805a01b43308103036a090c105982f27ba0e84426890b0116021c8a587a30855022e0ff86d8810f4054a2d91fd22be47c4366849323ed01ce0ff836d063a370c6918de11bbe3014810824f0ea21a6c0d895e304ba0a444099754805b0c3c03681030cc206d4121820b305e4f741d0884d12161b64036802d01e61984081830f036a090c105982f27ba0e84429880b298a01fc0ff915f04961e8c1978099034201cc2099210805b0c3c0368103011619c436f86dd0da61b24aa686cf036a090c105982f27ba0e844278853101e202c19482cb065e05d467c81ff22be407c1238215005a0ffc205920f282e4812016c1ff2436407c90f91ef096a016c32a888511124b6c3e28223010e00b4be0408b861e01b4081819101160854a2d914b0cc206d4121820b305e4f741d088531016070426386e100e660941238245080a483a0e0c103061e06d4121820b305e4f741d0884f101e1e8c371953301ea02ac7068cf90382097a105ccd703fe0d6a045c19100da040c330808b0426083410585ff0c02003432384c70dc24cf4214807286b7335c1ad8dc28c8f040c3d1864685531a94154408b82060c3c330806d0f46022a36cccaf2aea33f225ac10303fe457c25a84650381198603686ce832301b408186d70db20994330945b282a003436786f100e6) (q (ReplayFast.packedGroup 6 0x70ca5480db073616ecbcd9409034e07a401384c103f205740b1869d017e1cec39a82f90512050424383cf2a0e192c40041f98b7e151ca04816f023a23820f4d4a901b60e6c2dd979b03f1070e059839b0b765e6ca04815f017e52a406d87ad03d20a6c0d384c10d3a1ce439985110512070c24383cf2a0e192c992832d058908d62958b1480db000c03682351bc909be1528dd6846b095411a85eb1162000211ac3930b42030c14896412c8a148429f8347019a1e4c11a848b066621dc3e78022846b16fc1378235086909be19984b104de362c10b8c668667168423b425f8d22097a180c52317650a9629185291b6d01b6001806d05490bce3958b9285df14e4c1542a5962a035c15e8b9e80db000c03683c106f608d406b8b1480db000c03642958aea45ca036c5811bca0e4c35a984d2b35000e03680031a1104160a894092952036c2dd839b0eae06e4152869d06fe0ea40824167925e047402786c3137904de3cd829480db000c09b8167295203341c2806d05de0bcc3c8879927061ab41808b89014232fc2cf84af09d90c0627880a117090bce036894305e62e246bd80a11b0a32f427182f78a4635d2179cd7105df05445c4406da81252a406d82c1012a03341c281bf0b020da4036879127061ab4177859f1ae212bc343887d11061ee43f18857117a4b042e4810b0a4206b4187839e85df0a54176c37f014d01b62c0838500da167c6b884af317d01b60368c5a84c7589cb74846e82cf000c0b3826284e7042c07381a484c7000c6c382ab197904de001813704c61e443cc8273048e2be2139cd7300b22bea131c44915f104de09b826304e61e4414ad3832d7e19941cd84c108e227ec354851d127109ce001813704c602841c28af917120cfc6ba42638006092c001826315f20e146c2857f06d6167c7388d7a84c704dc001964f04e61d4a09bc003026e035c57c41378006059c09b800304c6584c5c44263870a0a541318afd1afa36242ce852b0c250a561c2826315fa36242bf836b0b3e593c6bb864d0c45098e2d082ab2aea245444b8cb912a22b2a09bc003026e059e3cb8d86826f000c1b4838515f2098c6c340038006059c09b823b04aa350c69a8d170ade35440618b7d022e353c65887990d2508ee57480591a6904de14d81370165059e0018167047652a406d9409058202540a5839b0b765e6c05f8255119a31243618051052a2c1211dc2bd026e09546a88d430ade345a09bc275128605541488095025214846a88b7d026e068a0b3c2bd00062df400181670476069c574859f1a9e1e643d78d3c847735445748d430b421e5c1c4852b096e0c8c62441678006059c0f481a71a9e19ec68b87990706167c36a82f082cf000c11d858100060bb40b38d510daa25842ef871f061e4d02176c00305da1b5417742edb1a60da4461885705d90bbe2c086da85db19ec1d1423b8f221e5c3cc823b1aa50b8e187828e83f31dc416185bb07365e6ca04816f0d6252a41bc861103f25cca139c4c128121a743c285110a26070c29a91c5236a124c8d34255872e09fc1938272845b0aac5b54137861e177a001c1370006045c0d38002830f12ac9bc4141897603742fc80bf0ba1000e00187912d7e1c7c3cc814101865cdca5491e7019a36c41718c9c8283000c3cc814103162ce20a0c0030f3233fc0a082bd178505063cc8b390f22061c716852b049e167cb5f871f27061ab41c2858102823884bd484cd0fc21f8c12a884f061e239a0a0cb390a56167c1c28db10d1e0504473884d10aa206444d8897278a141c24a85c8830f2ce414d81e917861a3c473884f0fc65ea47104003870a061c061973723ce23341769841128652a406d839b0b765e6c43794090582167c04a9737119a06e42a993790a4212ac0d6869d00a20054beb84432dfe000c11642eda81252a406d82c1012a052c8f3839b0b765e6c4a18385098202fc3618051090e0a541e698710b3e08b62a98b051915061e0c3822d01662c8c59c8ad530d2138a0c3c18705da167c15e838523ce2f0c5588bb90afe39c2176c187070a0a6c8f38bc3156215fc2cf80fb0aa5061e1c281870b3e61a4106418783d2167c0c341e9873607a4401873d02ce54cc339418786d216041c281870e16093c26984bd26f2213440c842505da14542988b3885db134c42787e3314e02b4058884d049e0da40d783851c422ca46d2874f2de626ec086883f0c521bac38d41c3a952502406d815f0562024c028965a830f0e141064137826e061cb0a81c30f2e2f141bd81c30f225d6c3cb818706660e146808e131b665b6418b8c9e8387061cb0a82ed05de070c5e242efac2a0e14177988f0b02167c2a985210522621a176c37b0666585407c83850556332c35a856f2b3633d42908290830f061c3c8879704770decbad823a830f061c17682ef03b22cea177d61317890bb61c28b3b067e388a0c3c18705da07640598ad515622cc41b388ad160e088c56342edac260aac5b44187870a0da415586b5030e2b52149c24f070a0c5c10b8863109a215440c8897084a171a12fc0db01ba21bc1628295017e03840a581a2826f16fc21a825f0526030e97595eb018602f409b429385260bb4680812d19cd0bb626982ab10aa225c17686af17610bb65268e1285270a4c68082930b3e479c5b48cff0b0255d435a890f2f5a) (ReplayFast.packedGroup 6 0x10a6bd48c1887c74b2c51143df83b22c5210ec387071a2bfa02dc05b04664b7410e42cf859e14342264377aa3e62521adc3ff25390d0602191f285871e5c59d40f7851603da0e2c3730b0207120f4c07903d1072e16181ca84bf0f8c0f9423ba6fa2af207bc0050246000c11d8341070a097c3cc879709e62af459c8b3b06f6248c1578b230c7a2c1cc3480f684bf08ec0918003157a097c30b8b3a84bf000c091800504760d0455e84f330d20ddc12f84f330d22cac2bd835a86ef13cc16ac79b05a90d0658a823b800a048c001818b04760d043cc83850f220ccc17396c52592213467f985911cd0d061a08391031608ec3c8833306ee373c295813f312e1de4b6287f10f6e1fbc0d8859d078313343da848f14bd0dde3c883331bc50d060c5834104770ddc1c2823b111e5b142bd92c9109a134c677423b86ee08ec42a88970c8a30621bbcc07111e15ec6e740b5816a5bc2168c5811175095e2d1937d09621fb20acc095113100160ac80050246000c12b82d106ee307c1d487991c5a58545dc880719e90ede15a8e2c86ef016459842d182b2375a12bc159000a38220acc0050246056412b83770f320b441db83c104620f3e4038cfe87831e5c0688bc501a2201c43b43b785a21e64059961508c657ac29f95251bf618ac25980f123290dde0ac812306ee0ea62be83de86ef056412b8005024625cc426849886bf380c2978dec84af0564002812304ae0d7c1688b9f100e33621afc2d10f22168c05985bf25d6118cb0a95eb0ac614fc21a8cd9015654942a88d9300760ddc34d835f1b9d0dde6e88dbd0b9e31c2168c4d101a2008a12bc005024605642d1825706ee373c5cf82d126f90dde6f18dc501a2183c6f242578b4602cc12b8dc51b9e336423195eb0d3614fc1b0c0ab06bf027c6dd4257816658546f1415980060d7c0ac879705ce034461541598006048c002835f04ae02cc093837706d60d84c2f8385029e118caf5852105d602440ac81a3061e167c430437798520d860688c11025a30aa1afc003180d0b461bb87d8800b0014168812306c20d7c3c88799066638b21afc35f052e38b21afc37b12460d7a1b0cdd7000b0b44091800506c21e4419983a90f32479c1188cff049e1e4419985bf086a4e043cc8db10b6e0e4406c8a570aba1ab43f0884d0f1a1e1c96088e706a20d1c399810b061e5cca1d4c39101b24df43f9881f0f2216fc19984352702364c66c8c6f073b093caec436186f21e4419985bf086a16dc9c0937d259221341b0879919fe239c52b830f0d1e1ab4093878d0d8e1e1a1b0c5971b2633641b092eb30990d869be80d9049e0de43c883330722168c0d894bd2976042c6f1874f06ea2c5409e8981131d077e0d89575121e244c48a881f0fea077a002c12305a200141b0839d26fa479c2d187ef25921f8c47f884d116e134c67f861b16d223dc677439da97a0d841ce835b000e1c2a1cec57f0af638821b0c0d106bf185c9be92c9109a140a1adc0d92c6500161688123000a00d630b8de4800b0b4409180d1312e0e442d180d926fa599c3f787f3259261343f188ff103e22dc2a894bd173e62bc0e281c71bc64b8c47b8d8f19a623fc97196970c521d3c01a83910362093c05687c90d2a09ac375800485a3000c16883418f220ccc173cc070f3230a2168c1230006307c17382d1180e167c6149847183214545a342e7a97a301c1689857052a0e145ed859f18520dd42a942d1980e034461582ab17b50ab62c0857b16850a562bf857b1835095e5ed8b47149a304211dc3852faa2f6a10fc5230353051c3bc412380be342208cc27f06f2049caf581e103ed027e25985f680bf017c3ae833f00062f94692812300be34f42d183870232027c5be41199a7a097c290852308c6350a04fc36b0a2a0e9202fc1230006017c5f28d4f013e095c6a1409f81a2349404f87971aa1027e06881d70b46148469e8d510af614bc696961501322df404f8d17064e056c0d4810b25821f843f192c9121622e40ee95f3092e0d7a04fd61516fa0da469e857b1aa2075c33b835f013e2134bea8cb0813f168c964890b043d017e001805f17ca353c04f87910666627c6928d431a6a0e1c3cb8d51055e345c07bc1470dd9027e6928d43013e15ec69e409f870e168c0d896332032051c68b82af1aa234f43a8959b099a1274a5b405f80062f946a785a309e6048c06889e91a4a34f46a883870af61e5cb6185cb2c66406445c805f0fc658545be84b72582629c07b89ff0232027c2f842258b0215ec5bb412382463422108c57f0af634fa091c003047601b469281230daa0b9a091cd2515d20d041bd89232e7a1aa42ca84c1036e031ca5d96390912048c15682b72a52115c22a82950422024c168839d0cfe089480a8c4886830d045f242e785ce2f921a0c17916f908ee3c8823b06660cfe69287991a9d0cce1bd975a85cf353c12fc57f076d01b60ec8ae8800701b40018d2483f3013c3d6406d80da000c6b141c387ba4a420b1c17f2a9a10aa036c00300da070c0b141e9802a52acb7e41c3822e0954a0494a90272033466c8d9318de378c127838b042e09ac40d881d11fe20d43db81c3061e1eac17341c381862e7c2c0839b2c82375ca0494a90272070c3c896bf0e3e5b046e741c381862e7c66c98cb2b965a5c37e825f1b89058e0368003162a))) (q (ReplayFast.packedGroup 6 0x22a467142219c2e093c13988f31b4908367128cf31c0e621c27141b5801204bc0a881c11a7a000c2cf960f260e042c05588ad041a06d423188ab19c506d60da8da4841b33cc0da8da683830024001812f0b3e054417081c108c6096c004812f0382118c170857b0006167c0a8960f260e042c05588ad045a083467a872b114e339a106c22119d507061708009000604bc2cf8151049e0dbc0e0820d08d61ad42508daa88d7621c23541c1849e15ec29181c108d622a44798d9e88d7384c219c0691c710dbe1708009000604bc2cf81512c1e4c1c08580ab115a06d46d5857b0a4636cc4548d9e85c30024001812f02a20b846a185231a6a0bbe0348d4e85c30024001812f0b3e0544b079307021602ac4568d430af6148c69a82211a2d0a76694851b1a3909ce1b28311036638941478e0684b715ec12d957508ee243c25788ff2b7233a212dcd0300d233aa116cccf1152330a110c4af0b8e22e4414887108ce1c4a106c31125a2218c23a8e308383148c2bd8365062206cc96888631c2a1b0442a41b5849e0d94188825b10c61c4c42786fd101e5d8c504415380be32f2093c38507122e02004c009000606d41b781af02a6250cb9b81271b4633b469d8dcb04f20e2c18885ef03821e6c70c4127836a16040a980092952036c4a1805f024e041414e412780065cdc10681270b3a088467185e5198908865268e02824f32ac68881271a5d083602f8104836b2ecc0a9c00902a6000cbfc87e3109e5cdc4a188b90c8a0884a5480cd00be14440828dc082a700244a180032e6e140c2bd800900be04142524009836a054c004820d045a347c2788cd2845b000c1b78d3d25c2166c15586b52f5a0c7461b420d836a4b842cd964f02a600246a08dd3070a08b20dac153001206bc00182e1041a374c0da8d1e841b59041c081552c8a167c10684bd0a4209ca170c003035e0bbc6e98d1f19a6372c1708d8e85df06bc1778e1b1b4633b42198d3a85df0bbc19a8cc50556344219ad5670fd21922177d8d30b3e08b6c43820c82a700245bb8bb716ca0aac5cc412787060c44b6b40098af6000c09397f906de1f843f1890b109e22e411680090c8a000c2bd846b066a08841d192e102a60c3c18e859b0b96148429782ee845b049c00197f90fc622e442787e11216600c1b7857b045a593c23584ed1a4a336c2398de688d759041c081552c8a593c001864907461f7418785a12b7a5b2438f85210d1206ac04a85f8845b000cbfc87e311721914427980306de15ec2cf85cb0a4214bc116833507460884187831d02a60bbe0d5809918f108b62768dd88443192468984d3198d049e093857b0b3e0884b2782ef04590886093857b0441049e093822d173e59041c0964f00060d9402f82e50746213c5b487e30e7e0aac5be42e586222e4a116cb9b16f22ef41558b66824f000c2bd805f0a46133432288b71172230c48587e3112223fc42b95b9024e4b84254815309820b943548ba1178e08b45be42e58ada158c2b5880509120eec05f84e9050a11aa093c4f3024e22943bb84d317010a76701940902965cdc001836f035e502409c94a9019a16ec3ab81b900be334c68f8d8f016e093c13c838b020e37443cd8471014e4e0cb5f84590d5a1c7c37b86870aee21f443f87670fc6603c41a81c91fb20a74172451180063354ab095e70fc2376499486870f365bd2281cb79171e2d9c5cd836d06224b442f7879b177512962cf9409027252a40668bad0757148c25784510b8e22dc994889b094a5d64b6041b3862223d2004c1b31bca0024b23964f019a37041d58d208013000c0d785030a2233540048ca68a23194cab087e11216196c4a945039b1a334468e89332ae906ce6f280030ea2148c2ce8503036611da281cd1d0efa329a179c2f317890bbe2918bc50a220bbc27884af16e90bbe29188c0844308840018bc516fa0bbc5b18b67001300241d542ef88ea194c28186b52aea0eac48980cd103e5914177451196c622a45ae42218006148c2ce8221114a245448b889710ae171c28884af16c51446257850386da2dd45cb8b8d06224e42110cbb116da2e545d18b81062212bc110886285a315a471641b585a206d2239c473000513c612788f289db000c1b784c10d5213b4970964f0952054c2b595b3100a02ac05f83bb050a0424085984303921f843f2890b112613c4aba8dd30f96376a278cd1f0f963482276c0031a4a379466c8473835e55d4487872f1b250b46669872f1b1d088623985c6824f08845b340b5851a631499880ca80bf0a2c002859d09e6000c02f8503016a622c14a84ed0b9502d628182d105160014279805f01ee1444278830108c6148cc218127125e12d45388e211c0602d46d244f1851613c2288d74d30e1140e14580030a060b4407b9615168d140e168828b00be03dcb0a85030af61e4c0038b648a070a2c00284f305a203dcb0a830109e10b46145800509e6000c02f82d131163a24276c8c310ae2f6c2698c0685a30a2c02f800509e613b41688007308513c645d805e89db0a2c00284f308c60b4614582d100bd12ee1c18bfa896f024435897e084a31664ae686a104a112d61938118893315fc2bd8cf0892b0d9c9e8430186022ee2231ccf50a4633ba22ad4292666198c2254449b1321a0a221c5290a4637c219cc3391b9110ae58a87991671) (q (ReplayFast.packedGroup 6 0x2cca0f4c00901ee02cca0494a903d212bc07580e70a3a1b0c028987d04260612136c57d0012052c57482ef0b3a00242e688c310ae052c269826c80db002403642f582962af2177c14b00120b8e2578b2285c312bc57042db8ca634a41c58d9485a3036469442cdac9e0ca442e42a786ca56ea0e1c57f0c09016e29481c2806300c402d42a3870e0e7a14ec38704090a561b987d6846308c45cf429389e622c2123c38b0739069e0ba8246822f045c0d34273b07a5cd2121c5210d4907d62c288e283b30e1c13941c186ba033a0dac60905e9062e0ba818a830f05d407b40058516001206bc17501ad052e0ba81d880b3116c02c402782ea009a047c3f9011d043e3ac81f4809b0a340d14009809a002466c41079b9e0ef46dd4009820e052c02681870012610cc278c07036a0a642d1810f1bc5041e02681870012017cc5081b504861c5c33c91c7020e14fc0e085a30525070660481c117f9041e121804d036a061cc508009020e0a4e2e588b911fe572c6f14243836a01340c3814b2c1e4c1c08580ab04860a646e782951b75090e0a58187036a0134c508009020e172c45c887111224c1c055960f0216375c6e784cd08ce13aa0e0d5cb120a21d448388970d360a8c25988b30b4630020dac04d030e37120a9c57d099a13ac3e08894820f16742d18c02809b041c0268187036a339c0a9857d00be168c38b81c119fe090c6778703098e12bc8de41c18b9622e447f8cff2b7233ba0dac14b020e01340c38ce70afa06d41b281c10532090c9e841c186ca118c9e841b5809a054a083c1b5009b0704026857d0e09013600481c1020e013460c95cb120620ac1498bd2809b013414e42a3896615f41de86190ab611a2026c1c10afa1c140a5960f260e0134055810b0382061c004829918320a5460542098b42082214cd60f260e0b6c0e982cc852b15f425983bd0a5e0a5445c85c70ab6156424f429590e222442af41c180be00240c381c118220e1c6b88e03052a1aac70842958e063842149c70306ce07fc18e82a30676247a0e0c14b2c1e4c1c16d818703a607040268367059a0d7c31e93d08383061c0048c1081cb107c4944055870a2f9a026c187009a015470483b71a8501560c3804d308a039402a85a3092a148c0878e2080ab61141498e02809b03941b381870296074c14a857d05320a542be80e50296017c026818703a60704153879b06ce05d4b07930705b6015404893d1234645b4809852303fe10fa153c36705ee4f4214ac0e5030e38240c382950c7a125214ac5231c050396004818703823044c458c1f01ca12bc004859d105d03960c380090c42052c2579307015616743cd95cd0d2203920e0c00906ce061c02f85bf052a070415387a30e2e47842e28e2c854f061c2fa814b03a60a669e88521078a4c1cb0782db0122131c163844c8383061c31e8009052a0d9c9e898870a46070469e429598421884c4585cb1186215c46d41c186ce134c0e093d08527148c24a41c183822132104c38910c1061e0a5800900be584c0c3820917ae32dc66d8cd32b7223f4964937d194d08260a59613030e00242cf96b506960d8c497811f02160324063805f09820a4c0668de31ac6301c6e787032b7223f448192c91056077419d874303fe0a9a0c3c14b2d6a0d2c1b1892f023e0324b0980c70412168c1c382950932061c0669726852b0e1c2d196b5069624bc08f80c9018e130414980cd07c607720c3c187052508260048bdb0012052cb0982952d6a0d8c497810b00be30a416882090e063062104d6f304120e1414c42d197da048c269884f11fe18743b0429d801230a214cc123063a2f22149d479113203d2139c395072234a212dc7e10fc64f9c964890b062508b6964937d1a9d070e25881c2836b00245ed414b829606d46e741c58722036425886e4836b052c0e281b500be08866b197f9041b1f8496486bc838b002460341c1a592242c1f297e2836b2e7c0a5c1c1029607140a981b519dd07160a581c5036a001c69e41c5800e048a0a5cb6902964b2442688d4836b0e1c0da41c18012041c5a38c192ff21f8c42788de836b046c25e415182a2334cbfc8cb682a31a9c0e28dbf0236356a0a5d37d16f9041e004805f17e1028612781af020d01a65d695cb16d1002600481b52812052ca5485f9024a0254001806902a25cdc4a180a11a7a388470181c10a42118cc2182e3035907060e0820d06220a3c677420d89c633120e0c4e319a501a60018009036a0544b9b8943014207041068e2d1c1201a4c2192d11b5507060da9409000604e40e095b911fa226c3d596c0838300240da80a12e6e0544a0494a90382148c2ce857b027203341d58ce91b8e36841498c8683831674001857b281204e4a5480cd07560702106c57b1a2634c46908d45195a0c441a288b508a212bc34d806909be555a0e0cd0f1a3a120414c8d36836b002409781510b3e06d40e0820d3086628468f88a91b7d083671181c18012000c09781c1041a0884168822100120704106857b0006167c0a88523115255d448788ff2b723842110c1c1001204bcc4381511c2610cc001420d825e350c001820d0a460bba106c1511a6907062bd81b5001204bc0a8960f2cba047c2fe98430382379445898d88383348414e8d0c836b0024001812f0b3e05440e08d3d036a6114106822108c6) (ReplayFast.packedGroup 6 0xca5494090e3e1ab40668139022e02b429184631b4a34f405b9822822f21446cf40ad8b0212bc056405989e62d1cb9b813716fa2eb41c284af06020162058c00b01621e4400e800b173e13ccc218c070b02045cb5f9383295250240a8871f0d5a033409c87e1015a226c25796c11b7d02c609b8c06815b167418a40598b3a000ca048139295203349c186ad2d7e1c7c02c88af16be2e345b8824f08a205b202cc83710721ee445197bc802b0054b5f400b867e002c00e81a903020b9c1c3823106d21e642c084c10f2201646d8937d01b21fbc3f992c90fc6207c42681c7015633fc0da8399049e239c9e2826b061e1ab410a878d050e0a24ad94059801600740c082e704620da43cc96f12592213413d8c9c80170cfc3c8801d00b20b9c1c882310b0216742798cd9315e093c10e937d0fde1fc496487e30f6e22dc42c80b1015a610c2e4800b1bc5051635684930c4e1e22005c4f330861f8c0d7859d0e9e070429b87c91b9e050c0a284cd2ff2002c52f827d091e1bbc280421d867e1e4400e805905ce0e441188581035e13cc0a396f10fde1fc43db98430ef2378c0e0c59d0782373a0d4c01d046206a43cc84d10f220cfc02c83cf05cd06a600e8231035e134419f81a905ce167415280d926fa1fcc3fb8de30f721a7c27a84a2835300740c0c79100b1054e27998430b3a0a9202cc059000504ce6688d5b03fe31a2087cb61170607fc5a8405985160bb200ec79100b238f400e80d702660b0c3c880590266043c71e801d01ae2c6456f8b0d0afa0b541f44133821e075400e80590f2257343508e3d2dba13cc2df85bd0385043e02c87911c7a007406b81330586043a099c01d00b2043c3cb8c2b2c1e047cb2e80030bfa1e5c3c896dd1c7a573434886fd004636ccb07810b260e02ac0c0410f980e01643c88e3d3142583c08593070156573434896dd0dfa043c68e8d1f08de148c26695c2821f016400187911c7a4c1c055801d2b9a1a44011887706da093c237881710f1007602c87911c7a1674087813301ee062c117821d003a06a40a98af504c62bca0d4c1c105c22b7410f8ae282a704cc71e818b2dba1bf40a997c304ad054e2ce8b0104c62c0a00ec18b09e607042df801d15fe0b540d4410f80b21e4471e95cd0b321a44b6e863b0dfa0df40db859d2c2a4c1cb0780ab0d16042c1178719021e0e640a9826f04ae0bdc6b882a5024509be2ce8d9f1a2e3694131c5230549054e6e284f33086054c6e742578e265fc4b78422f80b2583c08587912b9a4c1c05582fd1c7a1a44b6e86fd182208bc5ed826317c908be279988b02a630020b6d38329521ab447540598b7e016421a405b8e06139a02cc05902ce0cfc173839100b603dc21596c5259221340b68799077e36120b6c2e7072210acb6287ef1122358c33c98972c52373a02dc05b00b2059c173833f018e52f4b5a892f05420d241a3836302da1e6464e8d8519fe4df418e88e882db033438b833f09e61e44c21867919b2471c1278193033e05b46c981b52f220c0a0b6c1b1028e60d476e898122a1016e02c816705ce130427987910b7e08bc07b842b0a965e9409f816d036a0f9c02d8dbb0f3237ea117c33f09e616fca5e854308861c5c8e386790f3238846fd857b04ad06a61c681a880b313441178059085508be268833f0b3a1e4411787991c42148c13782e7054b15f4472426f80065024b5f973702721c7c6d896c1262622ba117c22f098e134413782e71bc60cfc06c81b108a215f42ce874f1b9e133441096bd11fa1fdcc1a8d93096a19e4ae78cd884df1344257833f0f22000c9c180c32e6e52a43568cd90cf21c5c6c980cd0d0e093c1b68faf1f5a0e2c13c8849110508be15282e709a20cfc24580d91bc613cc137857d1b760f74251887d10e222441178dce854b1e44a0496bf270652a409c871f0d5a033415242d5895e062c58642a58916167415288a10f721a1c25383dd1b690a96152859d0a0e5b041ee8db6845f13341de85732b4505b60b683c70656453a0a6c14d292d070eb0a863b0b3206dc38c86f308b2005c00f82fe830f584c06b408b8116070c11782e309e60b540f4808b0386061c6c242e38a5616742bf85cb116e4b240c38d63030e63045f842d58116070c0c38d870116070c117818705aa15ec6ba42d5830e22745f8422f8006070e03682d5045e15fc04581c302ce23142bf852b0b3a172c461885704a6137216ac22f0afe022c295859d0b96230c42b89d5173e13741c28b7c84130c7c104426d921622fc5e2422f89e6070c0f48de3011613cc0e181e9045e01b40b3826c845f022c27981c313aa07a45e1421380da5ad41b1831f04120844155849883870a2c04585bf0386084c3d1822e84db175c614422f80122102109d61300d9070e04589d5178a2df45b482ab173d022e0048b1500122ba404584f3038607a4004812d052e2af20f4c00905a9022e00480f700da070c2dd839b2f360fbc34e8051011608bc5828ac6838700245748ad516760aac58a412d80122ce2036c00907be00240a58b23025a01b41d4812280db04b4004806d02962ce417181c280db002405982d5025a00240a581e9025a185c03641e9964e0ea4576412d80120bd4004814b162a00240a580b3025a2b845908ad109a6215444b8645163d04b6004814b016607a41368ae5025a))))) (q (q (q (ReplayFast.packedGroup 6 0x30642db817b0a9a04e428c873d1b490556002809f025a0f540aa831f02ce15fc00282e91c2d059e00298b682ab15fc00288c51bad04b604f80b3025a30a4002815182ce052a096c09f1bc60c7c1b28005281608b442640c5870e12ea02ac38700a902ce04f80b3018a00141ea857f17660ecc69e410581b2612a068c0050115031600283d51b9d02ce04f80051bc661c45e189f3070a353a058c0050011027e0028009013e01b456a8b1515d2134c42692c902ce08ea04fc00500122ac40028009013e600c594409f800a04b2049c1b104bd01861798bb880b70ef402d4023a7a655440e640138ea21d3c71c400bac964fb2002c00b0f2216fc009843500c21e5c7178005066638f4bad8d8710ee2f141a3802303822cea011cd872c8230ac6a8843d063a327a002c01300c21e5c005859f004600146c3402380c21e5c00987910b7e10d40058e2f0046024c5e28e232ff21f8496487491bfa027c615937d1aa1027e03087970026002c71780b3051605541664093816604bcae68299260e30ac3488e231bfa02ac2d1809e80c316fc00984350f2202c41998e3d0112358c5cf86fd01a22c54b2f87e51056193c6c980130b7e10d43c880b11c7a2e7c1998d6301a22c54b2f87e5112604440058dd70b3e022437e85950d5213046e78131309a54440e3806112ae11046dd84cb07762014241848708ae031405f809302d20f8428f84470d0219b2068cdcf0016004c6eb85bf086a1e44058975b068e59046038e3d173e0ccc11040b1801602c40028d628163004c0118de50162301c16f8d248163004c6f285a101622e7c00588cf0046375c0aa85b903c6373c69280cd2ff21ad437487e08163002c46780130046375c2df84350f22573414c93070d220d846e7401380161e4400980b101a20ccc49181371af62fc41a38cbd224e09c409140d188e2041406885b70166000c0918bf11ae2070c5c48807197904160028d7a80270544005879105160414238818b0982248c4fd81371c7a1aa407c83472c9624e405582b903ba4e048938013040a1ab431a80ed06524f546248a571875077660f8cf51772235cc64418b88e20d940c585b7270202cc0e1894304a608140ee8b7d1a7a345cbfc831128ad07761b2937d0fde1f8c0ee97f9121236920eec36505ca0772102cb4717ca2fe460c83112ff21f8c42788e717b5062e0c58e091662081460f88f12b9a4c1c21d86910f7d0816b5f97370e3e36ac2f99408820b05443cc800b0f2238b49c0833f1b620c4467f8105087a0b9a082c1510f22002c3cc8e2d05160d949c08db10622081467f810502ce10ac2aa8230840b05443cc800b1c5a0cfc059894305ce07761c283f082a3002c0a880b103ba03446b141dd800a357a0a8c00b0f220a2c0ee84711bae16dc9c081510982248c4fd8e3d0d520d1cb25859f00261e2c49c86030c6a190c32080ed06524f541678b5118d6071c63341519bae16dc467894308e20a2c0e18c07173e08340a841dd8f22002c6eb93811b260cfc9c0828b06522114ba18c6e8163001405841c3adba070cae641c789621f420ddc0b70d4e06ec3f38c9318fe21d416b41bb840a07fc19e829483030e4448d4027899a1da41de84d910f9007629087408017002c3c8802703020ccc00e8ba90b3a13cc0e38797178a621c0dd41c780161e440138181066600745d4859d09e6610c5cf81bb90ee1e4419981bb00450706b2f831f0fc6213c4738d508303060400e800b0f2e2f142c08d87004e167427987911c46621c39f87410fc61bf445c85c9011212bc01141a98c0e054c43441a7852637920c0c027003a13cc3c881810b2a1aa43b586fd3086373c5cf84cd12ae358a0c0c00b10ee00740058b9f1b9e008c2ce8de50ea21df46b1416d8582078a02cc11b00b1045e08d83bd00b31bfcab040278b7e10d4005c01d0f22016401380f7001605b41c381170b020604c6098e30fde32f43b78d74830313cc07b8af90b7e151cc3481311652046c88a416d81ee16fc27982350a8e04c488a860702a62e0c3d88d5c82a7044408a8b988163092c6b1402780b203dc3c8801d00b202c40a984f30b7e151c0988027026e2af43d88c18804f04c427998690b7e151c0a9859d004e2c8c5948af902362b5475f877c82a72d1c5588137034d02c60588059003a08c421582e730e2000c19f83850bd905162668504815b332c05b8d9e80b3002c02c80ad0f22007408b858109e6051429184431a7a131c2318153148e629a0a9c471015602dc701975b0d520ccc49d89fa828b1e4400e81170b020e1c238859d028a5d6c35484c1066627ec1a386fd2c9624e405598a70fc21f94964889303ba036469e8123099a28620a4d37d1a2d05163c8801d022e051415781491c0634d448c8d70829316742c084af054a172469e8149024505163c8801d022e16041c3826f028e1de4b7892c9109a0da42578d3504f6321208bc4f301f20c045d984cd16fa1674152937d175a1fc4964975b0f6e22dc5b483470b92093c0a28a3e815b01640058791015a13cc08b833313f6358c37e98430e82373a08bcdc502a63492056c01d173d0166005801d09e61e440588059015a0ccc4fd813717e21bf4c458741183102b63c8801d001602c402c84f3015a3044c45859d17b616040dd40ad8f22007400580b100b213ccb5f93832e6e) (ReplayFast.packedGroup 6 0x169c264801b2b2a1e842a08c1901121df46084169803a02c407c84c9003656543d085410112070c0b4829d037603f462441699b0e03f468440f9978a2d1c5be824f0362169c3a884c9003656543d085411766022449a84cd175a208cb5e40b1803a05a40e084c9016230a46158c190f2a600a058c0b10f2217a429081c5028a03da058c0f9016238e207cc0f93006388a0e2ce3901fa353a0e1ce1301fa34d20e0c1af00262fc4b378d851b0e0e1c2d4858d02f3222c964890b2dee5f8cb6a95f309fa12744234169803a2f145e18b4716fa1e5403e41678f3e029a08bc4cd022d007667a801d005b000c016401d997a05a40b38b69003a05e4680417b904e24da00ec01d1c7230a43cf95d7025a353c708817b1bf50076680801d19dd062e69e801dab421c0c00e418786620d34000417b8b524df422883dd095a036499d41798f3e0bb20b4ccbd02ce2da467f8795300633ba07cd8030c2e34f2058c36503a23882013c4c92b0602c4ac18365004e2ecc5c980f9178502c63c88795025a05a2013c1af0b4e560c01393bb0af205e419a8d171b3e3694aba811b099a02c448741798b4e38446d88d4f0eda3882013c5210a8205a42c681791a2e367c6cc8da50d6a046c0134179862209e4bfb8d3d1be20a0c70141699c2236c46a782831bf5059e00181030b221e8400d8021099235ac096816701131aa4044880509f656ca0b3ccbd1a021d445ed81b119de339c5b485832ff21f843968cf482ab0aa41218155081e102c9414155882e62b20a8d71b11cd052e0018df681cb0d94072413b800636b209bc5410985016e266858500b504b62a0895e81f31c0c2c280f88247000c64b4105800633e207dc003184503e6bcc876081ef1e54711408f8466023a06bc0031a910346001870c81631614381889111fe297c277845d0861027e0018e1c81171e8471e406d849e24c202fc0031bb900960018e328013000c71a400580fa2aaa001c00901160344001805f00da19a442787e32cbe2df402f8025011600243658004804b00940c3808a800b022c0ba800901a2000c002809f04220d94104408b8162022a02fc00900bd022e0048ae880db3494004c009011616840688003000a01b409d80052aea2194487406d801205d404580d1000601b406b80f7122e215c334984c81af0344012800901ae584c04585a1000600142e58213312d01b60028723116d002606880030116002403680b1000a0aac56a40f7800a55d2036c28b000a02c455695750b02243c3f1860731b50026036808b01a2000c002800901ee55d4155890f18aa2b4a07bd575121e3154587406d81160014004806d2c262c5c1558ad68117022c068800301ee001409b83d50afe00940028dd307662eda045c00501a2000c09b80f707aa15fc01280d702ea374c1c284232d6a24bc060869101160d1c4de81f91c3503de012813701a2000c00280f701f2597c3f1884f1172234c6e9859f12a103e607d8025026e03440018bb717460e142cf812c81ef009409b80d701a2000cb09859f004a379c71283850af604b2068c10517ca048c07c8105000a002407b80d10afe0e4c002814b0b4200141ea815081a3048c07c8393020a001400480f701a20ab40aa81670297052c5f6416787261684002965f13e61f8c45c89511801055615683930b422cfc5a1812d1681034609180f907260414002800901ee03445f6857b029714c435a959a81a30e4c2d0800500da00240a8857b025a03440a58c0882a3300409dc6b5027503461c985a101a230540968c02824700140048105157903e607c8105820a0544002815502460f5469e415182a2041409185a3000a059c0b4858104b6597a0b4c10502a2059c1ca8005001203dc036816902f215ec1128211029634ea0bcc3950246168c0bc8b77025a2dca0bcc39502d2168c002800901ee01b40bc817b029634fa0bdc5a302d205e40918005001203dc036812d0296027a0bcc1231a7604b469041698246001452185d70af6347a0b3c10502ab00140048ae882a30414012800500122bb409185a31a521acc42a889712a2350209bc005001204da082c0050c2e0412096c3650259052e26080c70d52271c1be89272e7a17ec027964b2a22083c0fd83c2820b00141c8800901ee00940a88137020a052c6bb4151800a0e4400480251632374c0a5c57b0a62136a082c0050722168c1b2831f020904de0128b3a825b001431240fb804a16042bd8bb681f30094615409f8246001456f8d2707aa347a02fcd51004b001402f8025000600940918bf10b46027c002808b00da130401280f90afe0dac07d817902f62e246bd8d57018e165c2db880327021cf435f80d9038a26f424496331ad20f342b884570a4205a428c40fb800a00240128af881f303e40128d8481f3001400486bb03d1027e6b18025800a05440a5809f026e001404f8151025a055407c828b02ea04c418f83650b3e03ec60c8115004903ee002838702f203ec4304155825a05440ba8b9f2cbe1f8c45c984d0b02001436d4151800a00245948005001204b45588ad5162a5fe43f1884f09a62ba2096c00500da584c04f40b3a6fa2b8a04fc12d000a027c0a880b2825b001404f812d07aa02cc0aa8dcf04a600140a580c7063e0f541b8857f0b2e0e8c21188550d22225c2cf82f10b9a148425584890ae2)) (q (ReplayFast.packedGroup 6 0x3142035c06b2f024d940b54019835a05c406740118022006404d43c78cde198c13940df803e006406f415582aa11340a543bd829615240aa43b788ca491a1b4c14b06d223e454f43b587ba052a0a9c17502a5080638b8201035244a2088c1112cdd0ea659d8bc50fb6388a1adc35b06ca12e458a435b87522b1a19fc37b0f425d6a041c08302950c4e225835b02950bf6b6f971704e50bd61b090ab08be42b2139c447067e052a0fcc3bd029506ee40787e3037507be21b97a680cb0c643ca838906d60bd453b80650aae0bf413997ac8297052c1da8dfb0b2213243d095c51bea37c426683c71bda160c0a583b51bf61e8426481ef1bfa0edc60585af036236ec0fc875123821144b5e88430fee243c18943b599c20edc60581ef1bfa36ec1da8ded078f07bc6fe8dbb03f20f1a1dbc1ef1bfa36ec0fc814b076e34b46f680211bf60ad467041ef9b760f3c6fd8ce1079a37b434d814b2c3e34b40f78ba4879f02ec0a543cd82961e7c0a585b30f4d0f1e0a583c72bae37f21e3c3b71816185c69643b78296293c696879f1bfa0aac67041f982961dd40fc83b70042302a1dbcce101fa34b21dac795070e162451e436986d20ed48968417225d0ed6208840b2265086e99f80170032086a1cdcc89188630d407e8bce85ff541cc6641c38eb6070a160c38905fd0a6e09a81a484e71b9c34287290a49080e1c9891d0f0501ce10187010d3201ca125c7a10bc1072e160825681a30a4c10b820c81471d740df829b049609cc2a380710f4603442f58435257501c61bc829b0eae50241cd807102de5c0c35181cb01461a3446343b386d60dd41174071a81201c4a544307842e0c1c989976c81bb16e406e976a84bb23fc40783750eca5d7c12e40878122021a1adc3b3076a0d6c1db904c835306a464e43c5822232f21e1c60332310f062c881028353323c3818c5a82a706a40a98b828223044408a8bb287470f44b82874c83f337ec3ca8dfc80d301a45e141e983d208241c981f883d30e241c281e885ff0d9c3ca877b0745092e17f824a877f38940bc8bc6806b301c01a8d24876f0ed41fe9064876b0ecc1ad841307f6413a1adc417082a0d6a1d9c65130d610642019292875b1594a6643ab979630fc30b8c7287530d7c637439d919240ca0eec13103b90cfe19f865710123a721c6cc111b8a2eb442d8e0286fb450c806817722310dc68a08177222d0dbe1b791690c5e456a1b7c6330c62467a1b4cfef1fe610247fa436586460c6c6c94361a496496c23090ae86bf0c8c18c8c6286bb0cb415f434d9bfe366c3958e06868b327c64a856f18c50cfe32b833f08160fcc827433fa08a0ffc93842a9855208241c8825a867b03cc17893ba8677159ca4e4333804e19e2198c58f0f4e56cc2b695b08657159ca4a431f97fe372468e8dc11882363218ec6752c0500be01795de862b06146e243118bfe5c82180d61905ff0af406742fd87121a5a17bc59113090bd62c689f285e7040c01242f1812202540cb819d01da039c1144145a952036c27b8943025204940a241a79162069c6ed42ef87ba2e9a148c53d05210bb61b995d504c10ba636e901485cf0acc0114183a31640340c1911885cb0b1405597d885c7616c9f642e18412085c14142dfa55e4324230928a810f065404342dd80060b5e1b595a685ab0a1c18b8210859f0244a0a42b9a6fa035a019c40b00660ae2166d1c309f246a2161c5ab0759000e0018b2e8207000c08140cf8006033a160c00310d50ae6001885e855b000cbb242a980065c62153c0032e750a9600197128547000c5f1429d80062b9a14cc0031c190a560018d148527000c5c8428780063672141c0031b2109e60018e2684e3000c714426f800638aa131c0031689097e0018bf684b7000c60242578006370a125c003155d090e0018b368477000c59a423580063322119c00319f508c60018bd8845f000c66b422d8006311a112c003187108860018bd0843f000c630421d800631b210cc003178108560018c9a8427000c5ab42118006320a107c0031a6508360018b7a8413000c6914205800630920fcc0031bc107a60018d4c83c7000c38e80ce83bb0cbc1da81d1840244320e6c07900d6111a0e3d51f088d07163ca8bc4838715242f441c18f3e4e020ddd753039106ce29d85b108f5062e3c895c482f70dac19182a282f30da4a2b97a882d3000c5df41678b265b9a0a2c02700bd045e0018d15087a332207cd5750fd20a9a02dc5a707121d440d7858d0f2a05e2013c02d003b009c2d9801b004e00741bf816700b6307c5dc8d7b1c5a06c41c395d71a861704704405b86fe059c02d80f9099250943cf95a12bae15e4129812d0a4205147088e21022e37ea0a2c1af031617040a28e0281f33614aeb8d090f1e35c202dcb8917861e7cad095d7025a14845d68bb300b62e92013c01d004e38bc5dc8d7b035e03e460f95831b56350c397884f0c9208640108e2c81f338bc058c0fd1a85009e05880210162560c00e8367002603e40d780271b0e38e46a88db31c46093c18882792aca05ea013c01d0162560c07c816903661e445278026836716d4ac180272b6a148419a8db105ba36920b4c5b52b0659bc6c28d571aea20ecab38d711222174c3db95691ad103e61b38bc517122f0c5c98795036502c600e80b101f205a45f88c2b0ea2) (q (ReplayFast.packedGroup 6 0x17c03882ad01a2028c16e80c38d360a62051c10500be00940048071005a02fc14c828f041900960048071005a009417983b301ae095c117825b0d36572c48282091026093c13081cb0186028a06bc2a705e6027c2c28071054a0b5c0bd8009053100960828025001201c417980d704ae0a0c10e95cb027a23f206bc2f301ae0ad416a40d785e60dd41278391051e4e441088287109a085c40c80d904d5009608281d50012027c03882f3045a0824001820f052a161418b869b05ad0026081802500be06040168071013e002406b838507660e9442787e302d25ea411d40d7845a082414e832301a20af410640d1ae2a5ea2004c0d7005a03ec09483b30982027c03880d1028a09d40f4805f074a0024426872304dd034601680fb021652f41d9807100be0e141d28297109e1f7c1314009824204a408594bd076609540a285f9024600245b480d1052608641278108801352f409184cd0b0a00240d785a5070a1d3c11195750d6a08d448789111226245c0c487e311fe210c436881f10ae12440e49697093660ac9c880ab0d2208e411b848705420eec2054123844a084c10f8215049e06bc16188f50b8604262d286b50e56080a07dc09f00e20ecc01684c1297a0414127810902760c9c12a80fb0722017c2c2819502d10426082807100be066c165810910c62134091890b103255d412394a70011066e14b80fa832b26ec1d296f30d22213c37e82e50375060615e802c82f71a6c082416bb1ba46ca0a8c5a5036207cc06c81810fde1fcc421881f093a091a095c1472e9209ea08cc11305d902fe1cb84a901aa158c0f292cd02ba038c095407182060094081812300e205a421a8791017e046408184350b1a62bc3c880d7020a03ec15c8a57100e1fbc35682990fc61304bae81b51d8e4d84ad98735051104660da938107de1dcc02894090d3a0054b9c82f901df059413940bf824601c408480ef017e0cb40818123021201c40b498af086a130408c82a902a2039cb8090d322de0b8406b8269044105468c2900102a25b7c8c0803323161b4cb4d86152f19054663a955f27a9046626083ef0a3a014436188cd02ca121a077c103024610d43c880ef098204644a183b107de147402886c328120054243831303320592077c123021201c407741198206048c038811900bd04f640c80d9048d04660b498af0246035c09d827b01f6213496482b880e300b4038830f055a0464084c2a700bd01c60168109057a01c2084c103086a1e4425a8771270204246f18205046609c41218367041504261d9805f01f609e4105823a80e3017c17983b30e9e00b41bc8103086a035c14c813b020a162434d824f0212033c196807101f605ec09e884d109e099c13b825c8213035c082802d2bd602ac0a840ef85e602fe0b480ef01ae0e1405f40ef845e095c3c78208817f0a64b6c8104817b1a6c00d8ba080ff14f400e4045808a026403f81950342066c048959309920eb404680bd017e1b5c1a1404581320424022807f032a06840cd838b099208a4a4780ef05c6306419284e481df103c8d491c307e64662074c0e90802101c8da40e9a32e0f948ca40e1846246da043d1cb2346101c8ea4045810e01fc0d0804502d603a407080ef2b26527c368831482d7011404c824500fe06540d0816b008a0264122948f010e01fc0d080ef2b2613246e086c5080a19720b5d48f02d6526cad083c2808b0264122948f00fe06540d0841103fa05ac207804507a631941e183d6882309146eb8087813201fc0d08245291e021cac9440f881e0ff42039192881f469c1fa9196810f021c03f879f081e17ac1938026881f01fc3cf8387010e06540d0830f02d600040778027064e0184206ce092db233d218ec5650cea556446c42cd81320ccc0468717059a4a841f29296859b0fe41fa927c84bf0ccc38b928925720fcc9514249874201a642788ff00d109160d08195013201fc07982298b620eb4477831c81df01fc0d084bf0bd256d42b580910b1e06540cd80bd02b202fc36b93fe817b618ca4b8328810f01fc0cd8593039e0d2487881a101de02f41d68086821301fc0ca81a1033616d40f283512926025407485f9075a04220fec2cd2281045e1e1949a80ff01fc193802c80ff017c0cd81a1032a048c04c809106525c040818095061e01fc06b80f301da039caf5822923ce07f408b825e83fb085c13d885310160924122867103fa43741f291748297106c0a5440b883a052a204c4110295101e206814a880b12b40a544038816052a200c40902950206040814a87ff10140a543fd8802052a1fdc3ff02950fe61fe814a87ef0fe40a543f587ee052a1f9c3f502950fc61f9814a87d3105c0a543e58826052a02cc58b00b10c7629e831c812716b404943e382a6181a1d8d73711990b6ec6982da8037006c081438bab2a040a19fc33f02050bde17b8102814f0ec405342d987160b62115c79f04550f8670987951c210f7e1918c84879f0f3c1eecd510f2a353a1e7c3cf07ab1e5435a8c2914ae33fa1e7cd01087a30aa1e6c795167101062c990f100822372151c19d034212da118c407029508861cf884d259220641e682310442097c3ea82a2879b045c9be972d05390afe299814a835b5da415f94b3317605ca0c3c6392e3d05ae0c3897c80f719bc03d85b1265d046e6358b510236) (ReplayFast.packedGroup 6 0x1740a09921017a0374097815f084e0bac0208272807b00f464a40bd8006164c2a48427067a09ca034d64f00c3560c2a440538086000c3c885b500362e7c0309583019e2df45ac832300a501860278b9f024e000c2da801b00c22e045b88b7f16ea2d2c18b858901b501865ac8b9f0006010c3c885b5003602f4029c06910c5010e00184c909ae2e7c00185b500a6038c966835103ce524c26485e909ae010c067819903265f4403f4043800616d402980e3259a0e5ca4984c90066549402184d702ea018406b8111023b5c0c0b780ca8223000c26485e90066143c9dc82730d92047424b97dc81af000c26484d70b6a014c07192cd072e01841c094930272179c0199525008617a4290801b009e035c28793b921f643e41fb8fe681af15e4088813680a7010c00184c90bd214842da85e70af2135c00d8033009e03d406680532c9e0e5cac181e5019e04e409b8169024e052c19180d7169505a65b98b971736093c1c98451080a169c3e3414b824e044209bcbb717622ef4228840505de590a088c0d701b72dfc5ba869b0f2a0b5a06bc6b505864f143ca881d175e2d6c5da8bbb10da101404181f9076a052a030c06116a20c6c5c5406186460c645a74053800613242f484d7009e014c29e80610bd6000205ec317172502e611b83fb2461025e92f903b07f6495a029c0030992185402185b50bce135c00d80cf065a0d6c02996df012e577438b813102d2058c0c1815d231a1d7c37d409780a65b7c1ad832d019e000c02184c901ea16d42f484d7003600cc04b81eb07720d441a3818706220b24139405386b60cb400184c90b6a179c2f480330a921854027804301ea036c2b284d70036014c04b81eb06a20d1cc5c831126061e9204bc32d31360d6cc9082730da605745d64053819e04c40b483b9202a0ac49b180528087000c26485e90b6a24fc26b801b0066013c0dc80e701da0234178949303ce4b3406793ef284e0d441a98397008600bc1ae8b9f065a0d6c0b48bad02ba0f243698111224100ce02780030b6a13149e6803301ce03b404b80992926079c966902306a20e041cb9387065a0d6cbf0816b00a2029c5cf40518006039ca4980ed0b6a1e9cada86d728ca121a019c0030b6a131402780510f4e174c0d986dd0dae048c196835b0bd602e45ac806124be476481d92670066090492696df23f502e600185b52b6a1314074842131e5014600185b5279a131402780510b26135c09b8791019e02e41b380d7017a1ea41d0884d121638e4aba8d4e817b000c2da93cd098a164c01b84d70f2204dc06780b906ce1ea406b83a1109e23fc426890b017a572c70485a7099e1e0206bc35f017e0faa05ecc9f005a384c191889e8173378c19b894f1b89014600185b5279a013c0288541019e2d645cf8367024e0c8c053cbc3038a0922028c0030b6a4f34262804f0bd21e4436e86d706260554a2d96df00a2049c0538b5b190a1a6c06b40a7adbe2c12028cb9716a202f405c404f82fa00563b980032c2250241f795d70f3e587c028875b0d3a568436186e3002a071c13986650d6e013c0fd80a706fe5134162417d87de1dcc00185b502fa06244a192e12bae0456028869d022a09ca0c4c0030ee61e7c0e1415d86c20edc17a40e98282000cb5a892f057a03a40f341418006524c0f580e30795048e2da8397267207940ae8140823b40e492e83fb24a9013e027811c81d3039c033827281c3048c80340a3a5564a5492991528137028c835406f868e4d6a018c0310006163cac985dd0dba01bc1e89525011a17fc07a82c9062501be01880030bd21e4436e80868063000cb27858f03120f0413f85db0bb24e04018809b0a1a143c07091c101d21004037934523a90386a2d80e1061a0c240fc8381061e041c07b8bb52db233c2074d1c10806404a04dc3bb01d2026c070c3e11b89026e0fc8c19020e03dc1ee8e2501fa33c2018c0030bb64e042ec80e10b1e06241e080310136547c9b183d308fe0234c4d800d0dc60c3c48081b5960a321464e8c9f18760b04637409ba32646540bd86c909264672018c0cf04fe0a2c165850d0a1e0004a2d8309061a15140cd913922e2196404d910f2fce50bc15b82b320060dbc8ad8083128e00c46378c85193a0e3c5ac409b819e05dc801806f01360d04c2d933c8337547c1e893670c82488a0cac40507c103a68d191c107e246ca070c0030a7a056c193831d0355021e04385dd01d203820bdc17b032a46641f891a8832b10041fc91928313164c0014181864e09fc0fb83470a4d05ee8d2919507ea46da0b8c42f085a40520b5c36d1ac905a60988200828b14ec0b8413d83f2400a09dd27f25320fdc8304123a36e10248ca4115ae1a0f42082c1050229048682983f120bd0456801900b07ea4012084c53d261900f601e8c62820b04148cc83f7235104161ff84092325040e47d830881c3466407091c281f75ccc305844881e347048d1840107e205ac8ea40eb8006164c2da80f101d623b206bc5e30af226ea068d8c501e9030e1ba81ff06420454381959903e9028e82c84651fc9027e12781f32bb624d2038d6df294a5a6c418405f9876312407e8c9e805b384c71c869b1a01009615f80830fb5002636e900a80070bcc08280090186017c012802d01460954001809f0b0a01c44dd40a38012033c04f8585020a)))) (q (q (ReplayFast.packedGroup 6 0x1a4033828b00ca1644035c00b0ed501a6316863324f500fe8af98d7007e4102033cff7040e1fe43ff92db0f8602147fd90252096219c81940658e2e06a4028cfaf22aa417c94b8fad246a023c93e404f8dba000c06780150a824d8caaf84c900120004146943129a203d405a83012c3e0b1c38b85eb006606a401e8021027500ce38b87fd02c600840ca86788043008493983fb208d00862018120802b002400180cf000206ac00c80ff02e601e4264959300271b741894009819e000c29e85b10002132400d95a12b265dcc36e8009002605540b2839b18de30ec64e8c63193e1d1c5e94013829e000c29e832b01ce03b404c8159045202a4a1398748013000cb03853d2b261b743c884c900ee002404c808d010d00260d5801902aa03fc39840018006004c000964f0012033c14896450652039c08440098066000c2da801b315e000406e964f044e132402782db002605d4196835b001205e41cf916f230a213c3f188ff002a5b6431f8cf101ee5dda00acd2f1b36085c64040098026371400180012c9e05d41ad832d099216d400d8013006606fc0048065002a00840ae869100a10086b6f802080cb0f8c0988679225100861bb82c531720eba004c0030002593c0ba835b065a13242da801b00261c5c9fe8009002a0574c4d96a70289005600180012c9e0cb401981bf0b6a038ca4981e7259a0d44bf697e48013000c2da801b0026000426493fd2c9e0d6c19680ed0a9e0572000c009002a000c0008397267203340099583019e00cc2da80690042339c26a801b07be0f847098179058634ba010c0330026000c0009583019e01a40df988f004201ac033838f00ca3402033c06b004200cc00980030002560c0678069037e623c1ee869300ce32d2035c0211a9e008467f8069070a0084019801300060004ac180cf30665b6419189d2804300840014069800600040099583019e00cc2da8dc500d2006c6f1406980ba01462c58cd91a4a373c05b80508003000c0048013002a00040348541019e0d6c6378d931bae379469283071b9d01a600480150002069c00185b50036378c2f584c5002617a436b91d900c3371402ec69b19b10006004801505b600cc00184c50026017417d80990a8204b422a86dd02aa5b7c2f58001160a00f202ec5eb019e0d6c0bc8001069a5b646774009801200de2648002805f3fe41394009802600cc0df80030b6a0024a4992cd072e017408e80030012524c7fc801300ba000ca928033037e63140768009295216d49668397006e069c1ab81e7292606e41a9802f0bd6006c17e827302761b742f493b93272025c0d683690e2e0ccc08d80b920ed017600185b500124b341a9805d01ea0cf404a8567015205b201bc0030b6a0024966839706a2079ca498033037e00dc076834f284e0174bf08026806f00cc0df80130006002407a98c5006e16d4966839706a2079ca49952502aa0ef49dc99392fa2009a01bc0030b6a0024966839706a2079ca49801b006606fc36e85e9277264e42a480fb004d002600185b50036004c01981bf01ce038c465800925c2045401b802700c21b749b186d3030a0f8407840618b6a09cc189989b03365d5a01bc01301ce232c00180090b6a4b8408a8dc5000616d400492e101c617ac03081a7080a430a004c8cb01c6039c01b8013019e062446580e70066000c2da801b315e018403483e100a6020c8029013200e0fe40044069816e019c61e84050106401a033ccb100cb33d42d38cff18761e5419182d280c3004c0198dc5016e336202ed49301ea00440354053986a310c6448479190d01461278118806f421c84483fb1fbd004e00185b50f4e1b5c02980030b1e35ac16d805d0b6a1e9c00d8033006e0dcc3c881af002601444d08c9f1892318c12786b500ca0b644878913109a1f2440f97ff0741014600185b50036163c6b5801305b601743d384bf00a21b74019803706e61e44ada81af00c20e84426890b103207c40328d511b66093c10b8247084a0334a4995df27720e72032c5ab2aea1dfc6a78d1700ca1cac57496071a85018600185b50f4e12fc02886dd2b6a163c187835b05f61504b03933f044e03ba02ec0030b6a1e9c2c78d6b006e1e4402e8de51a4a0cdc16189130d6a033440f92cd0faa0e5c6c9405d8066000c2da801b1bc616343d384bf00a2163c6b580370f2231cc61f82c32aea033448780f50fc602ac42c4037806e3362029d64f0246017201bc0030b6a1e9c019801b315e163c6b58791006e4b84b03804398763404665822319e900de00185b50f4e00cc00d98af0b1e35ac3c88cb115aa30ec6808323162500ce001803316d203ac26b941b02821b5c01b892f057a019cc794037806633640198ce71962000c0198b6901d6135c36b86dd0282506c01b992100d202f49dc80dd025e057c213835b05d6057201bc00300662da407584d70b2635ac3c88037197a30ec07c8d00806f000c0198b690b2603ac01b84d70dba0504a0d85b5017e03540b393b92d4601e4bcd81cd2d4e071cc5c4033800616d40198043097e1e9cada80530282648436e80e880a700cc00185b500861e9c3c8804f00a62e7c1b3805d16b22f145c98223177101762da80612b69014e00185b500861e9c3c895b5009e593c29e82db06b62e7c1b383a104da2132021c0330006132402186dd00a6) (q (ReplayFast.packedGroup 6 0x55402580cb003e00840ad829a80430064007801501da05540258313005a055200cc015001e000400c80e702aa0c4c01080e700020934016402182b6069439b80df0269006607a8099008a00640b0815b291d006600183ad003216c46484019813202341c58015001e0264166825e801f003c00ac00309924e12007c00f0006164c0118015098a11f40aa83130b66074c03d801903c200dc0d5401980ee03d48789445024a1c5200ac003084e13240aa400f8006039c07680f3012a02448118015065600a41a580a88017000c2648003019e150400980090002006401d80cf0012004c019803d000614f400781570032150401780030a7a150400588f900421b4ca568332807b000c007803d0006175400d403d80061e4429e8027007d00ce067800900260064001853d0a8200cc01e87910baa1b741398427004e006c01fc04f1bc61e7c0ec803e807b033c0048013006600640018541007a09cc00586c90da652b4021961f004219e40d4804d032a01441f883fb2091014682a840324e90136139954d22be013411e919507ee494494d819f2cde0a7c898404da0b6418c82e875f2cde0f740ff86b51a050086010929720be0fdc93e40438006033c2a0801300120064019803d04e6002c36994ad2a9a14f40348333004201448af403d80061504000803b87a654940de4033800600cc2c985410a7a23ec01d819f039e55ec2a2403b8006150429e88fb2af60c22019c0030a8214f40198019800614f42a080e701da011404894c5032e0674046867d21e2009c08780190a4e0e6401d817b0616040a01dd35f022e0c2200cc0030a7a1504076819d21e2009c290804d01ce0d6414281590152159c2b6833b1ad6006c3c881d9007e378a009c009019e004c0488019032e06740c04019812203cc07680e700060eb4195801902b221bc0a64019864e09fc054835306965f840c797ae8027033c0048003060200ec00184c9000617a400983270356055c00c812902b600ccb24802d805a0f6201dc0cf00120c9c13f80030602150429e989b099201a40218273007a00ec3d083ed0cd601ba021c541064e09fc021806b0cbe01be037831080d70c9c13f84490d060d1cbed8193060501a647d83c704e65054a4580d0807701d4068400f832607848784009819e0024007803b000616440d0853d0a820ca4021837b074613243d0803d04e5019605d800280871b74761403b8086033c004800f000614f4187800100760184c47806500d21a6c67a8c3b19962f6c1c185a9025632c2034c06100020314033cbc32db233fa032c0cf0006003c29e8009008600ec0308001311e382443d8d35182216a46cf812b190901860308de28077000c29e81990a82019401d8b9f0076375c6378cd91bc616343a78d931b9e051c26681511a4900ee187988f070e00ec1cf884d109e4b243f180672d7202b4b78840c80cf0e1c03396f11c165b6467b4067999a5b646d0403b97860e1cc4780a717722ecc00185b3070e161416b879116b22e4c5d68b7d0076051c0fc8217229a5c148a44065800615040008c1900ba2d1c0008bd317b630445fc81f9016e2f94b13880d102a206442587d5048e125c236405d8002301a027c0010006306403f8de316822ffc5eb95e717d5010e00480430005003e0018009001e010e1808328806f0c3c0da400f8006003c2d8801b001e00240678037000617a418780452b421b74bb981552dbe06d200ec69b1861003e0048003019e0074264800e807f358c5cf8dc51a4a028466c4033a67e232c068400f8002000c02285e9001e0f4c019401d8012000c06784c5013200fc2ff8043003a1112021c03f0bfe000c26280990c6e0074189403f8002000c26280990bd2003c1ec80338dba0552007c00f001a0a340d2886f065100b62ff801da65e51140684015823e43c2004c003019e0004004801501ce03b40798099012200b42c8801b0f425844983838b0ada4cfc0468033003a00fc369806a8067067404a837b279210e4151402d812202640798003000200cc2f495a10f221b7436b933f009e00b46738d351c2601f4608402d880a010c1b3805d0d3600b46a78c2903be36c202ed2ab255a0ff494a404399fe0dac021404f8bd600046f181a7063e01748ec4033813203cc07680e70006067487880332a9219f402c801d009d0166bed82c530b61a0a027c52100160ccc087804d0266101469280d9220101360008c1917ae2ffc5f58c0303f2133402c4033800603cc04c80912e020234019403f8bd60c7c0d382df080a49fc1fa9298806705ec18583ed27f608ac2ff83452a8e1fea00bcc5b193e0cd463140158002033c0018009002a150401f84c9006609cc01e87910baa176c01c8a0d267e232c1f3801701ea182c30480cb036e086a01fc3d326ce013201ec00309924cfc465948d07ce005c00680f50dc6032c13283012c960c12019c003019e00542a0800931ba000c06780150a824d8c369955f0d921b742648009009e068c0c3803d0ffa05fc8f4803f00160084a568003099200ccb0f8332807f4d8c03382f7317200843af8de30502065201ec003019e013c0d181870dba1b2400a854126c61b4caaf84c90012000401f8065007a019e9f682bb29d2616a01ec2f731720a042f5803d13a60e6c8ec845f251d01960058021295a06a201fd15f007e) (ReplayFast.packedGroup 6 0x4d8c0028027003e457c0148083010205dc10387f926962344017860d217a00b4956402f8a42028c01690830a1e42da016c1ed04b22da4057810d0a1500a60469006803f000c29d8005003e0fa41fc80290a1e3f7c232837c80533f8c2329050803f000c29d8005003e026a013c0030a76444c88b83e91fd9008e03180048043000c29d802126c602341e983d1001a17fca0a816500250086001853b004246148c0840107e24624a1591828043000c29d9001230a100c8c0401fa36e0dc41fd850f2351005e063892f018217ecb434011800a05d400180ed0022010200ac32d065e00c4ae2401398de0024002800100060054129805f2c3e323c0bc8b58801f00140008bf9168e30641c18178801710f46a14009800a05d41ad8003000e00045e98c950382017a003c0050002000c003800b00120d7c5e9805f187631241cc85b30f3e5e0c52b400980020014005800700120dac1058bd28017002c003800906d600140008323041630641918b4704a605e2005c0070012001400080032c3e002c5e9832317ca004c61540098002003c5e984f3002e0004007800318520b1c3d08e3d03a6132498380ed04e65154ae6969b000a05d41c585492c1e00241978170802f003c00b8007000200145a38bd303ae0c8c0bc8c18802f001400380170646000c007800100ca01545ee8b492db2575c6094017801e00560008bd2801f001c00281750016623c10583eb06be0c8c64e82af00bd002e0028007070e002c3c885a9000613242c9961f0bd21484007832300bd004e1b587951625003e09f820b132a0d8cac6400bb1824b2442683a72faa0c8c61d400980064ba407684c90f420c1416381d32a2a0944a9483c72029001e02e80050006001c004800f00263374669800b194d004e00985b30f3e005468f8c6b305a036452b87f30d5a207c76382471b1d00563cf801500162dca00ac13f0b520dcc0f78eb50e3e1f84a9b92c907025b12009c13f03b2374c5d181012ddd003e00280032c3e022c15e8cdd18e6374c6f180c31acd0026003800500ba000c0048d25305a1fbc3f1833900162e6466986a71b7d002e06c982d0fe6207c1c8894d0e3e08ac35693c519b10026002805d027e16a40d880032c3e07646948dd31b920b44b7784cd0b0611443fb80930ac2378c0698e96800f001402e813f2fc61fcc40f8d2519b2093c49a400580060024aeb8003001600242c784bf2c0600040028c1f1c5e02c467a40058016003c00180090b1e12fcb018015004e0cfc005800f000600242c784bf2c06005401380050002005c0098c2b1a02001c6a840138002000c00580090b1e12fcb018005001e005401380170026075cc4785a7003e30644468be5168e2f6c61484cd05861e040d7890f1226245c52f881f10ae113c248982b074201c4892401f8b4e000c0008009097e0014005800f002a163cb018027002e075cc47854130ee15bc42692c91216076c0a495bd09fe0c9c13f80572a9e23ec1a391b306220bfc36e82cf0209005e0eb85410b1e1e444e983dd0bce0cec03883d50b4a623c6158d0101b204ac9be824f1b661fcc193881f002e5ec43fd4017867e1b4c02c940d100900560078003000a002c2a080090b1e12fcb0180010602584cb5a892f018e00541a48347021606740cf81930f2203d424286dd1196115c1398e7702ca0c0c0d4801718be039462b400f8006001400585410012163c25f96030002003c49780c7002a06740cf80f5090a1b74465845704e639dc0b28c6e801f006400f828b0006001400585410012163c25f960300021e442f3859b1b9e301c5cf8de519b2375c51584cd0b0e06c40448d25315e1d441ca8c6f001e378a00fc0190f22000c004858f097e002c2f380050a82580c0008c0719b2375c6b18089076a60a46378d250cf21c5c0ff80d9241a232c8794019800200d200ac4bf0192031c198400b80162c52007c0d91882093c35a809f00da54e449a807302861c9c390827d1036138422988428017007c007800b15aa01f4574400b801e002c1e6400f8006002425f858f167616cc574899315aa001c00f400b8012000c00f84bf00162b5407e8ae88017584459d40058006001400484bf0bd2031c36b8b10800b002c58a800b00320014007838b15ae03f4575400f8016000c00a8008800b002c0018009002a0064007800b0f2a0014565807d15b500163ca8019311e002c002980330ee213496480b2800b00145b4401f80022af2007c00f003300040058abc801f000c00484bf0b1e178c0058b150016000c2d98b3b072a002425f800f0d2256cc05580190f22623c55883a5109e1f8cb5c833f00162ce200cd5f10005003e0058ab100120cfc0018009097e1234c57800b0012000c6328b3b03b200640078ace80330e9442788ff2d2e2b5c1558aea802b319459d400f80fa2b7a005c0030012002c1808003097e17a43c8832b18ca56d42c7960300020e2c36b86dd00e256cc076831328aa003c582801397a6004c6228c4d189630b402d8b4a8027185c14b8ca0801f000c25f85e90f22319400083ab0006163c25f96030bd21b74ada86d72b6603b41899455065601c4582400b8006002425f85e9065656d42c7960307161b5c36e80712b6603b40638313004e515433c8717032231ba004c003019e0024009800b09920054007801901da))) (q (ReplayFast.packedGroup 4 0x542c7853b0a420af419f80131ad60076002808302ea000400e988f07520f3c00f852d0d6a32c200fc1d7311e05d41d483cf031a0aac5be81131a7900766f18cd91b9e2e7c1ba8024802b00140ba8001000600241ad8323038233646038d2501fa3792006c0030a7616c40028175001a0c3c00481e306460d94c4d8dc5020e33646928031049e001419180030bce006c3c886d70dba378c34d809d047e4a1a006c00d0042000c29d800502ea1b5c00a400d801a000c29d85b1003e008c00e85930bce1b7420280e0803b008400e800502ea000c19787a12645007600f800d0042008c0c280ab000614ec2d8800502ea0cb4197803104fe179c3c886dd007209cc00e83a7109e1f8c47f863f16d2572c5ad8bb5010604f200ec50f0a1a00146f1945b061a0d5428480a50196011c024837d160a0072011c01f001a03b40c2401f8042000c29d85b1000a05d4000832d065e00c400f80110bce1e441c6401f800600140ba8021065a14ec1978031003e1b74ae2401f800600140ba8021065a070429d832f006200342d8800104e6516c00f96e72f12179c1738791160a014c1d5401f83160e32006c0030a764d8c046950707a60f4400685ff003e50545828c84803f000c29d83d12e0a0084011950726ce0a2c21385ff0c3e0f4c0159525011a) (q (ReplayFast.packedGroup 3 0x3e00680030b6213242f180030af2159400685b1099211f41258005000256842f487910032623c0eb8009074a26ec42683bf001e5b6c5a3400f800a000c2b2800d0b6200041c483a5109a213cb6d87e30851002600283230011003600184c90006003429d85210b6200540098011001e070400b801b0039005e002817500220772007c0030a7600340098011002a003c00f4011800a05d40008011002d007e0028175065e04c40e8400f801a004cc148003000a05d419780150a7616c400f800502ea04c400781532219007e001858f0022031c2f3861505d1003e00281750262003c88683c5087a1f4a009c003001a) (ReplayFast.packedGroup 2 0xa00040018007001a00240058c1e801b000c0038cf4800b001c6eb8003800616c400695b5001e003400185b1099211f4125800500020044030801304a6019c34d8b6902f233ba009c00d000616c4264847d04960004002800f002201841ed8e0302f22eb2008c00900c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37166 : (runProg 6 (evenMask 217) (s37166,get4 s37166 0) p37166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h72 h80 h88 h103 h106 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s37166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R (R Z6782 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z895,Z4451,Z7525,Z895⟩,⟨Z1826,(R (R Z5261 u96 96) u106 106),Z1826,Z1826⟩,⟨(R u113 Z2507 113),(R Z5797 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z150,Z3684,Z6916,Z150⟩,⟨(R u93 Z1286 93),(R Z4671 u106 106),Z7747,(R u93 Z1286 93)⟩,⟨Z1969,(R (R Z5383 u84 84) u106 106),Z1969,Z1969⟩,⟨(R u120 Z2666 120),Z6064,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,Z7149,(R u65 Z440 65)⟩,⟨Z1406,Z4993,Z1406,Z1406⟩,⟨Z2210,(R (R (R Z5507 u60 60) u86 86) u124 124),Z2210,Z2210⟩,⟨Z2963,(R (R Z6315 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨Z575,(R (R Z4242 u60 60) u124 124),(R (R Z7434 u16 16) u80 80),Z575⟩,⟨Z1553,(R Z5114 u87 87),Z1553,Z1553⟩,⟨(R u45 Z2333 45),Z5645,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3235,Z6544,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,Z6807,(R u65 Z29 65)⟩,⟨Z960,(R Z4519 u96 96),Z7580,Z960⟩,⟨Z1846,Z5302,Z1846,Z1846⟩,⟨(R u49 Z2523 49),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3721,Z6961,(R u65 Z221 65)⟩,⟨Z1328,(R (R Z4726 u60 60) u124 124),Z7779,Z1328⟩,⟨(R u39 Z1998 39),(R Z5417 u84 84),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2762 120),Z6140,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z488,(R Z4065 u87 87),Z7204,Z488⟩,⟨Z1427,Z5023,Z1427,Z1427⟩,⟨Z2242,(R (R Z5536 u87 87) u96 96),Z2242,Z2242⟩,⟨Z3011,(R (R Z6341 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z611,(R (R (R Z4301 u60 60) u84 84) u124 124),(R (R Z7451 u16 16) u80 80),Z611⟩,⟨(R Z1628 u24 24),(R Z5146 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2385 45),Z5678,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3304 120),Z6596,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z6840,(R u65 Z63 65)⟩,⟨Z1005,Z4567,Z7626,Z1005⟩,⟨Z1864,(R (R Z5330 u84 84) u87 87),Z1864,Z1864⟩,⟨(R u113 Z2556 113),Z5926,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z282,Z3763,Z7012,Z282⟩,⟨Z1355,(R Z4939 u84 84),Z1355,Z1355⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z5442 u86 86),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u120 Z2869 120),Z6208,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z522,(R Z4128 u84 84),(R (R Z7301 u16 16) u80 80),Z522⟩,⟨(R u29 Z1476 29),(R Z5062 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2286,(R (R Z5571 u87 87) u106 106),Z2286,Z2286⟩,⟨(R Z3046 u124 124),Z6392,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4344 u86 86) u106 106),(R (R Z7467 u16 16) u80 80),(R Z692 u16 16)⟩,⟨Z1730,Z5186,Z1730,Z1730⟩,⟨Z2440,(R Z5719 u96 96),Z2440,Z2440⟩,⟨Z3352,Z6652,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,Z6861,(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),Z4614,Z7711,(R Z1119 u24 24)⟩,⟨Z1937,(R Z5358 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2604 113),Z6000,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3842,(R (R Z7078 u16 16) u80 80),(R u72 Z380 72)⟩,⟨Z1381,(R Z4970 u87 87),Z1381,Z1381⟩,⟨Z2152,(R (R (R Z5470 u60 60) u86 86) u124 124),Z2152,Z2152⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6288,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z554,Z4188,(R (R Z7404 u16 16) u80 80),Z554⟩,⟨(R u93 Z1499 93),(R (R Z5091 u86 86) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2312 45),(R Z5603 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3181,Z6504,Z3181,Z3181⟩⟩,⟨⟨(R Z771 u80 80),(R Z4387 u87 87),(R (R Z7487 u16 16) u80 80),(R Z771 u80 80)⟩,⟨Z1800,(R Z5226 u87 87),Z1800,Z1800⟩,⟨Z2482,(R Z5746 u96 96),Z2482,Z2482⟩,⟨Z3451,Z6717,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R (R Z6786 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z908,(R Z4470 u96 96),Z7534,Z908⟩,⟨Z1830,(R Z5266 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2511 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3696,(R (R Z6938 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1304,Z4687,Z7756,Z1304⟩,⟨Z1974,(R Z5389 u84 84),Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z6076,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3879,Z7169,Z455⟩,⟨Z1410,Z5000,Z1410,Z1410⟩,⟨Z2217,(R (R (R Z5518 u60 60) u87 87) u124 124),Z2217,Z2217⟩,⟨(R Z2969 u60 60),(R (R Z6321 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z585,Z4247,(R (R Z7438 u16 16) u80 80),Z585⟩,⟨(R u29 Z1557 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),Z5652,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3259,Z6557,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,Z6813,(R u65 Z34 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4535 u96 96),Z7589,(R (R Z984 u84 84) u87 87)⟩,⟨Z1850,(R (R Z5310 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2527 49),Z5855,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3730,Z6970,Z244⟩,⟨Z1333,Z4731,Z7797,Z1333⟩,⟨(R u39 Z2003 39),(R (R Z5422 u86 86) u87 87),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2774 120),Z6160,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z499,Z4088,Z7245,Z499⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z5039 u60 60) u106 106) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2247,(R (R Z5541 u87 87) u96 96),Z2247,Z2247⟩,⟨Z3017,(R (R Z6345 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z615,(R Z4308 u84 84),(R (R Z7455 u16 16) u80 80),Z615⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5158 u106 106),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u45 Z2395 45),Z5693,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,Z6612,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,Z6847,(R u65 Z67 65)⟩,⟨(R Z1014 u24 24),Z4582,Z7691,(R Z1014 u24 24)⟩,⟨Z1868,(R (R (R (R Z5337 u60 60) u84 84) u87 87) u124 124),Z1868,Z1868⟩,⟨(R u49 Z2576 49),Z5964,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z291,Z3771,Z7025,Z291⟩,⟨Z1359,(R (R Z4952 u86 86) u87 87),Z1359,Z1359⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z5449 u86 86),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6224,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z536,(R Z4146 u96 96),Z7322,Z536⟩,⟨(R u93 Z1485 93),Z5071,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z5578 u60 60) u87 87) u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3050 u124 124),Z6412,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z696,(R (R (R Z4359 u60 60) u86 86) u124 124),(R (R Z7472 u16 16) u80 80),Z696⟩,⟨Z1736,(R (R Z5194 u84 84) u87 87),Z1736,Z1736⟩,⟨(R Z2457 u16 16),(R Z5724 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3408,Z6668,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z6865,(R u65 Z115 65)⟩,⟨Z1167,Z4620,Z7722,Z1167⟩,⟨Z1945,(R (R Z5364 u84 84) u96 96),Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z6016,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3848,Z7085,(R u72 Z386 72)⟩,⟨Z1385,(R (R (R Z4976 u60 60) u87 87) u124 124),Z1385,Z1385⟩,⟨Z2158,(R Z5479 u86 86),Z2158,Z2158⟩,⟨(R u49 Z2901 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z558,Z4202,(R (R Z7408 u16 16) u80 80),Z558⟩,⟨(R u29 Z1503 29),(R (R (R Z5099 u60 60) u86 86) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3204,Z6520,Z3204,Z3204⟩⟩,⟨⟨Z776,(R (R (R Z4409 u60 60) u87 87) u124 124),Z7496,Z776⟩,⟨(R Z1813 u103 103),(R Z5234 u87 87),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2486 u80 80),(R Z5754 u106 106),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3456,Z6743,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R (R Z6791 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z4495,Z7551,(R Z933 u84 84)⟩,⟨Z1834,(R (R Z5282 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2515 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3708,(R (R Z6945 u16 16) u80 80),(R u72 Z172 72)⟩,⟨Z1311,(R (R Z4699 u60 60) u124 124),Z7769,Z1311⟩,⟨(R u39 Z1981 39),(R (R Z5401 u84 84) u106 106),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2734,Z6092,Z2734,Z2734⟩⟩,⟨⟨Z471,Z3883,(R (R Z7193 u16 16) u80 80),Z471⟩,⟨Z1414,(R Z5006 u96 96),Z1414,Z1414⟩,⟨Z2225,(R (R Z5525 u87 87) u106 106),Z2225,Z2225⟩,⟨Z2990,(R (R Z6326 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z594,(R (R Z4253 u84 84) u86 86),(R (R Z7443 u16 16) u80 80),Z594⟩,⟨(R u29 Z1567 29),Z5133,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),(R Z5658 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3264,Z6568,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,Z6830,(R u1 Z38 1)⟩,⟨Z991,(R (R (R Z4544 u60 60) u96 96) u124 124),Z7603,Z991⟩,⟨Z1854,(R (R (R Z5316 u84 84) u86 86) u96 96),Z1854,Z1854⟩,⟨(R u49 Z2531 49),Z5862,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z264,Z3739,Z6991,Z264⟩,⟨Z1345,(R (R Z4918 u60 60) u124 124),Z7807,Z1345⟩,⟨(R u39 Z2035 39),(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2802,(R (R Z6176 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4110 u60 60) u124 124),Z7257,(R Z508 u106 106)⟩,⟨(R u29 Z1468 29),(R (R Z5044 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2255,(R Z5553 u87 87),Z2255,Z2255⟩,⟨Z3025,Z6357,Z3025,Z3025⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4326 u86 86) u96 96),(R (R Z7459 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5164,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3326,Z6620,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z6851,(R u65 Z71 65)⟩,⟨(R u29 Z1057 29),Z4588,Z7697,(R u29 Z1057 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5341 u84 84) u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2586 49),Z5976,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3794,(R (R Z7069 u16 16) u80 80),(R u39 Z315 39)⟩,⟨Z1368,(R Z4957 u86 86),Z1368,Z1368⟩,⟨Z2107,(R (R Z5455 u86 86) u96 96),Z2107,Z2107⟩,⟨(R u120 Z2877 120),Z6252,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z543,Z4156,Z7350,Z543⟩,⟨(R u93 Z1489 93),(R (R Z5077 u84 84) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z5585 u60 60) u87 87) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6428,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4367 u86 86),(R (R Z7476 u16 16) u80 80),(R Z721 u80 80)⟩,⟨(R Z1759 u106 106),(R Z5203 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2461 u16 16),(R (R Z5736 u96 96) u106 106),(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3422,Z6692,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,Z6874,(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z4661 u60 60) u106 106) u124 124),Z7735,(R Z1172 u24 24)⟩,⟨Z1949,(R (R Z5371 u84 84) u96 96),Z1949,Z1949⟩,⟨Z2628,Z6032,Z2628,Z2628⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3855,Z7091,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1391,Z4981,Z1391,Z1391⟩,⟨Z2162,(R (R Z5492 u86 86) u106 106),Z2162,Z2162⟩,⟨(R u113 Z2921 113),(R (R Z6307 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z563,(R Z4211 u96 96),(R (R Z7413 u16 16) u80 80),Z563⟩,⟨(R u29 Z1507 29),(R Z5103 u87 87),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),(R (R Z5622 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,Z6533,Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4422,Z7513,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,(R (R Z5244 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2493 49),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3463,Z6755,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z6800,(R u65 Z25 65)⟩,⟨Z953,Z4506,Z7557,Z953⟩,⟨Z1838,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2519 113),(R Z5841 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3715,Z6950,(R u72 Z185 72)⟩,⟨Z1321,Z4707,Z7774,Z1321⟩,⟨(R u39 Z1989 39),(R Z5410 u84 84),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2752,(R (R Z6112 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z477,(R (R Z3963 u60 60) u124 124),(R (R Z7197 u16 16) u80 80),Z477⟩,⟨Z1419,(R Z5011 u96 96),Z1419,Z1419⟩,⟨Z2238,(R Z5530 u87 87),Z2238,Z2238⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6334 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z601,(R Z4276 u84 84),(R (R Z7447 u16 16) u80 80),Z601⟩,⟨(R u93 Z1592 93),(R (R Z5141 u96 96) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2365 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3280,Z6580,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,Z6835,(R u1 Z42 1)⟩,⟨Z998,(R Z4551 u96 96),Z7618,Z998⟩,⟨Z1858,(R (R Z5322 u84 84) u86 86),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3759,Z7003,(R Z269 u8 8)⟩,⟨Z1351,Z4928,Z7820,Z1351⟩,⟨(R u120 Z2068 120),(R (R Z5436 u86 86) u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2818 120),Z6196,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z512,Z4115,(R (R Z7297 u16 16) u80 80),Z512⟩,⟨(R u29 Z1472 29),(R (R Z5054 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2267 u60 60),(R Z5558 u87 87),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3042,Z6368,Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4335 u86 86),(R (R Z7463 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5180 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),(R Z5712 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,Z6636,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z6857,(R u1 Z90 1)⟩,⟨Z1114,Z4603,Z7706,Z1114⟩,⟨(R Z1920 u103 103),(R Z5347 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),Z5992,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3811,(R (R Z7074 u16 16) u80 80),(R u39 Z320 39)⟩,⟨Z1375,(R Z4965 u86 86),Z1375,Z1375⟩,⟨Z2144,(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),Z2144,Z2144⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6272,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z547,Z4172,(R (R Z7400 u16 16) u80 80),Z547⟩,⟨(R u93 Z1493 93),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),Z5597,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6444,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4378 u87 87) u96 96),(R (R Z7481 u16 16) u80 80),(R Z746 u16 16)⟩,⟨(R Z1763 u106 106),(R Z5217 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2472,(R Z5741 u96 96),Z2472,Z2472⟩,⟨Z3430,Z6707,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3679,(R (R Z6886 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R Z4666 u106 106),Z7742,(R u29 Z1255 29)⟩,⟨Z1961,(R Z5376 u84 84),Z1961,Z1961⟩,⟨(R Z2652 u60 60),(R (R Z6043 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,Z7118,(R u1 Z414 1)⟩,⟨Z1396,(R (R Z4988 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2198,(R (R (R Z5500 u60 60) u86 86) u124 124),Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z568,(R Z4226 u106 106),(R (R Z7418 u16 16) u80 80),Z568⟩,⟨(R u93 Z1532 93),(R Z5109 u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z5638,Z2329,Z2329⟩,⟨Z3229,Z6538,Z3229,Z3229⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4435,Z7519,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,(R (R Z5255 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2500 49),Z5781,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3488,Z6770,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R (R Z6783 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z896,(R (R Z4458 u60 60) u124 124),Z7526,Z896⟩,⟨Z1827,(R Z5262 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2508 113),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z161,Z3688,Z6924,Z161⟩,⟨(R u93 Z1287 93),(R (R Z4682 u60 60) u124 124),Z7748,(R u93 Z1287 93)⟩,⟨Z1971,(R Z5385 u84 84),Z1971,Z1971⟩,⟨(R (R Z2678 u84 84) u124 124),Z6068,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3876,Z7151,(R u65 Z441 65)⟩,⟨Z1407,(R Z4995 u106 106),Z1407,Z1407⟩,⟨Z2211,(R Z5508 u86 86),Z2211,Z2211⟩,⟨Z2965,(R (R Z6316 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z579,(R (R Z4243 u60 60) u124 124),(R (R Z7435 u16 16) u80 80),Z579⟩,⟨(R u29 Z1554 29),(R Z5116 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z5646,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,Z6548,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,Z6809,(R u65 Z30 65)⟩,⟨Z962,(R Z4520 u96 96),Z7582,Z962⟩,⟨Z1847,(R (R Z5304 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2524 49),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3722,Z6962,(R u65 Z226 65)⟩,⟨Z1329,(R (R Z4727 u60 60) u124 124),Z7784,Z1329⟩,⟨(R u39 Z1999 39),(R (R Z5418 u86 86) u87 87),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2763 120),Z6148,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z491,Z4070,Z7214,Z491⟩,⟨Z1430,(R (R Z5026 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2243,(R (R Z5537 u87 87) u96 96),Z2243,Z2243⟩,⟨Z3012,(R (R Z6342 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4302 u60 60) u84 84) u124 124),(R (R Z7452 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R Z1629 u16 16),(R Z5147 u96 96),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2386 45),(R Z5687 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3313 u96 96) u124 124),Z6600,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,Z6841,(R u65 Z64 65)⟩,⟨Z1009,(R (R Z4577 u60 60) u124 124),Z7629,Z1009⟩,⟨Z1865,(R (R Z5331 u84 84) u87 87),Z1865,Z1865⟩,⟨(R u113 Z2557 113),Z5938,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3764,Z7014,(R u72 Z284 72)⟩,⟨Z1356,(R (R Z4941 u84 84) u96 96),Z1356,Z1356⟩,⟨(R u120 Z2073 120),(R Z5445 u86 86),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6212,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z525,(R Z4132 u86 86),(R (R Z7302 u16 16) u80 80),Z525⟩,⟨(R u29 Z1477 29),(R Z5066 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z5574 u60 60) u87 87) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3047 u124 124),Z6396,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4350 u86 86),(R (R Z7468 u16 16) u80 80),(R Z693 u16 16)⟩,⟨Z1733,(R (R Z5190 u60 60) u124 124),Z1733,Z1733⟩,⟨Z2449,(R Z5720 u96 96),Z2449,Z2449⟩,⟨Z3357,Z6656,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,Z6862,(R u1 Z102 1)⟩,⟨Z1120,Z4615,Z7716,Z1120⟩,⟨Z1938,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1938,Z1938⟩,⟨(R u113 Z2605 113),Z6004,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3843,(R (R Z7080 u16 16) u80 80),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1382,(R (R Z4972 u87 87) u106 106),Z1382,Z1382⟩,⟨Z2153,(R (R Z5474 u86 86) u106 106),Z2153,Z2153⟩,⟨(R u120 Z2887 120),Z6292,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z555,(R Z4194 u86 86),(R (R Z7405 u16 16) u80 80),Z555⟩,⟨Z1500,(R Z5093 u86 86),Z1500,Z1500⟩,⟨(R u109 Z2313 109),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3182,Z6508,Z3182,Z3182⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4395 u87 87) u106 106),(R (R Z7488 u16 16) u80 80),(R Z772 u80 80)⟩,⟨Z1801,(R Z5230 u87 87),Z1801,Z1801⟩,⟨(R Z2483 u80 80),(R (R (R Z5750 u60 60) u96 96) u124 124),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3452,Z6722,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R (R Z6787 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z4479,Z7535,(R (R Z930 u84 84) u86 86)⟩,⟨Z1831,(R (R Z5274 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2512 113),Z5805,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z165,Z3697,(R (R Z6941 u16 16) u80 80),Z165⟩,⟨Z1307,Z4688,Z7757,Z1307⟩,⟨Z1975,(R (R Z5397 u84 84) u106 106),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6080,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3880,(R (R Z7188 u16 16) u80 80),Z459⟩,⟨Z1411,Z5001,Z1411,Z1411⟩,⟨Z2220,(R Z5520 u87 87),Z2220,Z2220⟩,⟨(R Z2970 u60 60),(R (R Z6322 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4248,(R (R Z7439 u16 16) u80 80),(R Z588 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5127 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R Z5653 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3260,Z6560,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z6815,Z35⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z4541 u60 60) u96 96) u124 124),Z7592,(R (R Z985 u84 84) u87 87)⟩,⟨Z1851,(R (R Z5311 u60 60) u124 124),Z1851,Z1851⟩,⟨(R u49 Z2528 49),Z5856,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3733,Z6982,Z247⟩,⟨Z1335,(R Z4907 u87 87),Z7798,Z1335⟩,⟨Z2030,(R (R (R Z5424 u86 86) u87 87) u106 106),Z2030,Z2030⟩,⟨(R Z2785 u86 86),Z6164,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z502,(R Z4094 u106 106),Z7248,Z502⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5040 u106 106),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2249,(R Z5546 u87 87),Z2249,Z2249⟩,⟨Z3018,(R (R Z6346 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4314 u86 86) u87 87),(R (R Z7456 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5160,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5695 u60 60) u124 124),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3320,Z6616,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z6848,(R u65 Z68 65)⟩,⟨(R Z1015 u24 24),Z4583,Z7692,(R Z1015 u24 24)⟩,⟨Z1869,(R (R Z5338 u84 84) u87 87),Z1869,Z1869⟩,⟨(R u49 Z2577 49),Z5968,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3773,Z7033,(R Z298 u86 86)⟩,⟨Z1360,(R Z4953 u86 86),Z1360,Z1360⟩,⟨Z2083,(R (R (R Z5451 u60 60) u86 86) u124 124),Z2083,Z2083⟩,⟨(R u120 Z2874 120),Z6232,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z539,(R Z4147 u96 96),Z7323,Z539⟩,⟨(R u93 Z1486 93),(R (R Z5074 u84 84) u87 87),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2293 u124 124),(R Z5579 u87 87),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3051,Z6416,Z3051,Z3051⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4360 u60 60) u86 86) u124 124),(R (R Z7473 u16 16) u80 80),(R Z718 u80 80)⟩,⟨Z1750,(R (R Z5197 u84 84) u96 96),Z1750,Z1750⟩,⟨(R Z2458 u16 16),(R (R Z5732 u96 96) u106 106),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3410,Z6672,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,Z6869,(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),(R Z4651 u106 106),Z7726,(R Z1169 u24 24)⟩,⟨Z1946,(R (R (R Z5366 u84 84) u96 96) u106 106),Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z6020,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3850,Z7086,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1388,(R Z4977 u87 87),Z1388,Z1388⟩,⟨Z2159,(R Z5480 u86 86),Z2159,Z2159⟩,⟨(R u49 Z2902 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z560,Z4203,(R (R Z7409 u16 16) u80 80),Z560⟩,⟨(R u29 Z1504 29),(R Z5100 u86 86),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z5616,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3205,Z6524,Z3205,Z3205⟩⟩,⟨⟨Z830,(R (R (R Z4411 u60 60) u87 87) u124 124),Z7497,Z830⟩,⟨(R Z1814 u103 103),(R Z5236 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2487 u80 80),Z5756,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3458,Z6747,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R (R Z6792 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z934 u86 86),(R (R Z4502 u60 60) u124 124),Z7552,(R Z934 u86 86)⟩,⟨Z1835,Z5283,Z1835,Z1835⟩,⟨(R u113 Z2516 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3710,Z6946,(R u72 Z174 72)⟩,⟨Z1315,(R (R Z4700 u60 60) u124 124),Z7770,Z1315⟩,⟨(R u39 Z1983 39),(R (R Z5402 u84 84) u106 106),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2742,Z6096,Z2742,Z2742⟩⟩,⟨⟨Z472,Z3884,(R (R Z7194 u16 16) u80 80),Z472⟩,⟨Z1415,(R Z5007 u96 96),Z1415,Z1415⟩,⟨Z2235,(R Z5526 u87 87),Z2235,Z2235⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z6328 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z595,(R (R Z4256 u84 84) u86 86),(R (R Z7444 u16 16) u80 80),Z595⟩,⟨(R u29 Z1568 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3267,Z6570,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z6831,(R u1 Z39 1)⟩,⟨Z992,(R Z4546 u96 96),Z7607,Z992⟩,⟨Z1855,(R (R Z5317 u84 84) u86 86),Z1855,Z1855⟩,⟨(R u49 Z2532 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z265,Z3741,Z6995,Z265⟩,⟨Z1347,Z4919,Z7808,Z1347⟩,⟨Z2041,(R (R Z5429 u86 86) u87 87),Z2041,Z2041⟩,⟨(R u39 Z2804 39),Z6180,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4111 u60 60) u124 124),Z7266,(R Z509 u106 106)⟩,⟨(R u29 Z1469 29),Z5046,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2257,(R Z5554 u87 87),Z2257,Z2257⟩,⟨Z3037,Z6360,Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4327 u86 86) u96 96),(R (R Z7460 u16 16) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5175 u60 60) u106 106) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2411 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3327,Z6624,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3617,Z6853,Z87⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4594 u106 106),Z7699,(R (R Z1091 u86 86) u87 87)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5342 u84 84),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2587 49),Z5980,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3797,(R (R Z7071 u16 16) u80 80),(R u39 Z316 39)⟩,⟨Z1369,(R (R Z4959 u86 86) u106 106),Z1369,Z1369⟩,⟨(R u109 Z2122 109),(R (R (R Z5457 u86 86) u96 96) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6256,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z544,(R Z4162 u106 106),Z7372,Z544⟩,⟨(R u93 Z1490 93),(R (R Z5081 u84 84) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),(R Z5586 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6432,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z722,(R Z4368 u86 86),(R (R Z7477 u16 16) u80 80),Z722⟩,⟨(R Z1760 u106 106),(R (R (R Z5205 u60 60) u84 84) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2466,(R (R Z5737 u96 96) u106 106),Z2466,Z2466⟩,⟨Z3424,Z6696,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3674,Z6877,(R u65 Z126 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z4662 u60 60) u106 106) u124 124),Z7738,(R Z1173 u24 24)⟩,⟨Z1950,(R (R Z5372 u84 84) u96 96),Z1950,Z1950⟩,⟨(R (R Z2649 u56 56) u60 60),Z6036,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3856,Z7092,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1393,Z4982,Z1393,Z1393⟩,⟨Z2189,(R (R Z5493 u86 86) u106 106),Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,Z4216,(R (R Z7415 u16 16) u80 80),Z564⟩,⟨(R u29 Z1508 29),(R (R Z5104 u87 87) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),Z5623,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z6534,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4426 u96 96),Z7516,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,(R Z5247 u96 96),Z1819,Z1819⟩,⟨(R u49 Z2496 49),(R Z5772 u106 106),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3464,Z6756,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,Z6801,(R u65 Z26 65)⟩,⟨Z954,Z4507,Z7560,Z954⟩,⟨Z1840,(R Z5296 u106 106),Z1840,Z1840⟩,⟨(R u113 Z2520 113),(R Z5842 u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3716,Z6953,(R Z191 u84 84)⟩,⟨Z1322,(R (R Z4722 u60 60) u124 124),Z7775,Z1322⟩,⟨(R u39 Z1990 39),(R Z5411 u84 84),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2754,Z6120,Z2754,Z2754⟩⟩,⟨⟨Z478,Z4050,(R (R Z7199 u16 16) u80 80),Z478⟩,⟨Z1421,(R Z5014 u106 106),Z1421,Z1421⟩,⟨Z2239,(R Z5531 u87 87),Z2239,Z2239⟩,⟨(R Z2997 u106 106),(R (R Z6336 u16 16) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z605,(R Z4277 u84 84),(R (R Z7448 u16 16) u80 80),Z605⟩,⟨(R u93 Z1595 93),(R Z5142 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2382,(R Z5673 u106 106),Z2382,Z2382⟩,⟨(R u120 Z3292 120),Z6584,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,Z6837,(R u1 Z43 1)⟩,⟨Z999,Z4554,Z7620,Z999⟩,⟨Z1859,(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z5874,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3760,Z7004,(R Z270 u8 8)⟩,⟨Z1352,Z4932,Z7832,Z1352⟩,⟨(R u72 Z2069 72),(R Z5438 u86 86),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2839 u87 87) u103 103),Z6200,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z513,Z4116,(R (R Z7298 u16 16) u80 80),Z513⟩,⟨(R u29 Z1473 29),(R (R Z5055 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2273,(R (R Z5566 u87 87) u106 106),Z2273,Z2273⟩,⟨Z3043,Z6376,Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4336 u86 86),(R (R Z7464 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,Z5181,Z1712,Z1712⟩,⟨(R u109 Z2424 109),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3337,Z6640,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z6858,(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),(R (R Z4610 u60 60) u124 124),Z7707,(R Z1116 u24 24)⟩,⟨Z1924,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z5994,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3813,(R (R Z7075 u16 16) u80 80),(R u72 Z328 72)⟩,⟨Z1377,(R Z4966 u87 87),Z1377,Z1377⟩,⟨Z2146,(R (R Z5462 u86 86) u96 96),Z2146,Z2146⟩,⟨(R u120 Z2883 120),Z6280,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z548,(R (R Z4178 u60 60) u124 124),(R (R Z7401 u16 16) u80 80),Z548⟩,⟨(R u93 Z1495 93),(R Z5086 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),(R Z5599 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6448,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4379 u87 87) u96 96),(R (R Z7484 u16 16) u80 80),(R Z747 u16 16)⟩,⟨Z1765,(R (R (R Z5219 u60 60) u86 86) u124 124),Z1765,Z1765⟩,⟨Z2473,(R Z5742 u96 96),Z2473,Z2473⟩,⟨Z3433,Z6708,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z6887,(R u65 Z130 65)⟩,⟨(R u29 Z1266 29),(R Z4667 u106 106),Z7743,(R u29 Z1266 29)⟩,⟨Z1962,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1962,Z1962⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6044 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,Z7119,(R u1 Z415 1)⟩,⟨Z1400,Z4989,Z1400,Z1400⟩,⟨Z2199,(R Z5501 u86 86),Z2199,Z2199⟩,⟨Z2942,(R (R Z6312 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z569,(R Z4227 u106 106),(R (R Z7419 u16 16) u80 80),Z569⟩,⟨(R u93 Z1533 93),(R Z5110 u87 87),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3232,Z6540,Z3232,Z3232⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4442 u106 106),Z7520,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1823,Z5256,Z1823,Z1823⟩,⟨(R u49 Z2502 49),(R (R Z5786 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3489,Z6771,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R (R Z6784 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z906,(R (R Z4459 u60 60) u124 124),Z7530,Z906⟩,⟨Z1828,(R Z5263 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2509 113),(R Z5800 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3689,(R (R Z6936 u16 16) u80 80),(R Z162 u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z4683 u60 60) u124 124),Z7750,(R u93 Z1292 93)⟩,⟨Z1972,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z6072,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3877,Z7158,(R u65 Z446 65)⟩,⟨Z1408,Z4997,Z1408,Z1408⟩,⟨Z2212,(R Z5511 u87 87),Z2212,Z2212⟩,⟨(R Z2967 u60 60),(R (R Z6318 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z580,(R (R Z4244 u60 60) u124 124),(R (R Z7436 u16 16) u80 80),Z580⟩,⟨(R u29 Z1555 29),Z5118,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3242,Z6552,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,Z6810,(R u65 Z31 65)⟩,⟨Z982,(R (R Z4527 u96 96) u106 106),Z7583,Z982⟩,⟨Z1848,Z5305,Z1848,Z1848⟩,⟨(R u49 Z2525 49),(R Z5852 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3724,Z6963,(R u65 Z227 65)⟩,⟨Z1330,(R (R Z4728 u60 60) u124 124),Z7786,Z1330⟩,⟨(R u39 Z2001 39),(R (R Z5419 u86 86) u87 87),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2771 120),Z6152,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z496,Z4074,Z7216,Z496⟩,⟨(R Z1437 u60 60),Z5027,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2244,(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),Z2244,Z2244⟩,⟨Z3015,(R (R Z6343 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4303 u60 60) u84 84) u124 124),(R (R Z7453 u16 16) u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5154 u60 60) u124 124),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3317,Z6604,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,Z6842,(R u65 Z65 65)⟩,⟨(R Z1010 u24 24),(R (R Z4579 u60 60) u124 124),Z7688,(R Z1010 u24 24)⟩,⟨Z1866,(R (R Z5334 u84 84) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z5956,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3765,Z7015,(R u72 Z286 72)⟩,⟨Z1357,(R Z4942 u84 84),Z1357,Z1357⟩,⟨(R u72 Z2074 72),(R (R Z5447 u86 86) u106 106),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u120 Z2871 120),Z6216,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z530,Z4138,(R (R Z7305 u16 16) u80 80),Z530⟩,⟨(R u29 Z1483 29),Z5068,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2290 u106 106),(R Z5575 u87 87),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3048 u124 124),Z6400,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4351 u86 86),(R (R Z7470 u16 16) u80 80),(R Z694 u16 16)⟩,⟨Z1734,(R (R Z5191 u60 60) u124 124),Z1734,Z1734⟩,⟨Z2452,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2452,Z2452⟩,⟨Z3359,Z6660,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,Z6863,(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),Z4616,Z7718,(R Z1121 u24 24)⟩,⟨Z1940,(R Z5362 u84 84),Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z6008,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3845,(R (R Z7081 u16 16) u80 80),(R u72 Z383 72)⟩,⟨Z1383,(R Z4973 u87 87),Z1383,Z1383⟩,⟨Z2156,(R Z5476 u86 86),Z2156,Z2156⟩,⟨Z2893,(R (R Z6294 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z556,(R Z4195 u86 86),(R (R Z7406 u16 16) u80 80),Z556⟩,⟨(R u29 Z1501 29),(R (R Z5095 u86 86) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),(R Z5606 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,Z6512,Z3183,Z3183⟩⟩,⟨⟨(R Z773 u80 80),(R Z4402 u87 87),Z7490,(R Z773 u80 80)⟩,⟨Z1811,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1811,Z1811⟩,⟨(R Z2484 u80 80),(R (R (R Z5751 u60 60) u96 96) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3454,Z6725,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R (R Z6788 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4486 u106 106),Z7536,(R (R Z931 u84 84) u86 86)⟩,⟨Z1832,(R Z5278 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2513 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3704,(R (R Z6942 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z1309,Z4692,Z7758,Z1309⟩,⟨Z1976,(R (R Z5398 u84 84) u106 106),Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z6084,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z460,Z3881,(R (R Z7191 u16 16) u80 80),Z460⟩,⟨Z1412,(R Z5003 u96 96),Z1412,Z1412⟩,⟨Z2223,(R (R Z5521 u87 87) u96 96),Z2223,Z2223⟩,⟨(R Z2972 u60 60),(R (R Z6323 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4250,(R (R Z7441 u16 16) u80 80),(R Z591 u16 16)⟩,⟨(R u29 Z1565 29),Z5129,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2339 45),(R Z5654 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3261,Z6561,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,Z6817,(R u1 Z36 1)⟩,⟨(R Z986 u84 84),(R (R (R Z4542 u60 60) u96 96) u124 124),Z7596,(R Z986 u84 84)⟩,⟨Z1852,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1852,Z1852⟩,⟨(R u49 Z2529 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z255,Z3735,Z6984,Z255⟩,⟨Z1343,(R Z4910 u96 96),Z7803,Z1343⟩,⟨(R u39 Z2031 39),(R (R Z5425 u86 86) u87 87),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2787,Z6172,Z2787,Z2787⟩⟩,⟨⟨Z506,(R Z4096 u106 106),Z7249,Z506⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5041 u106 106),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2251,(R (R (R Z5548 u60 60) u87 87) u124 124),Z2251,Z2251⟩,⟨(R Z3020 u60 60),(R (R Z6348 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4315 u86 86) u87 87),(R (R Z7457 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5162 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z5699 u60 60) u124 124),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3323,Z6617,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,Z6849,(R u65 Z69 65)⟩,⟨Z1042,Z4584,Z7695,Z1042⟩,⟨Z1870,(R (R Z5339 u84 84) u87 87),Z1870,Z1870⟩,⟨(R u49 Z2578 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3774,(R (R Z7053 u16 16) u80 80),Z300⟩,⟨Z1362,(R Z4954 u86 86),Z1362,Z1362⟩,⟨(R u45 Z2084 45),(R Z5452 u86 86),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z6234 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z541,(R Z4148 u96 96),Z7327,Z541⟩,⟨(R u93 Z1487 93),(R Z5075 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5580 u87 87),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3105,Z6420,Z3105,Z3105⟩⟩,⟨⟨(R Z719 u80 80),(R Z4362 u86 86),(R (R Z7474 u16 16) u80 80),(R Z719 u80 80)⟩,⟨Z1751,(R Z5198 u84 84),Z1751,Z1751⟩,⟨(R Z2459 u16 16),(R (R Z5733 u96 96) u106 106),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3412,Z6676,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,Z6871,(R u65 Z117 65)⟩,⟨(R Z1170 u24 24),(R Z4655 u106 106),Z7733,(R Z1170 u24 24)⟩,⟨Z1947,(R (R Z5368 u84 84) u96 96),Z1947,Z1947⟩,⟨(R u113 Z2616 113),Z6024,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3852,Z7089,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1389,(R Z4978 u87 87),Z1389,Z1389⟩,⟨Z2160,(R (R Z5488 u86 86) u106 106),Z2160,Z2160⟩,⟨(R u49 Z2907 49),(R (R Z6299 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z561,Z4206,(R (R Z7410 u16 16) u80 80),Z561⟩,⟨(R u29 Z1505 29),(R Z5101 u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R Z5618 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3206,Z6528,Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4412 u60 60) u87 87) u124 124),Z7498,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,(R Z5240 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2490 49),(R (R Z5758 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R (R Z6749 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,Z6793,(R u65 Z23 65)⟩,⟨Z936,(R (R Z4503 u60 60) u124 124),Z7554,Z936⟩,⟨Z1836,(R Z5292 u106 106),Z1836,Z1836⟩,⟨(R u113 Z2517 113),Z5816,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3712,Z6948,(R u72 Z178 72)⟩,⟨Z1316,Z4703,Z7771,Z1316⟩,⟨(R u39 Z1984 39),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2743,(R (R Z6110 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z475,Z3885,(R (R Z7195 u16 16) u80 80),Z475⟩,⟨Z1416,(R (R (R Z5009 u60 60) u96 96) u124 124),Z1416,Z1416⟩,⟨Z2236,(R Z5527 u87 87),Z2236,Z2236⟩,⟨(R Z2994 u124 124),(R (R Z6331 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z599,(R Z4273 u84 84),(R (R Z7445 u16 16) u80 80),Z599⟩,⟨(R u29 Z1569 29),Z5137,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2363 109),(R Z5662 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3268,Z6572,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,Z6833,(R u1 Z40 1)⟩,⟨Z993,(R Z4547 u96 96),Z7609,Z993⟩,⟨Z1856,(R (R Z5318 u84 84) u86 86),Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z266,Z3756,Z6996,Z266⟩,⟨Z1348,Z4920,Z7811,Z1348⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5430 u86 86) u87 87),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u39 Z2807 39),Z6184,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4112 u60 60) u124 124),Z7286,(R Z510 u106 106)⟩,⟨(R u29 Z1470 29),(R (R Z5048 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2260,(R (R (R Z5556 u60 60) u87 87) u124 124),Z2260,Z2260⟩,⟨Z3038,Z6364,Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4328 u86 86) u96 96),(R (R Z7461 u16 16) u80 80),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5176 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2412 109),(R Z5708 u96 96),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3328,Z6628,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z6855,Z88⟩,⟨Z1101,(R Z4595 u106 106),Z7701,Z1101⟩,⟨(R u109 Z1905 109),(R (R Z5345 u84 84) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),Z5988,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,Z3799,(R (R Z7072 u16 16) u80 80),Z317⟩,⟨Z1370,(R (R (R Z4963 u60 60) u86 86) u124 124),Z1370,Z1370⟩,⟨(R Z2133 u106 106),(R (R Z5458 u86 86) u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u120 Z2880 120),Z6264,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z545,(R Z4163 u106 106),Z7374,Z545⟩,⟨(R u93 Z1491 93),(R Z5082 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),Z5593,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6436,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,(R Z4374 u87 87),(R (R Z7478 u16 16) u80 80),Z724⟩,⟨Z1761,(R (R Z5208 u86 86) u87 87),Z1761,Z1761⟩,⟨Z2467,(R Z5738 u96 96),Z2467,Z2467⟩,⟨Z3427,Z6700,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,Z6880,(R u65 Z127 65)⟩,⟨Z1174,(R (R (R Z4663 u60 60) u106 106) u124 124),Z7740,Z1174⟩,⟨Z1951,(R Z5373 u84 84),Z1951,Z1951⟩,⟨(R (R Z2650 u56 56) u60 60),Z6040,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3857,Z7094,(R (R u72 Z401 72) u80 80)⟩,⟨Z1394,(R Z4984 u106 106),Z1394,Z1394⟩,⟨Z2191,(R (R (R Z5496 u60 60) u86 86) u124 124),Z2191,Z2191⟩,⟨(R u113 Z2928 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,Z4218,(R (R Z7416 u16 16) u80 80),Z565⟩,⟨(R u29 Z1509 29),(R Z5106 u87 87),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z5635 u60 60) u106 106) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z6536,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4427 u96 96),Z7517,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,Z5249,Z1820,Z1820⟩,⟨(R u49 Z2497 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3465,Z6758,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,Z6803,(R u65 Z27 65)⟩,⟨Z957,(R Z4515 u96 96),Z7561,Z957⟩,⟨Z1841,Z5298,Z1841,Z1841⟩,⟨(R u113 Z2521 113),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3718,Z6954,Z194⟩,⟨Z1323,(R (R Z4723 u60 60) u124 124),Z7776,Z1323⟩,⟨(R u39 Z1993 39),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2755 u56 56),Z6132,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z480,Z4052,(R (R Z7200 u16 16) u80 80),Z480⟩,⟨Z1424,(R (R Z5018 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2240,(R (R Z5533 u87 87) u96 96),Z2240,Z2240⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z6338 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z606,(R Z4280 u84 84),(R (R Z7449 u16 16) u80 80),Z606⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5143 u96 96),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u45 Z2383 45),Z5675,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3293,Z6588,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,Z6838,(R u1 Z44 1)⟩,⟨Z1003,Z4556,Z7622,Z1003⟩,⟨Z1860,(R (R Z5326 u84 84) u86 86),Z1860,Z1860⟩,⟨(R u113 Z2554 113),Z5890,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3761,Z7010,(R u72 Z275 72)⟩,⟨Z1353,(R (R Z4934 u60 60) u124 124),Z7845,Z1353⟩,⟨(R u120 Z2070 120),(R (R (R Z5440 u60 60) u86 86) u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2867 120),Z6204,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z518,Z4118,(R (R Z7299 u16 16) u80 80),Z518⟩,⟨(R u29 Z1474 29),Z5056,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2275,(R (R (R (R Z5569 u60 60) u87 87) u106 106) u124 124),Z2275,Z2275⟩,⟨Z3044,Z6384,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4342 u86 86) u106 106),(R (R Z7465 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1723,Z5182,Z1723,Z1723⟩,⟨(R Z2433 u103 103),(R Z5715 u96 96),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3339,Z6644,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z6859,(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),(R (R Z4611 u60 60) u124 124),Z7708,(R Z1117 u24 24)⟩,⟨Z1930,(R Z5353 u84 84),Z1930,Z1930⟩,⟨(R u113 Z2602 113),Z5996,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3823,(R (R Z7076 u16 16) u80 80),(R u72 Z331 72)⟩,⟨Z1378,(R Z4967 u87 87),Z1378,Z1378⟩,⟨Z2150,(R (R Z5463 u86 86) u96 96),Z2150,Z2150⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6283,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z550,(R (R Z4179 u60 60) u124 124),(R (R Z7402 u16 16) u80 80),Z550⟩,⟨(R u93 Z1497 93),(R (R Z5088 u86 86) u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2304 45),(R (R Z5601 u96 96) u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3158,Z6496,Z3158,Z3158⟩⟩,⟨⟨(R Z748 u16 16),(R Z4382 u87 87),(R (R Z7485 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u39 Z1770 39),(R Z5220 u86 86),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2475,(R (R (R Z5744 u60 60) u96 96) u124 124),Z2475,Z2475⟩,⟨Z3434,Z6712,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3682,Z6893,Z139⟩,⟨Z1278,(R Z4668 u106 106),Z7745,Z1278⟩,⟨Z1963,(R Z5380 u84 84),Z1963,Z1963⟩,⟨(R (R Z2654 u56 56) u60 60),Z6052,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z429,Z3873,Z7144,Z429⟩,⟨Z1402,Z4990,Z1402,Z1402⟩,⟨Z2205,(R Z5502 u86 86),Z2205,Z2205⟩,⟨Z2946,(R (R Z6313 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z573,Z4234,(R (R Z7421 u16 16) u80 80),Z573⟩,⟨(R u93 Z1536 93),(R (R (R Z5112 u60 60) u87 87) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2331 45),Z5642,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3233,Z6541,Z3233,Z3233⟩⟩,⟨⟨Z883,(R Z4443 u106 106),Z7521,Z883⟩,⟨Z1824,(R Z5258 u96 96),Z1824,Z1824⟩,⟨(R u49 Z2505 49),(R (R Z5787 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,(R (R Z6779 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R (R Z6785 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z907,(R (R Z4460 u60 60) u124 124),Z7533,Z907⟩,⟨Z1829,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2510 113),(R Z5801 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3691,(R (R Z6937 u16 16) u80 80),(R Z163 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4684 u60 60) u124 124),Z7754,(R u93 Z1293 93)⟩,⟨Z1973,(R Z5388 u84 84),Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z6074,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,Z7166,(R u65 Z447 65)⟩,⟨Z1409,(R (R Z4999 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2214,(R Z5516 u87 87),Z2214,Z2214⟩,⟨(R Z2968 u60 60),(R (R Z6320 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z581,Z4246,(R (R Z7437 u16 16) u80 80),Z581⟩,⟨(R u29 Z1556 29),Z5122,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),(R (R Z5651 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3258,Z6556,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z6812,(R u65 Z32 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4534 u96 96),Z7587,(R (R Z983 u84 84) u87 87)⟩,⟨Z1849,Z5306,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3725,Z6966,(R u65 Z232 65)⟩,⟨Z1332,Z4730,Z7793,Z1332⟩,⟨(R u39 Z2002 39),(R (R (R Z5420 u86 86) u87 87) u96 96),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2772 120),Z6156,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z497,(R Z4078 u96 96),Z7242,Z497⟩,⟨Z1442,Z5028,Z1442,Z1442⟩,⟨Z2246,(R (R Z5540 u87 87) u96 96),Z2246,Z2246⟩,⟨Z3016,(R (R Z6344 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R Z7454 u16 16) u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5156,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u45 Z2394 45),(R Z5692 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,Z6608,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,Z6845,(R u65 Z66 65)⟩,⟨(R Z1011 u24 24),(R (R Z4580 u60 60) u124 124),Z7689,(R Z1011 u24 24)⟩,⟨Z1867,(R (R Z5335 u84 84) u87 87),Z1867,Z1867⟩,⟨Z2575,Z5960,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z288 72),Z3767,Z7022,(R u72 Z288 72)⟩,⟨Z1358,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1358,Z1358⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z5448 u86 86),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u120 Z2872 120),Z6220,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z531,Z4140,(R (R Z7306 u16 16) u80 80),Z531⟩,⟨(R u93 Z1484 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5576 u87 87),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3049 u124 124),Z6408,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4358 u60 60) u86 86) u124 124),(R (R Z7471 u16 16) u80 80),(R Z695 u16 16)⟩,⟨Z1735,Z5192,Z1735,Z1735⟩,⟨Z2456,(R Z5723 u96 96),Z2456,Z2456⟩,⟨Z3373,Z6664,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,Z6864,(R u1 Z104 1)⟩,⟨Z1160,Z4619,Z7721,Z1160⟩,⟨Z1943,(R (R Z5363 u84 84) u96 96),Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6012,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3847,Z7082,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1384,(R Z4974 u87 87),Z1384,Z1384⟩,⟨Z2157,(R (R (R Z5478 u60 60) u86 86) u124 124),Z2157,Z2157⟩,⟨(R u49 Z2895 49),(R (R Z6295 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z557,(R Z4198 u87 87),(R (R Z7407 u16 16) u80 80),Z557⟩,⟨(R u29 Z1502 29),(R Z5096 u86 86),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R Z5607 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3203,Z6516,Z3203,Z3203⟩⟩,⟨⟨(R Z774 u80 80),(R Z4403 u87 87),Z7495,(R Z774 u80 80)⟩,⟨(R Z1812 u103 103),(R Z5233 u87 87),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2485 u80 80),(R Z5752 u96 96),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3455,Z6737,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R (R Z6790 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4487 u106 106),Z7538,(R (R Z932 u84 84) u86 86)⟩,⟨Z1833,Z5280,Z1833,Z1833⟩,⟨(R u113 Z2514 113),Z5810,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3707,(R (R Z6944 u16 16) u80 80),(R Z167 u8 8)⟩,⟨Z1310,(R (R Z4698 u60 60) u124 124),Z7768,Z1310⟩,⟨(R u39 Z1978 39),(R (R (R (R Z5400 u60 60) u84 84) u106 106) u124 124),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2731,Z6088,Z2731,Z2731⟩⟩,⟨⟨Z465,Z3882,(R (R Z7192 u16 16) u80 80),Z465⟩,⟨Z1413,(R (R Z5005 u96 96) u106 106),Z1413,Z1413⟩,⟨Z2224,(R Z5523 u87 87),Z2224,Z2224⟩,⟨Z2979,(R (R Z6324 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z593,Z4252,(R (R Z7442 u16 16) u80 80),Z593⟩,⟨(R u29 Z1566 29),Z5132,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),(R (R Z5656 u96 96) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,Z6564,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,Z6829,(R u1 Z37 1)⟩,⟨(R Z988 u87 87),(R (R (R Z4543 u60 60) u96 96) u124 124),Z7600,(R Z988 u87 87)⟩,⟨Z1853,(R (R Z5314 u84 84) u86 86),Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R (R Z5861 u60 60) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z256,Z3737,Z6987,Z256⟩,⟨Z1344,Z4916,Z7806,Z1344⟩,⟨(R u39 Z2032 39),(R (R Z5426 u86 86) u87 87),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2801 39),(R (R Z6173 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z507 u106 106),Z4104,Z7251,(R Z507 u106 106)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z5042,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2253,(R (R Z5552 u87 87) u106 106),Z2253,Z2253⟩,⟨(R Z3023 u60 60),Z6352,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4319 u86 86),(R (R Z7458 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5163,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2398 45),Z5701,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3325,Z6619,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z6850,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4587,Z7696,(R u29 Z1044 29)⟩,⟨Z1871,(R Z5340 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2579 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z314,Z3793,(R (R Z7068 u16 16) u80 80),Z314⟩,⟨Z1365,(R (R Z4955 u86 86) u96 96),Z1365,Z1365⟩,⟨(R u45 Z2090 45),(R Z5453 u86 86),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z6236 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z542,Z4152,Z7346,Z542⟩,⟨(R u93 Z1488 93),(R Z5076 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z5584 u60 60) u87 87) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6424,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4363 u86 86),(R (R Z7475 u16 16) u80 80),(R Z720 u80 80)⟩,⟨Z1757,(R Z5199 u84 84),Z1757,Z1757⟩,⟨(R Z2460 u16 16),(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3413,Z6680,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,Z6873,(R u65 Z118 65)⟩,⟨(R Z1171 u24 24),(R Z4656 u106 106),Z7734,(R Z1171 u24 24)⟩,⟨Z1948,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z6028,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3854,Z7090,(R u72 Z392 72)⟩,⟨Z1390,(R Z4980 u96 96),Z1390,Z1390⟩,⟨Z2161,(R (R (R (R Z5491 u60 60) u86 86) u106 106) u124 124),Z2161,Z2161⟩,⟨(R u49 Z2908 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z562,(R Z4210 u96 96),(R (R Z7412 u16 16) u80 80),Z562⟩,⟨(R u29 Z1506 29),(R Z5102 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),Z5620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,Z6532,Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4415 u87 87),Z7500,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1817 u103 103),Z5242,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2492 49),Z5759,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3462,Z6754,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,Z6795,(R u65 Z24 65)⟩,⟨Z941,(R (R Z4504 u60 60) u124 124),Z7556,Z941⟩,⟨Z1837,(R Z5293 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2518 113),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3713,Z6949,(R u72 Z180 72)⟩,⟨Z1318,Z4706,Z7773,Z1318⟩,⟨(R u39 Z1987 39),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2751,(R (R Z6111 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z476,Z3886,(R (R Z7196 u16 16) u80 80),Z476⟩,⟨Z1418,(R Z5010 u96 96),Z1418,Z1418⟩,⟨Z2237,(R (R (R Z5529 u60 60) u87 87) u124 124),Z2237,Z2237⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z6332 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z600,(R Z4275 u84 84),(R (R Z7446 u16 16) u80 80),Z600⟩,⟨(R u93 Z1591 93),(R Z5139 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2364 109),Z5663,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3274,Z6576,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3577,Z6834,(R u1 Z41 1)⟩,⟨Z997,(R Z4550 u96 96),Z7611,Z997⟩,⟨Z1857,(R (R (R Z5320 u84 84) u86 86) u106 106),Z1857,Z1857⟩,⟨(R u113 Z2551 113),Z5868,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,Z3758,Z7001,Z267⟩,⟨Z1349,(R Z4926 u96 96),Z7814,Z1349⟩,⟨Z2067,(R (R Z5432 u86 86) u96 96),Z2067,Z2067⟩,⟨(R u120 Z2815 120),Z6192,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z511 u106 106),Z4114,(R (R Z7296 u16 16) u80 80),(R Z511 u106 106)⟩,⟨(R u29 Z1471 29),Z5049,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2266 u60 60),(R Z5557 u87 87),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3041,Z6366,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4334 u86 86),(R (R Z7462 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2420 109),(R (R Z5710 u96 96) u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,Z6632,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z6856,(R u1 Z89 1)⟩,⟨Z1105,(R Z4596 u106 106),Z7703,Z1105⟩,⟨(R u109 Z1906 109),(R Z5346 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),Z5990,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3800,(R (R Z7073 u16 16) u80 80),(R u39 Z319 39)⟩,⟨Z1374,(R Z4964 u86 86),Z1374,Z1374⟩,⟨Z2138,(R (R Z5459 u86 86) u96 96),Z2138,Z2138⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6268,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z546,(R Z4164 u106 106),(R (R Z7398 u16 16) u80 80),Z546⟩,⟨(R u93 Z1492 93),(R Z5083 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2301 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6440,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4375 u87 87),(R (R Z7479 u16 16) u80 80),(R Z745 u16 16)⟩,⟨(R Z1762 u106 106),(R (R Z5211 u86 86) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2469,(R (R (R Z5740 u60 60) u96 96) u124 124),Z2469,Z2469⟩,⟨Z3428,Z6704,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,Z6881,(R u65 Z128 65)⟩,⟨Z1254,(R (R (R Z4664 u60 60) u106 106) u124 124),Z7741,Z1254⟩,⟨Z1960,(R (R Z5375 u84 84) u106 106),Z1960,Z1960⟩,⟨(R Z2651 u56 56),(R (R Z6042 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7102,(R u1 Z408 1)⟩,⟨Z1395,Z4986,Z1395,Z1395⟩,⟨Z2197,(R Z5497 u86 86),Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,Z4219,(R (R Z7417 u16 16) u80 80),Z567⟩,⟨(R u29 Z1510 29),(R (R Z5108 u87 87) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),(R Z5637 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3216,Z6537,Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4431,Z7518,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z5253,Z1821,Z1821⟩,⟨(R u49 Z2499 49),(R (R Z5780 u60 60) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3467,Z6766,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,Z6805,(R u65 Z28 65)⟩,⟨Z959,(R Z4518 u96 96),Z7563,Z959⟩,⟨Z1845,(R (R Z5300 u60 60) u124 124),Z1845,Z1845⟩,⟨Z2522,(R Z5846 u106 106),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3719,Z6955,(R u1 Z195 1)⟩,⟨Z1327,(R (R Z4724 u60 60) u124 124),Z7777,Z1327⟩,⟨(R u39 Z1996 39),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2757 u56 56),Z6136,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z486,(R Z4064 u86 86),(R (R Z7201 u16 16) u80 80),Z486⟩,⟨Z1425,(R Z5022 u106 106),Z1425,Z1425⟩,⟨Z2241,(R (R (R Z5535 u87 87) u96 96) u106 106),Z2241,Z2241⟩,⟨Z2999,(R (R Z6340 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z607,(R (R Z4288 u84 84) u106 106),(R (R Z7450 u16 16) u80 80),Z607⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5145 u60 60) u96 96) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z5677 u60 60) u124 124),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u120 Z3298 120),Z6592,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z6839,(R u1 Z45 1)⟩,⟨Z1004,(R Z4564 u106 106),Z7623,Z1004⟩,⟨Z1862,(R (R (R Z5329 u84 84) u87 87) u96 96),Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z5902,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3762,Z7011,(R u72 Z277 72)⟩,⟨Z1354,Z4935,Z1354,Z1354⟩,⟨(R u72 Z2071 72),(R Z5441 u86 86),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u120 Z2868 120),Z6207,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z519,Z4124,(R (R Z7300 u16 16) u80 80),Z519⟩,⟨(R u29 Z1475 29),Z5060,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2277,(R (R Z5570 u87 87) u106 106),Z2277,Z2277⟩,⟨Z3045,Z6388,Z3045,Z3045⟩⟩,⟨⟨Z671,(R (R Z4343 u86 86) u106 106),(R (R Z7466 u16 16) u80 80),Z671⟩,⟨Z1729,(R (R Z5184 u60 60) u124 124),Z1729,Z1729⟩,⟨Z2435,(R (R Z5718 u96 96) u106 106),Z2435,Z2435⟩,⟨Z3351,Z6648,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,Z6860,(R u1 Z99 1)⟩,⟨(R Z1118 u24 24),(R (R Z4612 u60 60) u124 124),Z7710,(R Z1118 u24 24)⟩,⟨Z1936,(R Z5357 u84 84),Z1936,Z1936⟩,⟨(R u113 Z2603 113),Z5998,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3830,(R (R Z7077 u16 16) u80 80),(R (R Z352 u87 87) u103 103)⟩,⟨Z1380,(R (R Z4968 u87 87) u96 96),Z1380,Z1380⟩,⟨Z2151,(R Z5468 u86 86),Z2151,Z2151⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6284,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z551,(R (R Z4180 u60 60) u124 124),(R (R Z7403 u16 16) u80 80),Z551⟩,⟨(R u93 Z1498 93),(R Z5090 u86 86),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2306 45),(R Z5602 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3169,Z6500,Z3169,Z3169⟩⟩,⟨⟨Z750,(R Z4386 u87 87),(R (R Z7486 u16 16) u80 80),Z750⟩,⟨Z1789,(R Z5221 u86 86),Z1789,Z1789⟩,⟨Z2478,(R Z5745 u96 96),Z2478,Z2478⟩,⟨Z3437,(R (R Z6716 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3683,Z6900,Z141⟩,⟨(R u93 Z1281 93),(R Z4670 u106 106),Z7746,(R u93 Z1281 93)⟩,⟨Z1967,(R Z5381 u84 84),Z1967,Z1967⟩,⟨(R u120 Z2660 120),Z6060,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,Z7147,(R u65 Z434 65)⟩,⟨Z1403,(R Z4991 u96 96),Z1403,Z1403⟩,⟨Z2209,(R (R (R Z5506 u60 60) u86 86) u124 124),Z2209,Z2209⟩,⟨Z2952,(R (R Z6314 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z574,Z4235,(R (R Z7422 u16 16) u80 80),Z574⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5113 u87 87),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u45 Z2332 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3234,Z6543,Z3234,Z3234⟩⟩,⟨⟨Z894,(R Z4444 u106 106),Z7522,Z894⟩,⟨Z1825,(R Z5259 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2506 113),(R Z5796 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R (R Z6780 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37166 ok37166)
