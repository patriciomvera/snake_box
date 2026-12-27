import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s25776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11678277678) (lf 57349) (lf 57349)) (node (lf 7046897703) (lf 1080949679992766492) (lf 7046897703) (lf 7046897703)) (node (lf 57729259986953) (lf 918839883542921280) (lf 57729259986953) (lf 57729259986953)) (node (lf 1148555359906676926) (lf 8707502788712033533960) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 9597722763) (lf 16912449571) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 10603888670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200348022960848916) (lf 16107044948) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3391803) (lf 7674593210272011567118) (lf 3391803) (lf 3391803))) (node (node (lf 3288473609) (lf 783705504831881232) (lf 3288473609) (lf 3288473609)) (node (lf 846776247694688404) (lf 138550008840236) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1925315) (lf 1130512367516958732) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 936839988938145830) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663780156267462668) (lf 86871887822876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091061) (lf 105565196386356) (lf 16980091061) (lf 16980091061)) (node (lf 1080995317913796782) (lf 96767425577008) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 107212853395484))) (node (node (node (lf 1597579) (lf 100061195821110) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 94568603549726) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 1135012667535835200) (lf 59928551710789) (lf 59928551710789)) (node (lf 3293443) (lf 7674638242969750470664) (lf 3293443) (lf 3293443))) (node (node (lf 112710479093899) (lf 131948912312355) (lf 112710479093899) (lf 112710479093899)) (node (lf 62126769446957) (lf 1134993975838244894) (lf 62126769446957) (lf 62126769446957)) (node (lf 1810643) (lf 138546787385428) (lf 1810643) (lf 1810643)) (node (lf 3211591) (lf 738672806019235862) (lf 3211591) (lf 3211591))) (node (node (lf 936845489248256136) (lf 9371756716550672252944) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 100617260679318) (lf 810743596881182766) (lf 100617260679318) (lf 100617260679318)) (node (lf 7047274535) (lf 1130511268139532302) (lf 7047274535) (lf 7047274535)) (node (lf 3383707) (lf 7674737344151785357360) (lf 3383707) (lf 3383707))) (node (node (lf 4362330141) (lf 9297933718055750565916) (lf 4362330141) (lf 4362330141)) (node (lf 12953575599) (lf 12080300084) (lf 12953575599) (lf 12953575599)) (node (lf 13577312605488510795824) (lf 108862053597240) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 864780749256523806))) (node (node (node (lf 13221568645) (lf 1080971125838446656) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 7527082316872943042590) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 6443139144) (lf 130306155323533) (lf 130306155323533)) (node (lf 3260687) (lf 8707800026287440527368) (lf 3260687) (lf 3260687))) (node (node (lf 1171471) (lf 7084252365015470014480) (lf 1171471) (lf 1171471)) (node (lf 132504104607889) (lf 810742497369554988) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241820749) (lf 698139315229851656) (lf 6241820749) (lf 6241820749)) (node (lf 3359063) (lf 792723698129174564) (lf 3359063) (lf 3359063))) (node (node (lf 99516339626117) (lf 9664266256) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 95663149350958) (lf 1548467) (lf 1548467)) (node (lf 68727060930605) (lf 792718756635082774) (lf 68727060930605) (lf 68727060930605)) (node (lf 864780748316999696) (lf 1062963868517138488) (lf 864780748316999696) (lf 864780748316999696))) (node (node (lf 1400995) (lf 819740898920677404) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 864791189650931766) (lf 565315) (lf 565315)) (node (lf 68727329169461) (lf 107762542248004) (lf 68727329169461) (lf 68727329169461)) (lf 1080971123556745246))) (node (node (node (lf 11208302727) (lf 112156629106755) (lf 11208302727) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 864777995511398430) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192777) (lf 112155958083660) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326247) (lf 7674593209172499939340) (lf 3326247) (lf 3326247))) (node (node (lf 783713206245908618) (lf 711647912404434960) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 918828887084433452) (lf 1482805) (lf 1482805)) (node (lf 17114587295) (lf 85221278810120) (lf 17114587295) (lf 17114587295)) (node (lf 3162467) (lf 936838889426518052) (lf 3162467) (lf 3162467))) (node (node (lf 819742003734659206) (lf 139647641436176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 139649654702126) (lf 4362575925) (lf 4362575925)) (node (lf 9298240007368015970476) (lf 1130534359360454692) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 1144021517400522768) (lf 1071971067906293840) (lf 1144021517400522768) (lf 1144021517400522768))) (node (node (lf 88859811120685952352403462) (lf 10469572636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878448541828) (lf 138550679928886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727329366109) (lf 1130533262801600592) (lf 68727329366109) (lf 68727329366109)) (lf 918828892922937388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790088998453300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 1080949679992782876) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874249) (lf 12885590080) (lf 57729796874249) (lf 57729796874249)) (node (lf 2089153) (lf 738665109437841416) (lf 2089153) (lf 2089153))) (node (node (lf 1155085) (lf 17046683715) (lf 1155085) (lf 1155085)) (node (lf 26941189365777) (lf 138549069316126) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104422856248672326) (lf 16107044950) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3375425) (lf 1062927584633225230) (lf 3375425) (lf 3375425))) (node (node (lf 114908697059469) (lf 783705506442493968) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772698647) (lf 1080958476085788716) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876069) (lf 137998105378828) (lf 1876069) (lf 1876069)) (node (lf 3342711) (lf 8781713119864653971494) (lf 3342711) (lf 3342711))) (node (node (lf 990895282651873428) (lf 8855148809891132719132) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 9371810779537410097204) (lf 1564735) (lf 1564735)) (node (lf 1974385) (lf 891809493645049904) (lf 1974385) (lf 1974385)) (lf 1134996726765027356))) (node (node (node (lf 872488965) (lf 1135014320695902262) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 8855211861385427648542) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 1144019866924875840) (lf 44535388872717) (lf 44535388872717)) (node (lf 3482023) (lf 891787497708126216) (lf 3482023) (lf 3482023))) (node (node (lf 95118293082253) (lf 139646433230915) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703057) (lf 9372080983420424912926) (lf 7583703057) (lf 7583703057)) (node (lf 1827027) (lf 1144052852273938516) (lf 1827027) (lf 1827027)) (node (lf 3293515) (lf 738672809240461334) (lf 3293515) (lf 3293515))) (node (node (lf 10134659219) (lf 819734302656217104) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 100067235512366) (lf 3825655861) (lf 3825655861)) (node (lf 16040911047) (lf 1062934733740933134) (lf 16040911047) (lf 16040911047)) (node (lf 3506559) (lf 8707800048277673082928) (lf 3506559) (lf 3506559))) (node (node (lf 6510092319) (lf 95667980976156) (lf 6510092319) (lf 6510092319)) (node (lf 12819292319) (lf 139650057355316) (lf 12819292319) (lf 12819292319)) (node (lf 132507192107217) (lf 10402725944) (lf 132507192107217) (lf 132507192107217)) (lf 918823944785068062))) (node (node (node (lf 11074183301) (lf 1335368) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 8855247890182446678046) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 131948912312392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3326231) (lf 8781713103371979554824) (lf 3326231) (lf 3326231))) (node (node (lf 9961376916589078724614) (lf 702640712344371216) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1080969475564863632) (lf 7084369473998944649260) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6241755165) (lf 747682759421771784) (lf 6241755165) (lf 6241755165)) (node (lf 3359067) (lf 8707655926492527198244) (lf 3359067) (lf 3359067))) (node (node (lf 47832446984211) (lf 1143993478645612560) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564851) (lf 112161863598126) (lf 1564851) (lf 1564851)) (node (lf 110016382146554406048989228) (lf 1062934734277804054) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 918841536031588368) (lf 7674737355146901635140) (lf 918841536031588368) (lf 918841536031588368))) (node (node (lf 6778363941) (lf 819740899860201500) (lf 6778363941) (lf 6778363941)) (node (lf 1614019) (lf 9371810780636921724982) (lf 1614019) (lf 1614019)) (node (lf 69826975162455) (lf 1071964473856475204) (lf 69826975162455) (lf 69826975162455)) (lf 1144001175226703902))) (node (node (node (lf 13355835527) (lf 1135019264605519939) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 9371810767442782191646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716465226405969936) (lf 1144026463994544204) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3440941) (lf 8707800028486463782924) (lf 3440941) (lf 3440941))) (node (node (lf 9346855575561) (lf 6420241635954756255760) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 1144008871808401452) (lf 64325255864357) (lf 64325255864357)) (node (lf 843811) (lf 1130534357481406472) (lf 843811) (lf 843811)) (node (lf 3342691) (lf 90167738957860) (lf 3342691) (lf 3342691))) (node (node (lf 1220745) (lf 1143993478645710864) (lf 1220745) (lf 1220745)) (node (lf 4094074925) (lf 95663954772014) (lf 4094074925) (lf 4094074925)) (node (lf 62129856929839) (lf 137999849816102) (lf 62129856929839) (lf 62129856929839)) (lf 878296495806578716)) (node (node (lf 1035927981531652258) (lf 1144000075715379228) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736542807803314182) (lf 1080963973643927606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 14020088513050675216444) (lf 130852286480488) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (node (lf 3825606665) (lf 1144000075715575836) (lf 3825606665) (lf 3825606665)) (node (lf 12175328511995280900106) (lf 138551351017536) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16980517057) (lf 6494001586253917896712) (lf 16980517057) (lf 16980517057))) (node (node (lf 42334217674757) (lf 131948912214083) (lf 42334217674757) (lf 42334217674757)) (node (lf 7583703087) (lf 1080950779504394270) (lf 7583703087) (lf 7583703087)) (node (lf 761931) (lf 16912449632) (lf 761931) (lf 761931)) (node (lf 3522881) (lf 6493992585651732906004) (lf 3522881) (lf 3522881))) (node (node (lf 97316510998665) (lf 7084360451406527102992) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633159703) (lf 1135001672419557420) (lf 65424633159703) (lf 65424633159703)) (node (lf 7315693637) (lf 738675560569667598) (lf 7315693637) (lf 7315693637)) (node (lf 3375485) (lf 936845484885475376) (lf 3375485) (lf 3375485))) (node (node (lf 2080563215) (lf 6715389547731715719196) (lf 2080563215) (lf 2080563215)) (node (lf 8523358271) (lf 1144013269854912564) (lf 8523358271) (lf 8523358271)) (node (lf 62129856913489) (lf 96767425970224) (lf 62129856913489) (lf 62129856913489)) (lf 774706001822973982))) (node (node (node (lf 2483134469) (lf 12886237248) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 95668115193886) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 13690830920) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 3211529) (lf 7305793433487435923464) (lf 3211529) (lf 3211529))) (node (node (lf 112710479093893) (lf 1144046259834699888) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318524526737) (lf 783720898934194220) (lf 97318524526737) (lf 97318524526737)) (node (lf 2056395) (lf 1144046255204073568) (lf 2056395) (lf 2056395)) (node (lf 3457357) (lf 792716004769005590) (lf 3457357) (lf 3457357))) (node (node (lf 1220629) (lf 7527136352371890192400) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 9371765740242601426990) (lf 499763) (lf 499763)) (node (lf 7584161865) (lf 792718756500865044) (lf 7584161865) (lf 7584161865)) (node (lf 734173610343907344) (lf 96764942942256) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 6510092305) (lf 9371729701549977747484) (lf 6510092305) (lf 6510092305)) (node (lf 17114325151) (lf 1080962874132316212) (lf 17114325151) (lf 17114325151)) (node (lf 16175177937) (lf 130852286480440) (lf 16175177937) (lf 16175177937)) (lf 13087522846))) (node (node (node (lf 1105927) (lf 131954482479176) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 7527091324072197799966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 1144046255204073544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3490077) (lf 666609714423037964) (lf 3490077) (lf 3490077))) (node (node (lf 87420906365063) (lf 9371648630159615164432) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691405331) (lf 7527136367765052981292) (lf 3691405331) (lf 3691405331)) (node (lf 16980353181) (lf 85221278416904) (lf 16980353181) (lf 16980353181)) (node (lf 3490139) (lf 936838887815708708) (lf 3490139) (lf 3490139))) (node (node (lf 10256777044238822162438) (lf 8855355968876922372112) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 8855355985369596788782) (lf 1466539) (lf 1466539)) (node (lf 139104396091597) (lf 90170355810340) (lf 139104396091597) (lf 139104396091597)) (node (lf 79170474893328) (lf 8707800059272789360708) (lf 79170474893328) (lf 79170474893328))) (node (node (lf 810742502000967812) (lf 864776895194464284) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 1144014369366540342) (lf 1613893) (lf 1613893)) (node (lf 2056315) (lf 108862053875782) (lf 2056315) (lf 2056315)) (lf 783720904101576748))) (node (node (node (lf 7305658333200028598407) (lf 704579) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 1080950779504295966) (lf 131403519221927) (lf 131403519221927)) (node (lf 16107839692) (lf 1144026463994560588) (lf 16107839692) (lf 16107839692)) (node (lf 3457327) (lf 6125057700878335901710) (lf 3457327) (lf 3457327))) (node (node (lf 1140973577) (lf 7527046280379342618640) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025196665124454420) (lf 918828888426643500) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1990885) (lf 1130481581190922252) (lf 1990885) (lf 1990885)) (node (lf 3309929) (lf 792724797640802342) (lf 3309929) (lf 3309929))) (node (node (lf 221203) (lf 9298239956233342550032) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 1135002771931267118) (lf 8389107757) (lf 8389107757)) (node (lf 69826438291503) (lf 936839992360697894) (lf 69826438291503) (lf 69826438291503)) (lf 878301993364799516)) (node (node (lf 3288653861) (lf 9298077833243826683932) (lf 3288653861) (lf 3288653861)) (node (lf 13356253318) (lf 1135007169977778230) (lf 13356253318) (lf 13356253318)) (node (lf 2089087) (lf 1071986464089030764) (lf 2089087) (lf 2089087)) (lf 1080958479508570156)))) (node (node (node (node (lf 1335431) (lf 1144021519816441908) (lf 1335431) (lf 1335431)) (node (lf 10920724719606016802824) (lf 6420241643651337650206) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1679437) (lf 1080969471202066496) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 8707610875103090622472) (lf 3195139) (lf 3195139))) (node (node (lf 86321394720907) (lf 139651063988308) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362477613) (lf 1080950779504410654) (lf 4362477613) (lf 4362477613)) (node (lf 778267) (lf 139654889193596) (lf 778267) (lf 778267)) (node (lf 3260741) (lf 738671709728833556) (lf 3260741) (lf 3260741))) (node (node (lf 792713258540826760) (lf 810727103401459728) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93696104730988573316399126) (lf 9372026947921477763116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15906676901) (lf 85221681070094) (lf 15906676901) (lf 15906676901)) (node (lf 3473789) (lf 7305793455477668479024) (lf 3473789) (lf 3473789))) (node (node (lf 999903581552459926) (lf 94568469331996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 8855355988668131672116) (lf 4228243487) (lf 4228243487)) (node (lf 62129722695729) (lf 96767426068528) (lf 62129722695729) (lf 62129722695729)) (lf 878297595452440606))) (node (node (node (lf 78582687194285503361908741) (lf 107215269298240) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 90673421184014633310388236) (lf 8855220868584682405918) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886871749) (lf 1144026463994478664) (lf 130305886871749) (lf 130305886871749)) (node (lf 3244301) (lf 7674737322161552801800) (lf 3244301) (lf 3244301))) (node (node (lf 7527046280383705464964) (lf 6346382602065745772560) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849681) (lf 9371729710346070769708) (lf 132503030849681) (lf 132503030849681)) (node (lf 6510321749) (lf 698134917183275016) (lf 6510321749) (lf 6510321749)) (node (lf 3244369) (lf 7305658340891777351716) (lf 3244369) (lf 3244369))) (node (node (lf 12147925139) (lf 8855301925681393827856) (lf 12147925139) (lf 12147925139)) (node (lf 516123) (lf 8855301942174068244526) (lf 516123) (lf 516123)) (node (lf 9224444023324234301610) (lf 1062934734143586324) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 878297594512916496) (lf 936856480001851448) (lf 878297594512916496) (lf 878297594512916496))) (node (node (lf 352291) (lf 810733700605444124) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 9298239976024551850036) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1085498367919390896) (lf 891820486613844036) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 89620801650718))) (node (node (node (lf 4764917767) (lf 13691805772) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 9371765731446508404766) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388905489) (lf 13690994764) (lf 44535388905489) (lf 44535388905489)) (node (lf 3473695) (lf 738667308461096972) (lf 3473695) (lf 3473695))) (node (node (lf 96217938911367) (lf 7084261372214724771856) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 864785692898099244) (lf 16308936883) (lf 16308936883)) (node (lf 6510338079) (lf 891797947497889800) (lf 6510338079) (lf 6510338079)) (node (lf 3473761) (lf 882795693897973796) (lf 3473761) (lf 3473761))) (node (node (lf 12282224791) (lf 9664380944) (lf 12282224791) (lf 12282224791)) (node (lf 2056363) (lf 11677646894) (lf 2056363) (lf 2056363)) (node (lf 139104127393965) (lf 90170356203556) (lf 139104127393965) (lf 139104127393965)) (node (lf 1080971122617221136) (lf 8707800060372300988486) (lf 1080971122617221136) (lf 1080971122617221136))) (node (node (lf 8412526040113556504708) (lf 8855301932278463594524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 12214501430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089211) (lf 1130534361642156102) (lf 2089211) (lf 2089211)) (lf 864785690750451747))) (node (node (node (lf 9731907717) (lf 1597536) (lf 9731907717) (lf 9731907717)) (node (lf 8781505959783715651750) (lf 918821191845249054) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 9372026965513663807564) (lf 5839167571) (lf 5839167571)) (node (lf 3522869) (lf 7305649321597894688782) (lf 3522869) (lf 3522869))) (node (node (lf 1140957193) (lf 8855211853688846254096) (lf 1140957193) (lf 1140957193)) (node (lf 846776247694688404) (lf 11543412780) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990887) (lf 137998104985612) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 882796790993584166) (lf 3285391) (lf 3285391))) (node (node (lf 1269907) (lf 6641539521041959993372) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 9372080992216517935150) (lf 12953559197) (lf 12953559197)) (node (lf 140203773485231) (lf 1062940781927301158) (lf 140203773485231) (lf 140203773485231)) (lf 10940022812)) (node (node (lf 3825606695) (lf 131951865233436) (lf 3825606695) (lf 3825606695)) (node (lf 57729259987013) (lf 105559559307328) (lf 57729259987013) (lf 57729259987013)) (node (lf 14093884496544902529086) (lf 5460866824533992112136) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1135001672419401772))))) (node (node (node (node (node (lf 90117) (lf 95668451147822) (lf 90117) (lf 90117)) (node (lf 7046750217) (lf 1134992876326518812) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874309) (lf 8855355995265201438784) (lf 57729796874309) (lf 57729796874309)) (node (lf 2089213) (lf 666607519426314248) (lf 2089213) (lf 2089213))) (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 10603905054) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879316) (lf 16912449620) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3440955) (lf 792711603501269006) (lf 3440955) (lf 3440955))) (node (node (lf 82209907429028706310520840) (lf 7527055287578597376016) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 103366241058964) (lf 139649520484396) (lf 103366241058964) (lf 103366241058964)) (node (lf 1925283) (lf 936833944040112140) (lf 1925283) (lf 1925283)) (node (lf 3277173) (lf 8707800042780114944038) (lf 3277173) (lf 3277173))) (node (node (lf 103914386137229) (lf 711654508668895260) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 864790090139303988) (lf 12684992669) (lf 12684992669)) (node (lf 1144046262788374702) (lf 138000520904752) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 89620667432988))) (node (node (node (lf 1597587) (lf 107214598209590) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 774706002963824670) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 1144019866924793920) (lf 42336231399437) (lf 42336231399437)) (node (lf 3318163) (lf 792708308187611144) (lf 3318163) (lf 3318163))) (node (node (lf 86321394720901) (lf 138549404860512) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695672337) (lf 1144001175227203614) (lf 62125695672337) (lf 62125695672337)) (node (lf 1810635) (lf 139646433230932) (lf 1810635) (lf 1810635)) (node (lf 3227975) (lf 7231862349700968775702) (lf 3227975) (lf 3227975))) (node (node (lf 936845489248239752) (lf 7084369458605781860368) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 104465886920854) (lf 7084369475098456277038) (lf 104465886920854) (lf 104465886920854)) (node (lf 7449927751) (lf 1130512367651176462) (lf 7449927751) (lf 7449927751)) (node (lf 3408255) (lf 891809490222497840) (lf 3408255) (lf 3408255))) (node (node (lf 6509813789) (lf 9371720694350722990108) (lf 6509813789) (lf 6509813789)) (node (lf 12953575583) (lf 12080382004) (lf 12953575583) (lf 12953575583)) (node (lf 13577312605488242360368) (lf 138001997414456) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 864777994370547742))) (node (node (node (lf 10000375941) (lf 1135012667535679552) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 98966650126366) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629957) (lf 131948912214088) (lf 130306960629957) (lf 130306960629957)) (node (lf 3457297) (lf 8781587002582412951560) (lf 3457297) (lf 3457297))) (node (node (lf 25840603766799) (lf 702640711539064848) (lf 25840603766799) (lf 25840603766799)) (node (lf 1080969475564880044) (lf 8855247897879028072492) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8389369941) (lf 698140414741495816) (lf 8389369941) (lf 8389369941)) (node (lf 3408215) (lf 7231916400593078714404) (lf 3408215) (lf 3408215))) (node (node (lf 810733704834072708) (lf 79171280240656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548459) (lf 95663954657326) (lf 1548459) (lf 1548459)) (node (lf 62129722466349) (lf 85222217941014) (lf 62129722466349) (lf 62129722466349)) (node (lf 878307490117713936) (lf 1071971067906097208) (lf 878307490117713936) (lf 878307490117713936))) (node (node (lf 1466531) (lf 7527091322972686172188) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 864791190456238134) (lf 581699) (lf 581699)) (node (lf 13724936101522781798452) (lf 138001863475268) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1134996726899245086))) (node (node (node (lf 13355786375) (lf 1080976071694614604) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 864777996316704798) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750363153) (lf 112156629172300) (lf 53331750363153) (lf 53331750363153)) (node (lf 3457321) (lf 792710503989641228) (lf 3457321) (lf 3457321))) (node (node (lf 783713206245908614) (lf 8855148803294062952464) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 29140480991253) (lf 94564443029548) (lf 29140480991253) (lf 29140480991253)) (node (lf 1585320401457348688) (lf 137997836943368) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195235) (lf 936838890231824420) (lf 3195235) (lf 3195235))) (node (node (lf 10134659209) (lf 79171280338960) (lf 10134659209) (lf 10134659209)) (node (lf 4362575917) (lf 95663283666990) (lf 4362575917) (lf 4362575917)) (node (lf 9298226494919463764140) (lf 792724804284579878) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 734173611149213724) (lf 8781713142954398154832) (lf 734173611149213724) (lf 734173611149213724))) (node (node (lf 100617059360903) (lf 85768350007324) (lf 100617059360903) (lf 100617059360903)) (node (lf 125357547602052) (lf 139650191573046) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727329366077) (lf 1130534362313244752) (lf 68727329366077) (lf 68727329366077)) (lf 918841537910636588)))) (node (node (node (node (lf 1106053) (lf 878307492533633076) (lf 1106053) (lf 1106053)) (node (lf 3825508361) (lf 1134992876326535196) (lf 3825508361) (lf 3825508361)) (node (lf 1663051) (lf 12885606464) (lf 1663051) (lf 1663051)) (node (lf 17114734785) (lf 7674584199774221926408) (lf 17114734785) (lf 17114734785))) (node (node (lf 24740957888523) (lf 17047249022) (lf 24740957888523) (lf 24740957888523)) (node (lf 62125695688749) (lf 139648580960286) (lf 62125695688749) (lf 62125695688749)) (node (lf 12617996332616565440534) (lf 16912449622) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3408193) (lf 8707800029585975410702) (lf 3408193) (lf 3408193))) (node (node (lf 97316511015049) (lf 8855220860888101011472) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424767508519) (lf 1144008871808499756) (lf 65424767508519) (lf 65424767508519)) (node (lf 7315726437) (lf 1062934733606715404) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 1071947978699030566) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 9297870667660967264284) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 12080185396) (lf 4362592311) (lf 4362592311)) (node (lf 62129856946281) (lf 1130512369932877872) (lf 62129856946281) (lf 62129856946281)) (lf 1135014318951071772))) (node (node (node (lf 1409359877) (lf 107215269199936) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9298239982621621616704) (lf 59928820162573) (lf 59928820162573)) (node (lf 3514795) (lf 936823494652919816) (lf 3514795) (lf 3514795))) (node (node (lf 112710479126669) (lf 1135039055815114787) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446929) (lf 6715398563727063498796) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827019) (lf 131948912312406) (lf 1827019) (lf 1827019)) (node (lf 3375437) (lf 738672810045767702) (lf 3375437) (lf 3375437))) (node (node (lf 12013707411) (lf 819734303461523472) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 819750795330633774) (lf 4362543159) (lf 4362543159)) (node (lf 16040911015) (lf 1130533258372415502) (lf 16040911015) (lf 16040911015)) (node (lf 3539327) (lf 8781587024572645507120) (lf 3539327) (lf 3539327))) (node (node (lf 4362313745) (lf 783712103512260636) (lf 4362313745) (lf 4362313745)) (node (lf 17114325175) (lf 98962489638964) (lf 17114325175) (lf 17114325175)) (node (lf 16175194321) (lf 16845176888) (lf 16175194321) (lf 16175194321)) (lf 918841536971112478))) (node (node (node (lf 13221666949) (lf 1597512) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 9297969747952281223198) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 138546787385416) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3375389) (lf 6051171644292049518604) (lf 3375389) (lf 3375389))) (node (node (lf 9961448974183116652550) (lf 702640713149677584) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 8389369885) (lf 1130494775062216712) (lf 8389369885) (lf 8389369885)) (node (lf 3391835) (lf 8781442902787499622436) (lf 3391835) (lf 3391835))) (node (node (lf 47832447049751) (lf 112159850332176) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 918829987132964910) (lf 1564843) (lf 1564843)) (node (lf 139104127639757) (lf 1130533258909286422) (lf 139104127639757) (lf 139104127639757)) (node (lf 10939924496) (lf 891820485338775620) (lf 10939924496) (lf 10939924496))) (node (node (lf 29140078338053) (lf 819740900531290140) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630403) (lf 100061330079798) (lf 1630403) (lf 1630403)) (node (lf 69826975031351) (lf 138001863573572) (lf 69826975031351) (lf 69826975031351)) (lf 1144003926154002462))) (node (node (node (lf 11208417415) (lf 1135019269370642508) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510351) (lf 918821190503039006) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716473473078755344) (lf 112156629188684) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3457325) (lf 8781587004781436207116) (lf 3457325) (lf 3457325))) (node (node (lf 1140973581) (lf 6641602564839673528336) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864341) (lf 112161729380396) (lf 64325255864341) (lf 64325255864341)) (node (lf 106994141370981130044981282) (lf 137997837041672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178857) (lf 90167873175588) (lf 3178857) (lf 3178857))) (node (node (lf 10067542152) (lf 1080943082923098128) (lf 10067542152) (lf 10067542152)) (node (lf 4094074909) (lf 1080959575597432878) (lf 4094074909) (lf 4094074909)) (node (lf 62129856897071) (lf 882796796832153638) (lf 62129856897071) (lf 62129856897071)) (lf 783715955829489692)) (node (node (lf 1035923583015338118) (lf 112160655638556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 1135007169977679926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14020088513050138345532) (lf 138004682096744) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 94563637682220)))) (node (node (node (node (lf 1597573) (lf 98961684193332) (lf 1597573) (lf 1597573)) (node (lf 7046897713) (lf 9298239962830412316700) (lf 7046897713) (lf 7046897713)) (node (lf 15772262603) (lf 139650862661696) (lf 15772262603) (lf 15772262603)) (node (lf 1974465) (lf 747672308692598792) (lf 1974465) (lf 1974465))) (node (node (lf 42334217805837) (lf 138546787287107) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622097) (lf 1134993975838146590) (lf 35737416622097) (lf 35737416622097)) (node (lf 761883) (lf 17046683744) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 7231862348601457147924) (lf 3547567) (lf 3547567))) (node (node (lf 114908697043081) (lf 810727102596153360) (lf 114908697043081) (lf 114908697043081)) (node (lf 93694038668630720082395158) (lf 1080958476085887020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852564549) (lf 747682759824424974) (lf 7852564549) (lf 7852564549)) (node (lf 3391869) (lf 96764003024944) (lf 3391869) (lf 3391869))) (node (node (lf 86441664369572064459407374) (lf 7084324429206577840156) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 112162266251316) (lf 4228309039) (lf 4228309039)) (node (lf 62129856913457) (lf 138000521297968) (lf 62129856913457) (lf 62129856913457)) (lf 878296495940796446))) (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 783713202218582046) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 112156629106760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 3326217) (lf 7674728314962298044424) (lf 3326217) (lf 3326217))) (node (node (lf 112711552966797) (lf 1144052852273938499) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 783720899605282860) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663131) (lf 1144052852273938528) (lf 1663131) (lf 1663131)) (node (lf 3490125) (lf 792716005708529686) (lf 3490125) (lf 3490125))) (node (node (lf 46732801187861) (lf 105562780467216) (lf 46732801187861) (lf 46732801187861)) (node (lf 499755) (lf 7527136368864564609070) (lf 499755) (lf 499755)) (node (lf 13282160193960349040712) (lf 1130511268542185492) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 878288798419763216) (lf 8781713125362212110384) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 1297071879068286992) (lf 7084360458003596869660) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 1581121) (lf 1080962874132398132) (lf 1581121) (lf 1581121)) (node (lf 16175177905) (lf 138004682096696) (lf 16175177905) (lf 16175177905)) (lf 86867056287774))) (node (node (node (lf 1006706695) (lf 138551552344136) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 819742000042917918) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1144052852273938504) (lf 1712209) (lf 1712209)) (node (lf 3522845) (lf 666609717644263436) (lf 3522845) (lf 3522845))) (node (node (lf 96216999387271) (lf 6420178585559972954128) (lf 96216999387271) (lf 96216999387271)) (node (lf 7717969971) (lf 105564659515436) (lf 7717969971) (lf 7717969971)) (node (lf 1826911) (lf 137997836550152) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 90166933258276) (lf 3318163) (lf 3318163))) (node (node (lf 10671546515) (lf 9298077826646756917264) (lf 10671546515) (lf 10671546515)) (node (lf 1466523) (lf 9298077843139431333934) (lf 1466523) (lf 1466523)) (node (lf 132507057627309) (lf 90168208326692) (lf 132507057627309) (lf 132507057627309)) (node (lf 107212048072720) (lf 8781587035567761784900) (lf 107212048072720) (lf 107212048072720))) (node (node (lf 1026919682631049378) (lf 7527136358968959959068) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 112162400469046) (lf 46734412161093) (lf 46734412161093)) (node (lf 1024123) (lf 138001997692998) (lf 1024123) (lf 1024123)) (lf 783720897659125804))) (node (node (node (lf 1122313) (lf 1597526) (lf 1122313) (lf 1122313)) (node (lf 131403519221903) (lf 112160789856286) (lf 131403519221903) (lf 131403519221903)) (node (lf 131955422757008) (lf 1080976068271931468) (lf 131955422757008) (lf 131955422757008)) (node (lf 3244337) (lf 6493992582353198022670) (lf 3244337) (lf 3244337))) (node (node (lf 3288473615) (lf 94567664025616) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593222676) (lf 8855355984270085161004) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1876163) (lf 738675560435449868) (lf 1876163) (lf 1876163)) (node (lf 3195245) (lf 7674638259462424887334) (lf 3195245) (lf 3195245))) (node (node (lf 221195) (lf 9372026932528314974224) (lf 221195) (lf 221195)) (node (lf 8389107741) (lf 1144009971320225838) (lf 8389107741) (lf 8389107741)) (node (lf 132507192090799) (lf 1130517866820010022) (lf 132507192090799) (lf 132507192090799)) (lf 864780749122306076)) (node (node (lf 3825524773) (lf 10469670940) (lf 3825524773) (lf 3825524773)) (node (lf 126457193447558) (lf 1144014369366736950) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826975227999) (lf 1130534364192292972) (lf 69826975227999) (lf 69826975227999)) (lf 1080958476085649452)))) (node (node (node (node (lf 1597575) (lf 918834384642531382) (lf 1597575) (lf 1597575)) (node (lf 10920940896786848202788) (lf 6715389548831227346974) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 44535388921925) (lf 1135012667535818816) (lf 44535388921925) (lf 44535388921925)) (node (lf 3219847) (lf 792708304966385672) (lf 3219847) (lf 3219847))) (node (node (lf 95117487743115) (lf 131954482479190) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 1134993975838162974) (lf 3288702993) (lf 3288702993)) (node (lf 680011) (lf 6443155540) (lf 680011) (lf 680011)) (node (lf 3293509) (lf 747678905762365460) (lf 3293509) (lf 3293509))) (node (node (lf 936828446616682632) (lf 810727104206766096) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 855784546461073558) (lf 9372080991117006307372) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15369543845) (lf 137998239203342) (lf 15369543845) (lf 15369543845)) (node (lf 3506557) (lf 7674728336952530599984) (lf 3506557) (lf 3506557))) (node (node (lf 999903581552459918) (lf 774704903452196892) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341871) (lf 9298077846437966217268) (lf 8523341871) (lf 8523341871)) (node (lf 62129722499121) (lf 96767426084912) (lf 62129722499121) (lf 62129722499121)) (lf 810734798842003486))) (node (node (node (lf 9463472261) (lf 105564055797824) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 9297942726354516951070) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 786504) (lf 121510062301381) (lf 121510062301381)) (node (lf 3162383) (lf 891787499989942280) (lf 3162383) (lf 3162383))) (node (node (lf 7527046286980976582794) (lf 6420169578360718196752) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 7084360466799689891884) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321741) (lf 1130480481410842632) (lf 6510321741) (lf 6510321741)) (node (lf 3375445) (lf 7674593222366639472676) (lf 3375445) (lf 3375445))) (node (node (lf 10537312389) (lf 9298023783451228373008) (lf 10537312389) (lf 10537312389)) (node (lf 417835) (lf 9298023799943902789678) (lf 417835) (lf 417835)) (node (lf 1941613) (lf 1130533258775068692) (lf 1941613) (lf 1941613)) (node (lf 810727102260609040) (lf 107759119401016) (lf 810727102260609040) (lf 810727102260609040))) (node (node (lf 417827) (lf 810733701276532764) (lf 417827) (lf 417827)) (node (lf 12953575601) (lf 9372080995515052818484) (lf 12953575601) (lf 12953575601)) (node (lf 7986913395) (lf 1130512371275055172) (lf 7986913395) (lf 7986913395)) (lf 86867861594142))) (node (node (node (lf 4765048839) (lf 112155823800387) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 864777994706092062) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192781) (lf 131955086458956) (lf 62128917192781) (lf 62128917192781)) (node (lf 3490079) (lf 7231862344203410636812) (lf 3490079) (lf 3490079))) (node (node (lf 6420178585566483398790) (lf 7526983229984559317008) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12282388627) (lf 8855301941074556616748) (lf 12282388627) (lf 12282388627)) (node (lf 8523604055) (lf 1130512367248523272) (lf 8523604055) (lf 8523604055)) (node (lf 3490145) (lf 7674737337554715590692) (lf 3490145) (lf 3490145))) (node (node (lf 12282159239) (lf 9664462864) (lf 12282159239) (lf 12282159239)) (node (lf 2056347) (lf 11677728814) (lf 2056347) (lf 2056347)) (node (lf 9298240007368016167116) (lf 1062939682415673380) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 1134986279256612880) (lf 8781587036667273412678) (lf 1134986279256612880) (lf 1134986279256612880))) (node (node (lf 1368103) (lf 9298023790048298139676) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 12214517814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056435) (lf 114359612014672) (lf 2056435) (lf 2056435)) (lf 864785690951942188))) (node (node (node (lf 79174032212100) (lf 16107462768) (lf 79174032212100) (lf 79174032212100)) (node (lf 8781442908838841073806) (lf 8855355976573503766558) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 133055068520594) (lf 9372081008709192351820) (lf 133055068520594) (lf 133055068520594)) (node (lf 3359031) (lf 738668411193950222) (lf 3359031) (lf 3359031))) (node (node (lf 3288473613) (lf 9297933711458680799248) (lf 3288473613) (lf 3288473613)) (node (lf 103366241173668) (lf 11543429164) (lf 103366241173668) (lf 103366241173668)) (node (lf 1892547) (lf 882790748511567884) (lf 1892547) (lf 1892547)) (node (lf 3375473) (lf 936839987327336486) (lf 3375473) (lf 3375473))) (node (node (lf 1269899) (lf 7084261378811794538524) (lf 1269899) (lf 1269899)) (node (lf 16980123837) (lf 100067638165556) (lf 16980123837) (lf 16980123837)) (node (lf 140203773452463) (lf 1130533259983028262) (lf 140203773452463) (lf 140203773452463)) (lf 10469531676)) (node (node (lf 3288653833) (lf 138548935098396) (lf 3288653833) (lf 3288653833)) (node (lf 40136939708425) (lf 1144019866924679232) (lf 40136939708425) (lf 40136939708425)) (node (lf 14093884496544902398014) (lf 630578718380752904) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1135014320024813612))))) (node (node (node (node (node (lf 90119) (lf 95663954616366) (lf 90119) (lf 90119)) (node (lf 3825606693) (lf 1144000075715477532) (lf 3825606693) (lf 3825606693)) (node (lf 44535120437257) (lf 9298077853035035983936) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114833137) (lf 6125057697579801018376) (lf 17114833137) (lf 17114833137))) (node (node (lf 13624270987) (lf 16912449603) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 10603986974) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262509764628) (lf 17046683732) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3522875) (lf 7674638246268285353998) (lf 3522875) (lf 3522875))) (node (node (lf 79724190736521) (lf 95667175669776) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 94563772039212) (lf 1499191) (lf 1499191)) (node (lf 1990819) (lf 1130517865075179532) (lf 1990819) (lf 1990819)) (node (lf 3309941) (lf 8781587019075087368230) (lf 3309941) (lf 3309941))) (node (node (lf 846763051944411276) (lf 711654508803112988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 864790090944610356) (lf 16980091053) (lf 16980091053)) (node (lf 1144046262788341934) (lf 882802294390292528) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 107212853477404))) (node (node (node (lf 7158066364012550996100) (lf 100062001127478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 774706003098042398) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 1080969471202164800) (lf 59928551710733) (lf 59928551710733)) (node (lf 3449251) (lf 8707655911099364409352) (lf 3449251) (lf 3449251))) (node (node (lf 95117487743109) (lf 138546787385411) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477585) (lf 9298239963929923944478) (lf 4362477585) (lf 4362477585)) (node (lf 2056413) (lf 1135039055815114836) (lf 2056413) (lf 2056413)) (node (lf 3293511) (lf 7305649325995941199894) (lf 3293511) (lf 3293511))) (node (node (lf 1543675923) (lf 7527091316375616405520) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 819750794525327406) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7986798663) (lf 85221681463310) (lf 7986798663) (lf 7986798663)) (node (lf 3441023) (lf 8707755012281399296048) (lf 3441023) (lf 3441023))) (node (node (lf 4362330129) (lf 783712101901647900) (lf 4362330129) (lf 4362330129)) (node (lf 17114341567) (lf 131953475846196) (lf 17114341567) (lf 17114341567)) (node (lf 13577312604388730732592) (lf 114359611818040) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 878307491057238046))) (node (node (node (lf 11074117765) (lf 1135014321366990912) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 810734800117071902) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 139646433132616) (lf 130305886822541) (lf 130305886822541)) (node (lf 3391763) (lf 1062924286098735112) (lf 3391763) (lf 3391763))) (node (node (lf 25840603750411) (lf 7526974222785304559632) (lf 25840603750411) (lf 25840603750411)) (node (lf 1080961229026328720) (lf 9297969755648862617644) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6241820701) (lf 1130485978969063432) (lf 6241820701) (lf 6241820701)) (node (lf 3424599) (lf 7305703376888051138596) (lf 3424599) (lf 3424599))) (node (node (lf 1237015) (lf 1080943082922901520) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 1080959575597318190) (lf 1548443) (lf 1548443)) (node (lf 68726792429613) (lf 1130511268676403222) (lf 68726792429613) (lf 68726792429613)) (node (lf 89619861930000) (lf 129749620686904) (lf 89619861930000) (lf 89619861930000))) (node (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 8855301946572114755638) (lf 614467) (lf 614467)) (node (lf 13724904574675183108148) (lf 1062957274601717828) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 1134993975838007326))) (node (node (node (lf 10134610055) (lf 1080976073842098252) (lf 10134610055) (lf 10134610055)) (node (lf 91277957880799342247591950) (lf 8855301933377975222302) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843385361) (lf 1080976068271833164) (lf 62127843385361) (lf 62127843385361)) (node (lf 3375405) (lf 882782497342423052) (lf 3375405) (lf 3375405))) (node (node (lf 783713206178758790) (lf 9297870661063897497616) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412517) (lf 1080958476085690412) (lf 64324987412517) (lf 64324987412517)) (node (lf 843877) (lf 1062934733338279944) (lf 843877) (lf 843877)) (node (lf 3228003) (lf 936838890366042148) (lf 3228003) (lf 3228003))) (node (node (lf 1237141) (lf 1080943082922999824) (lf 1237141) (lf 1237141)) (node (lf 4362575901) (lf 95663954755630) (lf 4362575901) (lf 4362575901)) (node (lf 9298240007367613317292) (lf 1130500274633703462) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 878288799225069596) (lf 1071986461069115496) (lf 878288799225069596) (lf 878288799225069596))) (node (node (lf 127005875364007) (lf 1080949679992668188) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 100061330178102) (lf 1630279) (lf 1630279)) (node (lf 14020088513050675347548) (lf 129752774836328) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 11544059948)))) (node (node (node (node (lf 1138821) (lf 918833285130903604) (lf 1138821) (lf 1138821)) (node (lf 7046897701) (lf 1080949679992864796) (lf 7046897701) (lf 7046897701)) (node (lf 7181279307) (lf 12885688384) (lf 7181279307) (lf 7181279307)) (node (lf 2072817) (lf 738665112659066888) (lf 2072817) (lf 2072817))) (node (node (lf 24740957921293) (lf 13086933076) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362477615) (lf 86867190644766) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672278) (lf 17046683734) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3473729) (lf 8781587005880947834894) (lf 3473729) (lf 3473729))) (node (node (lf 114908697059465) (lf 9297942718657935556624) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508503) (lf 94564443144236) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852597349) (lf 1130533258238197772) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 882802288551723056) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 9371657643955939688476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 98962489540660) (lf 4362592303) (lf 4362592303)) (node (lf 62129856946257) (lf 936845489918836784) (lf 62129856946257) (lf 62129856946257)) (lf 1144021518205829148))) (node (node (node (lf 4630585349) (lf 918839882200670272) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 9371720695450234617886) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 9372026958916594040896) (lf 59928551661581) (lf 59928551661581)) (node (lf 3547567) (lf 74773770469384) (lf 3547567) (lf 3547567))) (node (node (lf 112711552868493) (lf 1135039058432458864) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645491191824) (lf 7527055302971760164908) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 2056415) (lf 1135039055815114838) (lf 2056415) (lf 2056415)) (node (lf 3391821) (lf 6494001593950499291158) (lf 3391821) (lf 3391821))) (node (node (lf 14161207443) (lf 9297978747454954586128) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 819750796135940142) (lf 4362543157) (lf 4362543157)) (node (lf 15503777959) (lf 1130534357884059662) (lf 15503777959) (lf 15503777959)) (node (lf 131954482479139) (lf 1062946276331290672) (lf 131954482479139) (lf 131954482479139))) (node (node (lf 6509797393) (lf 8855220867485170778140) (lf 6509797393) (lf 6509797393)) (node (lf 12819226783) (lf 1080962874132299828) (lf 12819226783) (lf 12819226783)) (node (lf 16175194289) (lf 129752774836280) (lf 16175194289) (lf 16175194289)) (lf 10940039198))) (node (node (node (lf 13221798021) (lf 10939531336) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 9371756724247253647390) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 139646433230920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3391773) (lf 7674485122781442850828) (lf 3391773) (lf 3391773))) (node (node (lf 87420906365067) (lf 8855139796094808195088) (lf 87420906365067) (lf 87420906365067)) (node (lf 3691421747) (lf 819749695819005996) (lf 3691421747) (lf 3691421747)) (node (lf 16980353229) (lf 792718755695558664) (lf 16980353229) (lf 16980353229)) (node (lf 3440987) (lf 792723702155706404) (lf 3440987) (lf 3440987))) (node (node (lf 47832446984199) (lf 918813494458548240) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564827) (lf 918829987267182638) (lf 1564827) (lf 1564827)) (node (lf 132507057823949) (lf 747687708499165220) (lf 132507057823949) (lf 132507057823949)) (node (lf 9664225296) (lf 8781541999571487998020) (lf 9664225296) (lf 9664225296))) (node (node (lf 99517413499013) (lf 9297978754052024352796) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 100062001168438) (lf 1663171) (lf 1663171)) (node (lf 65427854778423) (lf 936857584546742342) (lf 65427854778423) (lf 65427854778423)) (lf 1144001175226966046))) (node (node (node (lf 13355901063) (lf 1144026468625399884) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155303) (lf 10603790366) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 1080976068271849548) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3506477) (lf 6051198666989325418510) (lf 3506477) (lf 3506477))) (node (node (lf 26939175854093) (lf 7084324422609508073488) (lf 26939175854093) (lf 26939175854093)) (node (lf 93089501971846011145191444) (lf 918828887621337132) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1892581) (lf 137997837058056) (lf 1892581) (lf 1892581)) (node (lf 3211625) (lf 8781713118765142343716) (lf 3211625) (lf 3211625))) (node (node (lf 237595) (lf 1134986279256850448) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 1135002771931185198) (lf 8389107765) (lf 8389107765)) (node (lf 69826572574767) (lf 1130511269750145062) (lf 69826572574767) (lf 69826572574767)) (lf 878297595318222876)) (node (node (lf 1035927981061849222) (lf 918820091528314908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504384708614) (lf 100062001283126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 114852565098911132447113276) (lf 16845275240) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 94568939520044)))) (node (node (node (node (lf 1138823) (lf 107214464008244) (lf 1138823) (lf 1138823)) (node (lf 7046832137) (lf 9372026939125384740892) (lf 7046832137) (lf 7046832137)) (node (lf 13758980235) (lf 105558888316992) (lf 13758980235) (lf 13758980235)) (node (lf 139654890127552) (lf 7674593206973476683784) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 81000833945388945089052676) (lf 138551552344148) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 1144001175227105310) (lf 62126769446959) (lf 62126769446959)) (node (lf 778323) (lf 138554572243056) (lf 778323) (lf 778323)) (node (lf 3195205) (lf 7305649324896429572116) (lf 3195205) (lf 3195205))) (node (node (lf 114910844559501) (lf 7527082309176361648144) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855654) (lf 1135001672419639340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6778560549) (lf 792718756098211854) (lf 6778560549) (lf 6778560549)) (node (lf 3416479) (lf 1062946276330897456) (lf 3416479) (lf 3416479))) (node (node (lf 855771350710796430) (lf 774704902646890524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309023) (lf 918833285802065972) (lf 4228309023) (lf 4228309023)) (node (lf 62129856716849) (lf 1062946279485440048) (lf 62129856716849) (lf 62129856716849)) (lf 783715955963707422))) (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (node (lf 90671650296583557193433100) (lf 783713202352799774) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 1080976068271767624) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 3178765) (lf 882780300735184904) (lf 3178765) (lf 3178765))) (node (node (lf 6346382602072256233604) (lf 1144052856904466556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783057) (lf 8855220876281263800364) (lf 106114751783057) (lf 106114751783057)) (node (lf 9224371956932425629850) (lf 9372081028500401651824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178833) (lf 6494001601647080685604) (lf 3178833) (lf 3178833))) (node (node (lf 46732801122309) (lf 864770298930003984) (lf 46732801122309) (lf 46732801122309)) (node (lf 516147) (lf 105564793733166) (lf 516147) (lf 516147)) (node (lf 7449976939) (lf 85222084116500) (lf 7449976939) (lf 7449976939)) (node (lf 878296495001272336) (lf 1071953476257169456) (lf 878296495001272336) (lf 878296495001272336))) (node (node (lf 1297089471254331408) (lf 810733699665920028) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 4362592313) (lf 1135006070466150452) (lf 4362592313) (lf 4362592313)) (node (lf 132507057660081) (lf 16845291576) (lf 132507057660081) (lf 132507057660081)) (lf 107212987596830))) (node (node (node (lf 1543626759) (lf 13691543628) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 8855256897381701435422) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 13690896460) (lf 53331750395977) (lf 53331750395977)) (node (lf 3359007) (lf 6051207673089068548108) (lf 3359007) (lf 3359007))) (node (node (lf 96217938927759) (lf 6641539514444890226704) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282405043) (lf 864785692092792876) (lf 12282405043) (lf 12282405043)) (node (lf 6510338135) (lf 882790748243132424) (lf 6510338135) (lf 6510338135)) (node (lf 3375457) (lf 1062939679261130788) (lf 3375457) (lf 3375457))) (node (node (lf 12282159251) (lf 9371864802941729341456) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 9371864819434403758126) (lf 2056371) (lf 2056371)) (node (lf 139104127590605) (lf 882795697320525860) (lf 139104127590605) (lf 139104127590605)) (node (lf 107212048089104) (lf 1071964470836527172) (lf 107212048089104) (lf 107212048089104))) (node (node (lf 1026915284114751620) (lf 105563585773596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 918834385984782390) (lf 55531042086981) (lf 55531042086981)) (node (lf 1040507) (lf 1062958374113345606) (lf 1040507) (lf 1040507)) (lf 810742495423397932))) (node (node (node (lf 9740205138888510980100) (lf 1335392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384938639) (lf 918821191039942686) (lf 131403384938639) (lf 131403384938639)) (node (lf 16107839632) (lf 1135019264605683788) (lf 16107839632) (lf 16107839632)) (node (lf 3391797) (lf 738668407972724750) (lf 3391797) (lf 3391797))) (node (node (lf 5435957263) (lf 774698306382430224) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 9298077842039919706156) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876131) (lf 792718755963994124) (lf 1876131) (lf 1876131)) (node (lf 3244397) (lf 792724800862027814) (lf 3244397) (lf 3244397))) (node (node (lf 1286299) (lf 9372080975723843518480) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 9298239972726016966702) (lf 12953559221) (lf 12953559221)) (node (lf 132507192058031) (lf 91269867831334) (lf 132507192058031) (lf 132507192058031)) (lf 878307490923020316)) (node (node (lf 2617548809) (lf 10469687324) (lf 2617548809) (lf 2617548809)) (node (lf 126457193447558) (lf 12885491776) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826975227967) (lf 129752774901868) (lf 69826975227967) (lf 69826975227967)) (lf 1080971124496269356)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 7084324430306089467934) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162635) (lf 1144019866924777536) (lf 59928820162635) (lf 59928820162635)) (node (lf 3227907) (lf 7231916385199915925512) (lf 3227907) (lf 3227907))) (node (node (lf 112709673787531) (lf 138551552344150) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703085) (lf 1144001175227121694) (lf 7583703085) (lf 7583703085)) (node (lf 104576584825608356753915930) (lf 138546787303508) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3342661) (lf 81371645935636) (lf 3342661) (lf 3342661))) (node (node (lf 7674638247921714299016) (lf 8855247882485865283600) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 104465887019174) (lf 810743595270570030) (lf 104465887019174) (lf 104465887019174)) (node (lf 7449944167) (lf 882790748645785614) (lf 7449944167) (lf 7449944167)) (node (lf 3539325) (lf 882802290967740464) (lf 3539325) (lf 3539325))) (node (node (lf 8191210140077751713934) (lf 774704903586414620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 9371864822732938641460) (lf 8523341855) (lf 8523341855)) (node (lf 62129454063665) (lf 107762541953080) (lf 62129454063665) (lf 62129454063665)) (lf 878300893987373086))) (node (node (node (lf 10000343173) (lf 105559559266368) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 7084360459103108497438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 16107044936) (lf 130306155323589) (lf 130306155323589)) (node (lf 3211535) (lf 8781541966586139164680) (lf 3211535) (lf 3211535))) (node (node (lf 7527046286980775231620) (lf 6641530507245635469328) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 7527082324569524437036) (lf 132504104607917) (lf 132504104607917)) (node (lf 8389402717) (lf 698136016694919176) (lf 8389402717) (lf 8389402717)) (node (lf 3391829) (lf 747687705076613156) (lf 3391829) (lf 3391829))) (node (node (lf 12147990677) (lf 9371810759746200797200) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558540946620442) (lf 918829986596061230) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 68726792478765) (lf 738675561106538518) (lf 68726792478765) (lf 68726792478765)) (node (lf 878300893047848976) (lf 108858631045176) (lf 878300893047848976) (lf 878300893047848976))) (node (node (lf 1351843) (lf 9371756723147742019612) (lf 1351843) (lf 1351843)) (node (lf 12953559217) (lf 7527136373262611120182) (lf 12953559217) (lf 12953559217)) (node (lf 68727329415253) (lf 936856485035114564) (lf 68727329415253) (lf 68727329415253)) (lf 1080950779503992862))) (node (node (node (lf 9597689991) (lf 112163272949836) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 7527136360068471586846) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395921) (lf 138552156323916) (lf 53331750395921) (lf 53331750395921)) (node (lf 3211553) (lf 7305649320498383061004) (lf 3211553) (lf 3211553))) (node (node (lf 711647915559436422) (lf 86871082516496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308953267) (lf 9298023798844391161900) (lf 16308953267) (lf 16308953267)) (node (lf 6376054815) (lf 936833943771676680) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 891802893152731172) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 131951059927056) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 131953073193006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9298240007368016167084) (lf 1130533259848810532) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 1135014318145765392) (lf 1071965570348154950) (lf 1135014318145765392) (lf 1135014318145765392))) (node (node (lf 3691372583) (lf 9371810766343270563868) (lf 3691372583) (lf 3691372583)) (node (lf 125358017388738) (lf 12214599734) (lf 125358017388738) (lf 125358017388738)) (node (lf 2056427) (lf 138002668781648) (lf 2056427) (lf 2056427)) (lf 878307491996762156))) (node (node (node (lf 1006739467) (lf 16107044931) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 9298077834343338311710) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135043605) (lf 704596) (lf 64327135043605) (lf 64327135043605)) (node (lf 3424567) (lf 8707601871202370748430) (lf 3424567) (lf 3424567))) (node (node (lf 5435957261) (lf 6715398548333900709904) (lf 5435957261) (lf 5435957261)) (node (lf 103366241173652) (lf 11543511084) (lf 103366241173652) (lf 103366241173652)) (node (lf 1892515) (lf 1130511268005314572) (lf 1892515) (lf 1892515)) (node (lf 3408241) (lf 91266444886054) (lf 3408241) (lf 3408241))) (node (node (lf 1286173) (lf 711654507863588892) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 819754094670823476) (lf 12685058221) (lf 12685058221)) (node (lf 1144046262788374758) (lf 1071947981182058534) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 13087506460)) (node (node (lf 7046832167) (lf 139648446742556) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 14093884496544365527102) (lf 630578721601978376) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1144008871808360492))))) (node (node (node (node (node (lf 286727) (lf 878301994975412276) (lf 286727) (lf 286727)) (node (lf 3288637449) (lf 85768350122012) (lf 3288637449) (lf 3288637449)) (node (lf 57729259970569) (lf 9371864829330008408128) (lf 57729259970569) (lf 57729259970569)) (node (lf 2089201) (lf 6493992579054663139336) (lf 2089201) (lf 2089201))) (node (node (lf 7453250302387237781643) (lf 17046683683) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 131951999451166) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 786518) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 8781442890692871716878) (lf 3350935) (lf 3350935))) (node (node (lf 97316511015053) (lf 783705505637187600) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508531) (lf 94564443127852) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929278100447367282850) (lf 85221547245580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 1062940778773151782) (lf 3252619) (lf 3252619))) (node (node (lf 990878240020267148) (lf 711654509474201628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 9298023803242437673012) (lf 16980091037) (lf 16980091037)) (node (lf 1144045712696983726) (lf 1130511270421233712) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1080971123422527516))) (node (node (node (lf 1089541) (lf 1135007169977540662) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 774706003769131038) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 1135012667535917120) (lf 59928820162629) (lf 59928820162629)) (node (lf 3457285) (lf 882780298319167496) (lf 3457285) (lf 3457285))) (node (node (lf 112709673787525) (lf 139648916504672) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583834161) (lf 9372026940224896368670) (lf 7583834161) (lf 7583834161)) (node (lf 1810587) (lf 1144046255204073556) (lf 1810587) (lf 1810587)) (node (lf 3244363) (lf 7674584207470803320854) (lf 3244363) (lf 3244363))) (node (node (lf 82814444134824463330082835) (lf 100065222246416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558581) (lf 7527091332868290822190) (lf 35737953558581) (lf 35737953558581)) (node (lf 6912794663) (lf 137998239596558) (lf 6912794663) (lf 6912794663)) (node (lf 3473791) (lf 936845486496284720) (lf 3473791) (lf 3473791))) (node (node (lf 6509813777) (lf 7527055294175667142684) (lf 6509813777) (lf 6509813777)) (node (lf 12819292335) (lf 138550545711156) (lf 12819292335) (lf 12819292335)) (node (lf 16175194349) (lf 138002668585016) (lf 16175194349) (lf 16175194349)) (lf 89620801454110))) (node (node (node (lf 13221601413) (lf 112163272884296) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 810734800788160542) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 131948912230472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3277079) (lf 1071931485487693832) (lf 3277079) (lf 3277079))) (node (node (lf 25840603750407) (lf 85771570872336) (lf 25840603750407) (lf 25840603750407)) (node (lf 8855301943827497320592) (lf 9371756731943835041836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8389369933) (lf 738675560167014408) (lf 8389369933) (lf 8389369933)) (node (lf 3490135) (lf 792723701350400036) (lf 3490135) (lf 3490135))) (node (node (lf 47830836371475) (lf 1134986279256653840) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056381) (lf 1135002771931070510) (lf 2056381) (lf 2056381)) (node (lf 68726792233005) (lf 137998776467478) (lf 68726792233005) (lf 68726792233005)) (node (lf 107212047974416) (lf 1071986461069115448) (lf 107212047974416) (lf 107212047974416))) (node (node (lf 3557138469) (lf 819740899725983772) (lf 3557138469) (lf 3557138469)) (node (lf 680003) (lf 9298023804341949300790) (lf 680003) (lf 680003)) (node (lf 69826975260759) (lf 1130533261996294212) (lf 69826975260759) (lf 69826975260759)) (lf 1135014319085289502))) (node (node (node (lf 11208351879) (lf 1135019267223158860) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 9298023791147809767454) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 1135019264605585484) (lf 62128917192721) (lf 62128917192721)) (node (lf 3391789) (lf 1062926485121597452) (lf 3391789) (lf 3391789))) (node (node (lf 1187857) (lf 9371657637358869921808) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1135001672419442732) (lf 31339638464533) (lf 31339638464533)) (node (lf 876647) (lf 1130533257969762312) (lf 876647) (lf 876647)) (node (lf 3309923) (lf 1062939679261524004) (lf 3309923) (lf 3309923))) (node (node (lf 1237129) (lf 1134986279256752144) (lf 1237129) (lf 1237129)) (node (lf 8389140541) (lf 1144009971320127534) (lf 8389140541) (lf 8389140541)) (node (lf 1957999) (lf 91269867438118) (lf 1957999) (lf 1957999)) (lf 774708756574732316)) (node (node (lf 819750800901554310) (lf 1134992876326420508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027664485213765386246) (lf 100062001266742) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 14020088513050675347516) (lf 138004547862632) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 11543273516)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (node (lf 7046733833) (lf 1134992876326617116) (lf 7046733833) (lf 7046733833)) (node (lf 5167996939) (lf 131954281152576) (lf 5167996939) (lf 5167996939)) (node (lf 2072769) (lf 8707601867903835865096) (lf 2072769) (lf 2072769))) (node (node (lf 42334217707533) (lf 6443139139) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 86867861733406) (lf 3288719377) (lf 3288719377)) (node (lf 778333) (lf 16107044960) (lf 778333) (lf 778333)) (node (lf 3506497) (lf 6051207677487115059220) (lf 3506497) (lf 3506497))) (node (node (lf 114910844559503) (lf 9371729694952907980816) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633258023) (lf 1080958476085805100) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258181) (lf 1130534357749841932) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 891809487940681776) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 6420241642551826022428) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1080962874132201524) (lf 4362592287) (lf 4362592287)) (node (lf 62129856946225) (lf 1130517867491098672) (lf 62129856946225) (lf 62129856946225)) (lf 774708756708950046))) (node (node (node (lf 1409392645) (lf 918841539252813888) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 7527055295275178770462) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 9372081002112122585152) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 3178761) (lf 1062924286098341896) (lf 3178761) (lf 3178761))) (node (node (lf 95118293049477) (lf 1135039060579942512) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 95669054717996) (lf 106114751783085) (lf 106114751783085)) (node (lf 2056403) (lf 1135039055815114848) (lf 2056403) (lf 2056403)) (node (lf 3440973) (lf 792716001547780118) (lf 3440973) (lf 3440973))) (node (node (lf 7748434236364146507923) (lf 9371765723749927010320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516157) (lf 9297978763947629002798) (lf 516157) (lf 516157)) (node (lf 130857387475110) (lf 738675560972320788) (lf 130857387475110) (lf 130857387475110)) (node (lf 878287698908119056) (lf 1071953475720249392) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 6510092317) (lf 9297942725255005323292) (lf 6510092317) (lf 6510092317)) (node (lf 17114325167) (lf 98962489655348) (lf 17114325167) (lf 17114325167)) (node (lf 132507191877809) (lf 138004547862584) (lf 132507191877809) (lf 132507191877809)) (lf 10603749406))) (node (node (node (lf 7231862348606289805445) (lf 13087014984) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 7084369466302363254814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1135039055815114824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3440925) (lf 8707502790911056789516) (lf 3440925) (lf 3440925))) (node (node (lf 96216999387275) (lf 9297861653864642740240) (lf 96216999387275) (lf 96216999387275)) (node (lf 7717953587) (lf 819749696624312364) (lf 7717953587) (lf 7717953587)) (node (lf 14832738461) (lf 1130500272620437512) (lf 14832738461) (lf 14832738461)) (node (lf 3473755) (lf 891802890870915108) (lf 3473755) (lf 3473755))) (node (node (lf 10256632915856606773254) (lf 918813495263854608) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056383) (lf 918829987938271278) (lf 2056383) (lf 2056383)) (node (lf 132507057823917) (lf 792723704772952100) (lf 132507057823917) (lf 132507057823917)) (node (lf 13087408144) (lf 936856481612562500) (lf 13087408144) (lf 13087408144))) (node (node (lf 125906229502117) (lf 9371765730346996776988) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 1080963973643829302) (lf 1728707) (lf 1728707)) (node (lf 13798700558169410289718) (lf 1130517868967493702) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 1144021518340046878))) (node (node (node (lf 13356032135) (lf 688195) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 86867861635102) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579089) (lf 1135019264605601868) (lf 132505178579089) (lf 132505178579089)) (node (lf 3359023) (lf 6051207674188580175886) (lf 3359023) (lf 3359023))) (node (node (lf 44531361898509) (lf 774698305577123856) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 918828887755554860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1925349) (lf 698136016963354636) (lf 1925349) (lf 1925349)) (node (lf 3228009) (lf 1062939679798427684) (lf 3228009) (lf 3228009))) (node (node (lf 253979) (lf 1143993478645809168) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 1080959575597514798) (lf 4094009373) (lf 4094009373)) (node (lf 69826438324271) (lf 1130512369261789222) (lf 69826438324271) (lf 69826438324271)) (lf 878300893853155356)) (node (node (lf 8486322024707295297670) (lf 918820092333621276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15436669122) (lf 1080963973644025910) (lf 15436669122) (lf 15436669122)) (node (lf 1139548160517701820) (lf 16845291624) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 94564442988588)))) (node (node (node (node (lf 1204359) (lf 98962489499700) (lf 1204359) (lf 1204359)) (node (lf 7046897673) (lf 9372080982320913285148) (lf 7046897673) (lf 7046897673)) (node (lf 15772246155) (lf 105559559405632) (lf 15772246155) (lf 15772246155)) (node (lf 3187075) (lf 747672311913824264) (lf 3187075) (lf 3187075))) (node (node (lf 81000834017446539126980612) (lf 139646433132611) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688721) (lf 86867861749790) (lf 62125695688721) (lf 62125695688721)) (node (lf 778315) (lf 139654083887216) (lf 778315) (lf 778315)) (node (lf 3227973) (lf 7674584206371291693076) (lf 3227973) (lf 3227973))) (node (node (lf 114910844559497) (lf 98965710602256) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730989123407855638) (lf 1144008871808598060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906676933) (lf 1130500273023090702) (lf 15906676933) (lf 15906676933)) (node (lf 3441021) (lf 96764942549040) (lf 3441021) (lf 3441021))) (node (node (lf 999886538786652302) (lf 7527046286976412385308) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341879) (lf 918833286473154612) (lf 8523341879) (lf 8523341879)) (node (lf 62129722695761) (lf 1130533260654116912) (lf 62129722695761) (lf 62129722695761)) (lf 783713201077731358))) (node (node (node (lf 4630814725) (lf 105558753960000) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307651620) (lf 783713203023888414) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 1135019264605519944) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 3195149) (lf 8781532959386884407304) (lf 3195149) (lf 3195149))) (node (node (lf 7526974222789667537028) (lf 5829873768000938803216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132504104607919) (lf 9297942734051098345516) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810525) (lf 16845176859) (lf 1810525) (lf 1810525)) (node (lf 3211601) (lf 747687701855387684) (lf 3211601) (lf 3211601))) (node (node (lf 10537312403) (lf 864770299735310352) (lf 10537312403) (lf 10537312403)) (node (lf 516139) (lf 864786792409727022) (lf 516139) (lf 516139)) (node (lf 16040960235) (lf 137998642249748) (lf 16040960235) (lf 16040960235)) (node (lf 783715955024183312) (lf 891820483057057848) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 319523) (lf 98966515908636) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 1144013269855109172) (lf 4362543153) (lf 4362543153)) (node (lf 16174948529) (lf 891820488761327684) (lf 16174948529) (lf 16174948529)) (lf 107212987613214))) (node (node (node (lf 4764852231) (lf 13690830915) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 9297978755151535980574) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 13690912844) (lf 62127843418185) (lf 62127843418185)) (node (lf 3408159) (lf 6493992581253686394892) (lf 3408159) (lf 3408159))) (node (node (lf 96217938911371) (lf 6715326490739862650896) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 864785692227010604) (lf 12148170899) (lf 12148170899)) (node (lf 8523620447) (lf 1130511267736879112) (lf 8523620447) (lf 8523620447)) (node (lf 3408225) (lf 7305793448880598712356) (lf 3408225) (lf 3408225))) (node (node (lf 10671546503) (lf 9664364560) (lf 10671546503) (lf 10671546503)) (node (lf 1400987) (lf 11677630510) (lf 1400987) (lf 1400987)) (node (lf 139104127590573) (lf 891802896575283236) (lf 139104127590573) (lf 139104127590573)) (node (lf 89619862126608) (lf 936857581124190278) (lf 89619862126608) (lf 89619862126608))) (node (node (lf 1026919682161262724) (lf 864776896805077020) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412128261) (lf 8855355989767643299894) (lf 46734412128261) (lf 46734412128261)) (node (lf 2072827) (lf 1130533262130511942) (lf 2072827) (lf 2072827)) (lf 819749694678155308))) (node (node (node (lf 9731907719) (lf 786499) (lf 9731907719) (lf 9731907719)) (node (lf 7010555477762724118670) (lf 918821191174160414) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131955422757008) (lf 1144026463994642508) (lf 131955422757008) (lf 131955422757008)) (node (lf 3424565) (lf 7231862345302922264590) (lf 3424565) (lf 3424565))) (node (node (lf 44533509398543) (lf 774698307187736592) (lf 44533509398543) (lf 44533509398543)) (node (lf 103915996881045) (lf 9371864818334892130348) (lf 103915996881045) (lf 103915996881045)) (node (lf 1925351) (lf 1130500272888872972) (lf 1925351) (lf 1925351)) (node (lf 3309933) (lf 792724801801551910) (lf 3309933) (lf 3309933))) (node (node (lf 1302683) (lf 6346391615862070296604) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 9372026949020989390894) (lf 12953559213) (lf 12953559213)) (node (lf 140203907735727) (lf 137999850209318) (lf 140203907735727) (lf 140203907735727)) (lf 918841536836894748)) (node (node (lf 7046750245) (lf 10469769244) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453701) (lf 105558888218688) (lf 44535120453701) (lf 44535120453701)) (node (lf 14093884496544902529118) (lf 138004547928172) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1135001675037114412)))) (node (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (node (lf 3020251147) (lf 7527046288075924013086) (lf 3020251147) (lf 3020251147)) (node (lf 44535388921869) (lf 1080969471202082880) (lf 44535388921869) (lf 44535388921869)) (node (lf 3260675) (lf 7305703361494888349704) (lf 3260675) (lf 3260675))) (node (node (lf 95118293049483) (lf 139646433148995) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605713) (lf 1080950779504492574) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827037) (lf 131948912312404) (lf 1827037) (lf 1827037)) (node (lf 3162439) (lf 6493992586751244533782) (lf 3162439) (lf 3162439))) (node (node (lf 936845489248256140) (lf 9297969740255699828752) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 104465887019158) (lf 98967723868206) (lf 104465887019158) (lf 104465887019158)) (node (lf 7047274567) (lf 882783600545136654) (lf 7047274567) (lf 7047274567)) (node (lf 3359103) (lf 8707746005082144538672) (lf 3359103) (lf 3359103))) (node (node (lf 2080612369) (lf 774704904257503260) (lf 2080612369) (lf 2080612369)) (node (lf 12953575607) (lf 12080283700) (lf 12953575607) (lf 12953575607)) (node (lf 13577312605488510992432) (lf 138001863180344) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 878301993499017246))) (node (node (node (lf 11074084997) (lf 107215269396544) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 810734799177547806) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 17046683720) (lf 114912724033677) (lf 114912724033677)) (node (lf 3244303) (lf 936823496263729160) (lf 3244303) (lf 3244303))) (node (node (lf 7527046286980976582788) (lf 6715317483540607893520) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 132503030833297) (lf 98967589650476) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510321693) (lf 1130481580922486792) (lf 6510321693) (lf 6510321693)) (node (lf 3424597) (lf 8707610890496253411364) (lf 3424597) (lf 3424597))) (node (node (lf 12147925125) (lf 918813493921644560) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 11677532206) (lf 1564861) (lf 1564861)) (node (lf 68727060930637) (lf 747682760361295894) (lf 68727060930637) (lf 68727060930637)) (node (lf 878301992559493136) (lf 114356189265976) (lf 878301992559493136) (lf 878301992559493136))) (node (node (lf 1368227) (lf 7084369465202851627036) (lf 1368227) (lf 1368227)) (node (lf 106115624304816) (lf 105565330604086) (lf 106115624304816) (lf 106115624304816)) (node (lf 68727329300565) (lf 1130517868833275972) (lf 68727329300565) (lf 68727329300565)) (lf 1080950779504255006))) (node (node (node (lf 10134560903) (lf 112161125564492) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 105563719991326) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 139651667968076) (lf 62127843418129) (lf 62127843418129)) (node (lf 3277089) (lf 738667311682322444) (lf 3277089) (lf 3277089))) (node (node (lf 783705509597364358) (lf 711647911599128592) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 9371810775139363586092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8523603999) (lf 1130517864806744072) (lf 8523603999) (lf 8523603999)) (node (lf 3539297) (lf 891802893958037540) (lf 3539297) (lf 3539297))) (node (node (lf 100615985488007) (lf 138548129792016) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 138550143057966) (lf 1548349) (lf 1548349)) (node (lf 8855504637150434525356) (lf 1071946881670430756) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 1143993478645309456) (lf 1062963868517335120) (lf 1143993478645309456) (lf 1143993478645309456))) (node (node (lf 6912598055) (lf 918820090991411228) (lf 6912598055) (lf 6912598055)) (node (lf 112163408068740) (lf 131953610063926) (lf 112163408068740) (lf 112163408068740)) (node (lf 2072701) (lf 1062963871671484496) (lf 2072701) (lf 2072701)) (lf 107213927022636))) (node (node (node (lf 5033287691) (lf 16107724912) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959783715618958) (lf 9371864810638310735902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262509879364) (lf 786516) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3359035) (lf 738668411999256590) (lf 3359035) (lf 3359035))) (node (node (lf 44533509398541) (lf 7084333429808762830864) (lf 44533509398541) (lf 44533509398541)) (node (lf 99517749035156) (lf 131952938975276) (lf 99517749035156) (lf 99517749035156)) (node (lf 1990891) (lf 891797947766325260) (lf 1990891) (lf 1990891)) (node (lf 3457393) (lf 1062940778772758566) (lf 3457393) (lf 3457393))) (node (node (lf 1946329101) (lf 7526983236581629083676) (lf 1946329101) (lf 1946329101)) (node (lf 12685058205) (lf 7527136372163099492404) (lf 12685058205) (lf 12685058205)) (node (lf 9372026984762366017710) (lf 1130534359494672422) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 107212853379100)) (node (node (lf 3825524745) (lf 85768350105628) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453641) (lf 918839882737614912) (lf 44535120453641) (lf 44535120453641)) (node (lf 115457101795695841518534718) (lf 8707493781512778776584) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 1144021519279570988))))))
set_option maxRecDepth 524288 in
private def p25776 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e62ea85f88bff17542ff45fb8baa17ea2fbc5d50bed1a4e2e98f7e8bd3174c2f443ed87860fb22f5c5d30bd517f62ea85fc8ca71a4c32946818dba1a02359c6dd0db51a1e36e86b28c671a1c31946278da6189a310c6d30c411a9636986a480731c0401c46b18e021ac2331c7010cc5190e38086428cef1c2c33b46458e2a191230fc7150c3d049e38a81268d5b1c5435646838e421a0a33dc7210cf5197e37c865e88231c1c20846b98e0e1ae231bc70f0c6d13ae37484ea8d931b9c27546a98dca13aa24ec6cd09391a9e367849c8d071b2424e46818da21272322c6cb0939104635384108c4f1aa4208433d8d060cf230fc6810679049e32281268073189c01c40098c3e002230ec61d0011188631080088e13015c384430387960c0a293c1bd1ff50f3e0df8fd6825b0f3c096405b80b6149a30dc3c90c353b961d08fc29dc701b41f8412f82f204ba0f4c1bf03d106160ba8184830f05d40c3418d82ea06320ecc1bd03b1075e0de81d683a706f40e941d5837a07521efc3c907bd14e62ee853885bf070c16f447b879e11ea0e8c1bd03a1065e0bb8196833b05dc0ce419582ee06522f7c5d70bdd0f861e483e087bb0f241ee4edb87923ee22acc4cd0ab1382e1a8834b063907ae01284fb03d505460a881671c153a9e0a980248dc7042c03d425580c206fc13781ea849f093c1a1825482a3054470586e300c23a9c02c8fa71db5054670586e300c23e9c0a84ebb8b1614ca371c6e31d753b8629483f49da340241f444458a2e111274bc3a71ef91b8e80f8ed08cc31a1c330415182a205a4705464982fe02522e7c10b01b905467688e971dc23b6c28f8e0b1dc6059c75381251dca16ec186848702a2173c3718648a03f080477041ef837e07bc0ca4bcb861a121c5e54e0b9dc2382c10b8ed0a03b1b5c35ec7150d790f6e1e083da8e1b147c1f443f3879601bc1f946f38e1e1bca2e2c51308fa171231dc70d0c75405e1188511085a405a33fc7210cfe0cf21f3c3c307cd3eb627f85808d4706fc7d643e387920f8a31fc3e9019618fc351501b89de160280cc39f06360d041df44458792011c22250178a6a152280ac4fb09fa0092222c44507c11c2629183e88dc71a1c384469b8e1e1b8c27546238c461a6a809c081020e037a808c5370abd403e29b85808307060c0a141ed837e07b2806c3b1201713840cc50098d2a1a82802c6a5200a14ca803c4ab088d401636986f09f9f0f2c7e743eb80de3e9a191c525090e0faa190c32106920c8a31fc7070c7d0fbe1e583ee8c8f1be4323430380d20fca17fc30306820bfa7d6c06f1f59400e8008b8706e22aea800c36706c20d8c5624565837a01140e845618aca13bc2b04fff8ba6131c04784370a8e08ec7fec7190cd71c043354ffb8a3607627fcc08101693fde0478e6883df0ea41d681ee9feb0e9c18d4ff389da13bc2bf4feb88ce117c62c4f7784ce17547bb46679fd6199a7f8c08101bd3fbe04080b89fdb3ca4795858b1e4d3fae38a8722833705dc24f819a9fd31cac342c33d0d261a1218bc3171fcf1c9433ec70b0cf9066e06f819a831705d40c54fe5810202da7f1c17b02ea02da7f0c1c1044600927efc3a1077d3f7600c85068a4f149c1f4c3c307d11c0e37c87029fb70b541ae4fd9837e14ac283412d825a11ea7ebc52b00c207aa339c7070ce53f5623f8fd38e2e1afe38586be9fa30f247e7c04107c53f36506896b033e2a7a7e5c38d0771179e1b385e68bcb12f42f243d987820f6234fc70d0d3d179e2e985e68bcb174c2f24fc98ba60db42f340bf8782143c20183d8817702ec00680be8b070ea42c1443786e2151c2f5419982ee0662218c431092210da7e3c4b909c53dbe263853f1edd186e02583de8c33002430d86189f8b3da436a4fc3855e3e327e0c3af0c013efe0df81ea9f7b06fc29681ea9f770b5418e46018bb218020f3c1bf03cd1c161e481bd009a0092311c6230e093ee628d804d07c13ede369869a9f6b0094043c17b010d0fc61e583f09f6714b413c4fb18a6e15f27d7c5d903de14ac30043f587960fd27d3c3cb0a5a0fd27d2c1751f4d18e638386388deb05d47d246798e0e1bd2316c62d0cf11a5638786949f5b14b40f64fab8dea1c1c34b46c18e421b027d4c7150ccd1b1e36087210e211b1636e86c68c4b18943624f9f82ea3e7a7d3c4cf1f4b0de40c54651899e19427cfc4d11f3d3e8e34a870f0dd93e860bb817b01b93e7e1c3818a9f3b1c7c2d04f9b8cee1c2c38b4f99844209e27cbc4f909fe15f27cac4ed09de15f27c9c62b0e353e462d1871f8e3e1c8437d46ff8b4218a631486fe9eff0dbc7bf4f8f9ed21c427c6c377077d3e2e1a882809f1307040e1835c9f0f088412845598bae0e142ac85ee8c9b1c543264f859ef20ee233ac7150ce91d163a3874500493e0e23c848c9edb3db42d24f818a8208ea7bfc4cb0a8217aa7bec2d51ef708841be835c9ef31c4c345458586fe04f40c4458382ee05640cc40e38b0613dc2c240e181c2005407146e18e560ee4348c62d0d21185e30b86e109d53dde2fe8f758e4e19c638086709ee7099c37d866f8e4219ba094c12900493dc60bb819a9edf16842f58f6d8dfa1c4e38a87128cab1c8432a4f6b8e52196e36e865a9ed31c8438f4f6786ea0efa328c17501660e0c0c5462b8c5619420c4c1750311) (q (ReplayFast.packedGroup 6 0x27a2461c6ff0c1231340d389488dff3f2477289a505060aec30786ff1ff6250a37fc4df073a069c0d18901128e230c2b686510bfa24fc393845b0a7e1bfa4d2cee506ee0efc307834b073e3fec4ef8b25168624045a381a3097a269432880a916822cf40c2824b0a7e04c409e81c5163a0b341b685c1205a17aa4efcee50c1e3fec26f839d0ada17f439187270e2619c461981a3205e277c815853b1cf202a44a3853f127d40ae1bb860f18660efc1a5903d128e40ac81d503d86ee0efc1a58349097a17ac1b69033122640ee05481851cf240e6125813b206b14640eb49df8ada279c4ef845b0a7e0a447ce502f83460ddc1df839f0ca240bc46189e7015a12f473c853b0bd60ccc0ee829104c530ce1bb83bf0692250c62590351866194405689e31cf20dcc26590378a7617aa81ac4c70a7e17ac1b9836d13c62e34819c13d05f93fee26f839d033e069c4f18b43189619442b682971866117c7fd4fc9a04a0ddc8198613128a313c62482bb03460efc4f2834b073e02a4128824b179e310c0c2853b038a04c409e8b8f059a0db42e0902d1f9140ce30889451892068c4f2903181523e7a817cbcd03462702816c7170cee0bc2815cc4b128e068c4f3813d20510c560ee8314a05302a40c2502793c602a44a15025834e408e3098c48a04304c417f501f80ce009280bc56d1f39404e38d90098d66138a7ffc04903ad3fee29f8f9d9f3a17f27f4c6ad08653f5e1cf83be9f87068c0d08bf89f733ff411b4f818baa172c1668f809f6b3e6c1774faf869609327d6cf8f0bd13e8e35f847e9f033fa42ff4f7f874209f27bec5cb0bf53dbe1b484c101263bae09981809dd3035413e46c58d8a1ca276fc0a903153b5e02481d09da30e740c98ecf828a0c7a75cc1d303a213b40058fbe9d5700fc0ea412980ca04a2095c12b05bd3aa60348ee0824b11f409246dd80ce1b720c1c0430306050c7c486f89d4b19fc332823a9d4713e47d64e998a363a62750c00b03ad060e02181829d3f1b0c24444e9808e0f7a1f3c39f1ecd051e1f483e7019213a40a34e99809a0f8a74ac26f20251a9e21986b10d4d14e628a83d88827104c29c4e9385aa0c7a747c4ed07e939fe1be8f869cf7146c0eb4e7986ee0efc73bc34b04a139d60c888da9ce7018401d811100f539be28d81d49cdb14b403083f49cbf09140ea4e5d807e0742228c13d06fe133c0c4444b8896128c22846dd84ea1b72390c50f0e4207ba1e7c257079d396e019842909cb11a435b86b50d2a1a7c2724e5585aa0be2725c6ed0a6526d680283e8909313dc2ad470b83de10a438547219f4614ca38ac9b503dd1c3e26786e6817f109c05f470b936a11a2383c25705891c0601a80f500fa10a4324465f8686062a323c50b0b2e14ca0a3c1470c3119061d883db89c23dc20f7c0330e0d049628983da8013002409281ef022239ec73a82131ce507be0928009007607bc3204125824a00240b3803b0c8e01840f781110cbe3aac0ca83a9075a079a323c647022200ba373c37903111b961d181948cbf3a8475482131d3d191e3908150824b05440928ed90e0104960a881250e1e018c7d386419cbe39ea0f7c06100f504960b482ff1db2054438a80f5024a01dc0308eb907fa3b3c74c412582ce054476c82ff0e2a04940c880f50c8e065c004819509520d2409783c900763f441ef84f509da00940f7809d1d720ff44ac84871dd518d622a8a7a812b0b6c0974055835e231a017c6e51da63adc0fe8ec08013059c0a8800902d200bc76c80551c9639dc7378e79012a39ea0dac4cf030d025602c8e6c80ab05440b3800902d200bc3738ed900aa21244a0884b00f201dc77440559caa3a947518edf00fa00cc2148057012a18d431c869f0d2e1392017c6e70e163b6473f80551cba0fdc72d8e9300fa00bc0bf8191019218f432086370cbe025422a81b49cbb015476b8e5d1d2a00cc214807d0322025474786349cff3a941fb8ea29cdb00cc383851f1da12e2e03086e2936b1ae434b4009808200245c58e4b02d239b473a8e7f05fe05fc17589b5030e133c1ef4e8f8c7603225c5c00900820f240b3815102d21b9c17f894110922e2c03b8e8f1dd339c4755c19114d939c60cb84a91ce13a3e7478ea105d63aaa76fcedf1ca93a5672e817f1d293b7e0bf8e8e9dbb1bac2994ed980c60fc2738c195032e0d241a584ab025e3ed2136c4e1033900260b3815104da018c03080090e1d09b6020815100f6047c1368e7b0e1e3e9c72fce75040239c2136c16702a20fc40b4871505fe0024092819104da191e72f83fd1d2a191c76f4e5f9dd23a64323c2eb148509b60ca826d0752079a0a7c415010d049675483fd1d49002638a81691d720f0c1fe80571d52397c75e8e99061204940c8807d005e06dc0a7864700113b3e77482eb122d3ae676e871504023ae2272c3d909ca0fa2380c7011dba100c76b472181ea250238aced307fa3b3a387ce7b07fa39e2385ce7b080639da383c429017d1c061fe83f71db11be604c80248dd31c8c38986928dcf03d407e8e4a8dcb1b9476381f91d791b9610082131d691b8e13886dd8a563efa36dc5d31edd07be0bb81ee8da70dc47ff46d1837e3eba367c3711f011b3603386e28d97163c80b432387860c8a21bc5d3086d17b62e985ec830305b40c0419382de064a0f0c1b703c1) (ReplayFast.packedGroup 6 0x3b603e80ed012d41c60ba90729f6f11f457646f78dee3edc1ec506fa0de41c483a8cc7042a356283ad071040e08246705071a0de41c482bd05719e541c625384b30fd20104227834506ae09448379025008241d48388d54a0eb01041048aeb085a3702839c17f132d41be25384b302f605e4382844f0fd200fc1a2835704a241bc65c82151a0d41be118906f20e310b4575506f99aa08546e05067840e3392812d067204a342a833c22d0462356a3f4c34506ae09442598179094e05ec3f48d9519ea41c46a7823320de419c227506f9a9e08cc0bc817b20de10b46c283c9004a13d41f05071868a0d5c128902382f205ec83847e9a0460d141ab825102f205ec3f4822f046233cc838c1d5037a13cc01247e9868a0d5c12887e8a0df05e40bd87e10fc600923f4c17902f61f943f48024a0cf0f243f28024a0c3418410481fd1a9941866ac81f11ae940d60868fa0a0470d141ab825102f205ec6859023004a06f46ad822d0fc9408e1a2835704a240d46bc902303e2356a81ac17902f606fc01284f3206a414c0ea8d5aa0a708246f25035894e12cc1e4844f206a08bc3f1905320af08246835053879210b41048dc0a06b13cc1e4903504621f8c21681d51aa940d60ea8cf2a04b08bc679502389e607524bdc1b112f540467cf804311dd3e6e26b85d502da12fc3224ea5844e09f2705c3c9079a111a629c4d509ae308a621c3a902b2065211fc3a902be065211cc23f066608e2460c8c1034623624bdc1ad034e25ea620cf4f1c7e0fec7ab4bcf8b5240424f2c0890182047a183c30713ca29b2477c4d111dd27964f28bf4971f04f417f49e5835230ea489c363050e2792179cf9b05e5106e268891284ff126c20d848084f709fc1a5827a968b0dfc83044378976404c21b4ae5850a279610e823a9293154422349479c1609e24a2c7250bf5244e09e88ee920302ac7cf48ef870e062237fc0ab030d0c1e37f8a6d129223bc1bc830691df184c4f2430782de23bc1df8fd70c261824307838907422f3c5728c491886313c6289053168a069c26c84b906e208741428945209230d42b084370a8e1c4478a8f690cfe0c1c2fd48ef92022b9457182c1034e23ba480c283128e02247cf81851f4a04f481181a71202244c10e8369038e184c6218c4f186a151c2e082371ffa41024a3cb8f204a0624268816f12020e646208371189e0b044a34c41920208740c484cf09a20a0c62089130c26313c61a85d30a8e3a9416590329883240410e8283038e08d433586130e32310c6278c350b8241025c7c13d2046069c489890106d2087462049019202251415a8b4492030b0415b890092272e3c160891298830a0c0e382350cd61c643098c430972183c7fd8c4e93cb31240d189e48da7087414486d2929329b44a48941034e30ea61cc4df073a172c82b4c3780ce079a5c8c28b043a150c049823a95d308740ee826295cf40d438b4ae18ada27a61ce84df0bf9252653686ff129227a44f081a3187527a61bc8b3f132b0e8415a83be9293182430780e7132a0de482489e9051608745708c4d18a6252461c84bd06e210dc38c866b047608dc04481c7030a04f45c84ae185160e6426f8ae1186e12f42618c4093d32b8c5748ae7097a0a4457049958c12183c4f489950516419c1b8836f13cd418609e818495c30e6426f856d20c22b8c5738ae120db14fc831c45b1f3941862b68c370a820dc48314c37989630dc2a19060a0d70bf417d813f20d314640ea50678ada0e6483389e3189641962659064a0cf15b41cc9066932b2b8c0d1899493d327a40d18c4ca0cf068c4f384bd20cb1504831d04d0bd5418622d905aa08b0e84822465386de3dbc2e086530e3a410282fc4c70bd525264a48ae92092150c61c505d9ffa17aa82dc28b202d41667f385fea0af052c2ff8f6b0325413e044904ea07b0da41668329038e0bb481e823ea0ab14640e950538baa174c629505183ba0982171c2e3030110ce219849709c5413e0988184a09b087438887190cde19ac3148263046e07dc2cf504b8a3217ba824c0ab1f49411e22d84e2a08b0ad47b35043843a0a2c11d50418a8e131c2f6503f898e10da81ec6770cd12c762e08b1ca0730ee419a82eea06b1afc2414ff583c63fd2817c079024540b61c885faa0570cb47e5502788e2048a7fdc36d0b8217a237fc6ff14d93fa6362848c90573e742d084971fd21bf237fc6ff10562fd27e4c3830152061409b813b1dbe128c03b80251fc2230c7e1c10b010d2f460528bd09f6b0cb4622c2a7077130ce2b685fc97a3026c0124b4789561132427c6830d7e106c23f482b90561bfc42749438a2e0f8a49fc6810e3520ae37f882a909b3e142f4482b870606940d4838f034220ac813894303163e7c0c284b7189604c409e813b026e31045c685c1065a0d9c2f4871d0d221c5c33b884d163a0bcc1dc82cd038a0a0c5e6893f051a2d0a5a0c3b91ef217aa592cfe70bf52c761b68fb50bd1277e2bb83af04f2019c13e49d183ea3bd249fc221074e092c04d802503c6034c13b484f9f8627440d489e2905720ac0d4884e8dff182437f48c38152061481c82508dff230c37f8c4d127e314c15d8377034612f44f480a9188a0614098813d17220db42e085e90e2e19dc1df834b073e092c5e881c5059a0bc24d2d035049524fe62681a32062))) (q (q (ReplayFast.packedGroup 6 0x3bc06084530966129c044844d06ae0d140ba80730052094408e85a8805333bc01480ef00fa114c25984a7011211346d680751be218f434a81471db63714214840507b2144c6fa41478416356a03accef005203bc03e8cf304e2014c371870300d637546a483c300ea18c4317869f0c76051a31ec6a10c7a014c06582570e0637541ff870899e710246f2469d8d3a0fd2677cd7919b3080c6f24cc383462972660c17b02ee32f603380e4997307dc0a848cb89960dcc2f5446d88da24ca385c7ad106206a443a470380de3ef234cc66b0d1916a646388f30126252a236c8cb035e06844704071812e01c465e8067199233340fe8ce080e3025c0388cd900da330c666806f199209641a680c106ae09dc2364071812e01c40358cc30182333407d8345069a05dc08c8191077e33441db88d888db030407d81770232064446941018cfe1b52038c3e50182333404b8357069a332413b807104b232e407d8175023222ec0bf8165198103ee04b80fb19ea03e40758ccd00ba345207dc10101f603cc65c805d19dd025e0138703012e16a423646498eda068c3cc46378b2621422d4c51700821a62236c46d0c6e1c0c385803f0b5211b483790611f4e1922385c5a908da05ec0bc80250796084c0bb83070e0336841fc8d9c8c93082432483f91aad16a62d4846d0c6f06f40df90608b53341c04b870308da009c31b85a9206a1c04385835702f205d41a6817b0a3200fc0eb869d004a1e1c14882a70eda1dd413b83e703d91c2e6ac82051b511c060bf81691a6918de23686370e1637a42368357069a09f4692825d0e011c2e04b90350e051c06683870308da0d5c1a28fbf0d3a00fc1258d59045a2aba31bcd7503f236a204bc0971bb6025c23682131b49025e3818637037e33fc6818701012e18fe1fe84031b6d025e3808d030c6e025c2958fbf04ae11b467980ff0ace1c0c0df8cff03b61c2c6db8d1d0a3e015c31f470b82f605e431b81bf0e16009423680970dba33cc07f84b3094e1c0c67f84490852047c3a4470b88da340c2ce86370e0606fc67f8cf301fe1c2c698470188da340c31b8703037e33fc04b86dd19e605e40bd83cb004a00fc01e8d3103de1a5c31c82091a221c046974d31807e1922681c6370966129c38181bf19fe11242368cf306ae05e41a2817b1b8210a468183cb004a00fc01e824b1ab234d411690709a0733fc6e08dd107ee30c2679cd0708da18dc04b86dd19de03dc38181bf02f205ec679803f004a047c3a74cf3841233ca04bc7030c6e06fc236817902f6025c6ed8d030796009401f820902a1340e04b8ddb0e0618dc0df8cff1b7a05dc6e683f9060d025e3818637037e009c0bc817b012e146401f81d70d3a00940f683e719f705d40bb87158efa1ec40d08834812f11b43818637012e06fc67f8357068a092c25984a708922bac324842920ad19266e082091aa9025e115809719f606fc67f86490e2a100c683822d1ab11c560df8cff0c92415c07f822d085235646af87151b0933ee681822d02a119263248cfa800b10a40024cff82f205ec1e4804100491dde1fb8dc08c9308b46aa46378c6e418423646378c6e05ec0bc87050966129c22481bd0e0600fc012877708da05dc67f864919f533fe0bd8179037a00fc01287051a6235ac0fc8d9c8eef0f2c1a28175069a05dc67f8db708521ddc3d581a1077e20ba6b8c1bd007e009231bcd7108da07f46ed4097807e408a002c3f7006611a472d86b7000a18dc04b4d1d9b92347436e8d6a9b0b16542344cd595b2264c0d18a1c91d323a447f88ed051624e247fc287052a23e2474c8e912160a8447f47038e0611b466a8cdd842236a231fc07d0c7d33566708703804e0d5c0bc834502f641bc6c48cdd19aa1c14125870299ab3b8466a84070802361266accd907f2335266ed06f08da05e40bd8cdd0e0a36645e74cdd99ba101c2048dbc99bb33742018cd49b1311b410a8d89179e11b26c4d06f08da0d5c0bc834d02f61c146cc8cd507f233646c4827d03fa3ef46644d99842a11b26c4c357069a05ec0bb80e51f660c0a6c2cee11b6d1c0e28b87029ac710a46184d4f80ae18fa5e7c209198d1c0e21e8bce8a6f14dc7ec446d9b2211b43818ccd007e353c1068d808e07085c6c045c3839a092a236c46d1b22009c3818d8502f605e42e18025079636241fc906e8b87170c6c847038a2e1a6621e83e088db36440bc817b08da00942e1c1bd037e353c0fb8d6288db36346c88cf5004e12cc1ab834502ea129c0bb83c909e614046c2844903de10a434c87770f561c0c23685890abe156c12585df1b320f246c2850f09e6075c17085c30b76366a236c1ef0d2e1ae4214840301fa068c2364d3188520fdc42347e98f72068441d469d82f205ec80a464987ee0c1a319c4f70ac5009e3f49053004e3614026804120e9009e8298cf51b2a1fa425984a707a21444216844f1f6e08cc6a780491a6200fc666802702ea41cc1ec86970d3a18e43198d9908fa27b40468648a0e7101c6c8464980ea00143244fb7894e12cc1e8844f20a633d46ca842d0fd20d141ab825120e601246988fb71b3141ce25384b307a2113c8298cf51b2a10b43f4834506ae09448399075999a353c1058d80a0e705d44cb803d02fe34c2837c177060d414e83787e920e6339401f90531ab541ce83782151bc9) (ReplayFast.packedGroup 6 0x350e0bc82d71ef5344e06c8d129a83073409f82fe9a7f3a0c61b8ef09a7b071417c4d39968a34d67b8808119b934c627085829a5f020c66e4d299f561522692c1ed05011b461c6838f146d0f6e368806707b53476276901a9a3301ac7df4d1586562f72689c0d70049344627a84f306a20d0c11382fd05f60124685c13900490d361a680349a0f0bec17e804903a9340e2a08af099ff0b5c0124cfb86fa3dec7c482d90a0d33d6267818c99e70e3c1c58a5299df01147fc48d3871a234a672c18b0312010c7f748d387162cb2180c8d3060133860e7824e99bb06647b8806501bd32e665c8f0299b301840f34cd189c20ec43004ccd8ace1682664c38301660942663c66b122533061d682809867011472f4bcf8a7e117c7b688ff8a7e417a46bc50703ca0c72469c35104a520fe343866c8aeb0dfc0c445738ae615d428347d18736416a3c2c4991f9112461fb8e5a84ff124413f4777873630ca3b5c4d51f05173e28e85ce8e8b0a4c47f417186fe40ca093c171024d10461e284108c4f0f14313469d89be1a722fcc3970bf114e60338e94806f00dc29c412589863fea01ac03502491cde1b890408e0b0e0c76f432380b20c8a380c04d1cdd149e02685268dc7062c80880b88d3b0e742fd45f989b63df224cc0a916890c3e7b485fd0bf21264187867e8c7f0e442b682951f3918c60ac83a9063518be7b883068c4709e413e8081203d110e267818a84db0ec413644398872110c25a45cf8a163aea1eec25f07b9171603280e48a27068460043dd86222ca21a9c3b30e1501f600d8fdc80eb143c1ec4071804e01f41a9807500e2333467080f3179d0d4e1a98217042a36021a9ccdd1b2103ce022869c80530124014407d804e0d141a9807d0a3200a4123804905fa074a04bc0f319c233241008cd080fb01d403e8cd1012e338203ec3dd00ea01f21a6c6230b8903ce079834c87bb36a41078d5080fb085c03e434d9b52080c6b340fb887a03d628b83dc81e7085c0ff8d74812f083410b8cc680fb33841058d5880eb025c03a80f500c205dc18381bf19fe03cc736807d022e16d423a407d80fa083431f815080fb01f46ed40f581e6025c03a85cf0c5d03ce0bb80f3060e01840df8cff1f4e1b8a079c09700ea173c6d4409786ae0d340bb8167012e0174030827700ee03d46a18d811a32359c079819104b2234a07ac09700ee0d4c1a6816700c20c6c02e800b068a0efc318870102ee064438280fb01ea03cc2898d8c8e0b236419588d68e03344c0fc8d148dc71c046d4469d8a3209240ea4097812e00ec1a68345077e05e40bd81770d3a1c2c012469d869a0d141df8cfa8c7b18f40d081a90f0918f63ba81a3107d18c669f81f903e6350403a8d3c8c5f35640f98d748b9f173c10682011a99173e6a881f71acd144e2208fe281d305d40bb87570f06067c3dc407d8eee374203ac03f0053091c8344027804e41bc0148d2900d2017403e4029a0de009c0148d4900be01b403e4029818203a46bc80751b8a009c00580291bbe0d5c1a2834d02ee144c67285cf0c5e044c08b8d9504ee094412c8e6f0322409450c462f828a03a46bc834d06a605dc0c88dad06360c2446b45cf80ea37140148ddf01ce18bc0758d0a8a2733bc074d06f004e01bc030807d9baa33942008de480eb05dc183807519ca101c6f24075804e018c6ea83f91bc9009e1a2817506a6379403e8d0b004e03a46e280751f4234a4837840719ca00f401f8d391ab636b417c817f01d60b9c45e4075804e3e840748dc5004e01f46858de506ae05e41a2817b20de0fe42038dd519ca0f2c770802500ea094c69481bf1af20d5c0ba834d1be20a0412f87370ed602343e840e981d23394013851300f503a601380e91f4234a2074c17b02f20f242898025037e35e4013807d1a1637941ab834d018203a43a284011baa3b846f8828104be1cda289c17b02f21c146ad8de50082083c672402780fa009c6f280291bbe05e40bd8177022e339418384071b8a1c141078d5a80fb37940148ddf06ae05e41a2817502f605dc03e8113022a339418384071b8a1c14023843f0b9d01f66f280291bbe05dc3178dc500fa00ec6728407060d01f66f286311baa0f2c0bc817b0a2600946bc81bd00f918c66f281770c620c1a317c0470c5d18c60148ddf08020fe46728dc5007618be21f8fe28b53044c08ec03b00f501f60fb8d5a805305dc183807d023a00a468580470b52018c34e451382f205ec0df806f0049047608e8d5b0052342c22984b306ae0d1425384470c6209346ca85130c5e419a318c453094e12cc22380291a1605d40bd85a90076044405b45a9823a16a2317c357068a05d40bd803b0222173e12680bc8a2712cc0ba84a702f602ec05a8047088d0476837811d19e6339208ec11d00c601f603e8dd4823b00a46858045037a05e40bd8705004a0f2c6e283f71ba900a604480291a5204742898d78823b047466c8ce48b5333946ad820f1bc9144e033802704de330208ec0291a5202240bd817700ba173c013407582f205ec6b840298052339408e8074828f3b6c129411d80c637540bb830700fb0ff46f240758052339422984b3094e0224226817902ea05ec03e8dc50852215403a407d81120d5c0bc834502ea05ec67f87050ef2215412980930fc901d642c89eb004a00f40bf8d388053)) (q (ReplayFast.packedGroup 6 0x1d8e3b187729d7b073475e4d4986ce35220f5c1bf03d518f631e87a5035e1d9286cc4d709b2135454e50d7802a002c05a452d8a5a141a714ce2707f238a286acf1d07f63c8a79ecf3b07f63cf2026c04d07bd434e7118e1d07f2387a064c349067e0bea029c0530191003e00e800f01713f7e26885ee9b7b080c6b24db79b7a36da6edc3751fbd36f66de8211042a36aa4bdcddb12f5434625d84b917fd225625e84b91129433e28c8562a19b3a6422550cb9d2630da710c4bb0972253270bcedb0c360bfa371c4d11f3e02043714b259c4207fc779414182820f7a4f6c4bd0972306a18cc397164a0c62180c4bf097612e44f6404d809a0c0242ec4bb09722172709c3810bdd05061bf8141008e06126edcddb1c2e07f41098e129c2f376c70b81f91c5943262678446a18f3fec05e50c5814e0092861c5191d5518ce27686328ee71e840d187728ec706a40d78762a18312f425f84b91405342e0218d0a9da7135451247a78f4e11543d44cc39da6330c4e94ed3835206bc4bf403d807a342a75ec13f009d3ade1b2836306ce2682708c0631c1b00fc03d4e09924606b44df4df19c1a384470481f7041e37c2708ce0d042e08046f84e099c12080c75b4e0d9c1a38440f9820b1be1384677e81f51c5938367698ebd03fe3832180c37d008e012c180497b92f63bc477a82171c2125ee4bd8e230402386a4bdc20303fe3c4a460c2d7027204ba032c06500ce374245bc97b118206bc0d488b6a17f115421b4cff9f1233fc1ae44438156110a85ec4bd097612e46334a19851a0a6450c50bb86c60d9c47d50b989aa122200bc0170016050a85bc4dd0296064a333d0430cce1dda85ac391071e2a8a859c543207942c614290b095d30a742b68ae8a163087413150af83220c4a832c56d06de4192856c70120aa159422550ab8eee3e3c47f50a99f1e17aa83bc2cd20fd3f9e0ad81e306413a9e2b28ed7030901f683b807d0a0d380e29381d90a32111a2ffc0af0276061206dc5c10266380a006c00d1d4d01f603e802101b50c561cb85cb0bfe3f9c18a4eeb86d63baa842c8ef026e42146214eeb898a3baa853c1e719b201ac0b550a58656272a851cc0d034a2a12843c4cf0276421a850d0a1035606944c350a193ae067c53146e18dc217e284fc367064e049484ecf791f95426e7ba8264a1333ff411c4f81843a3e0284bcdc90d2542560a58316a12700ec0b540b3870602ca848c651172d423e0928c7ea11b071c589508b88e60542318c63104de310a177c36105dd422683a8ba2a10f02c40c35085a022344a841c3670bd5419e2769066a1030e541ce8bf2a0ff08741b4861e9993154c664507d8b822a3a172cfa90c3e0b9411b4fab9a0631d458a8543195d340e7d5853f1a053eae7d58b12a0f70e141ae50798a32156a83bc01f0032036a18dc33b05960c6c13040df803a005c06f5075864e2f72839c2dd063941661cb9059063141c627e85030af917fe26d85fea0df15b461c506b86da23fa7c9cf930249419e2778586a0c30e8c1df505f99262d6c2b68c8e816f00ec05b505b85b60c7a82bc38b07222fca829c341063d0cf633b833ca083076c06082769f030e4c2b684db1f0140660ac9018862f0e5c2e583170bf140de0ac831e84d31464134503583c609da134c03f03ad0996134833704c940ce29d844aa04b11d40a85023899604cc58e4e7b809a39ea80fc0890895406e02e80dea02b40545be832d17854056194832b17093fee022804305f13fd61b182369fe314ac2be4fe386c608ea7eec38120d617ba7ecc2fd00920bea7e4c015001602e27dec021002602d2232c46518753ede24f8fb39ee23b7676e8fee9f57151c6394fa7844e02840a74f918e02112a7c1c1c1037e09e2731cf151d8208cc7314f7d9ffa08f27b6c55d089d3b8628c855c8bff172c2ff415f89ee15720aec15f02ba009276fcebb00d609da76ec043008a0bfa75dc27d04ee14ac0f64eb5876234d2753c00b01bd0c6e0ed831a9d0740fc7fe8e829d2b136c64345ed9ffa17b2741c08f0a8e08e2187c39b0cde0c3a6abcd57046939be10e82349aaf04c46ab4267873615b41334e6d87463dc272fc39307362fca72dc3a31ecd38e61068ef49c0b0e641cd8aa29be3384c702820d1c2d274630982c482c305840b5482b88be0a5c1cd856d10551bbe3778ec713a2388a377cdf10406083c75a46798cf21bba6fac15b1fe937c670381f71c2137a627d85010af93796295857e9bbf12ac04f80869bb7084410a81fb1df937561fc8e389ba30b5418d4dcd833201947b84dc98e2237167b485f89b833fc40ca4dbd9b6e334c1098ce29b6f333c6c182171b2536b61a8824a9b531c8c2fc42f585ea0d726d2c4651f2115ee1d7857a9b43136c3bb4d9d898e10ac2f54d9b8c2e3b7246bc2d51ab63a5c2ed88d69b33098419d83129b2b0d9c2f44d9183b60c826c6c36506c6267a46bc2d51d2e0e9c2ee88d699f71c0417f457b8af615e467d4d898a7608ea6c2c553049d15562aa85ee9b032d940ee8be687b70ec427083da9af303041304d758762138469c445988b235c61e984309ad7070c67f4d678e2640da5a3c49f168d356e1be81cf05f50c3e18782629ab3055c7534d57838a0bfa6aac05d00f533d62a0821d046d02ce0598cf49aa305940cc4d4d839e0bfa6a4c7130bd5) (ReplayFast.packedGroup 6 0x14346c385af8426367a286c4ad1b3e085c1008cd71ada042c1378cd90b0603821eec13d01750f6601983d8800f0f740038db5042e0f9467643dd800e37ba0dbc5af00e5043e286851f2009001e00383e50b6e36da003c10f000e0d1c1a785d70bb20f941ee8615077e01cc0db43e5803a12b41a7816721d1043e003801d069e0d546f58dab021e059c6a3831f1795043e6718dab021e43da1eecce9042e36ca0dbc1b719960c8e10b8d68821f17742ec8ff0820334ac6e380570a1e26d2039c5dd0bb209c46f2403599ce3b8466740078202159c1f280070a5e1494229801d096212b41a784a50bae176430a850d00e600d41ee85330dd61a7c19187091892314462784bd0be6138c36a8655216e29c47368199021e09bc23b8d19089d14266d7821719cd0f761a3834f077d00d62c580348203001c276801d1b5643d402481d50bb2175c30a8347069e0efc2ec85d70c2a0aec23a4073868e0d3c1ee4007800e06f42ed85dd0a0e004c0eb8525078600741a385d906aa0404286872d00e60bf40b4850919cd01ce2ec801d07861494286872d00e636dc77082171b5d040600981d705c2075400e8dc31bda16ec1a68d3702d2338c0808de70a133b846db4101803a214429d84b1094a175c2ec858f1b26185415d82451a12113c07c8660800f0074256834f0a32001c01a858b1b5643d40b290e8806b00746f38dc71bee164c2dd8d971b5e43ac69d821702d243ba003c5190a12149400e80071bce371c6fb85330dda1bac34a869f006a0c8c69d81651a95001e29a85090a4a114c1e1801d0ba2175c0038cb71bda16ec30b85f30bea36ac87a870d0d421a6c0dc81bb115622842f085e30202138a386c32302ca351a30bc5d918a1001e29a85250786176429986eb000e185c62385c718a1001e29285330dd61a7c003870c8e5b162c29a872d1162226c2e38d9a8cc31d7429f87488a4330fc2b68c3c8a370434317419d86b20d1c0ce406d8962129422480f3088d007628d801d00da3a646e5451b803a01b474c90a119b60fe466b43dd9dc20efa0dbc20300bf0804669401d80da007402f85211ba50676089811704a1017e1ee8e7b003a018402f819d0cc2370a0cec3f90a35017e03683dd1cf600fc0db81d70a3207441a7801d00ba12b402f819d00c212c42528117048a113c4df83f91bce349c6a38d09085a39d24dfcb231b8506de87681b68cc335b40fe8d868a4301846b782011b45146e6c984af9aee07e46d5401d807e007427981d707bb0d1c1aa81e0836f370c1fb8ddc803b0d1c1aa8521007e01ec0db801d068e0d540de816907ba2f4417e81d087bb00fc03684b106b201ec0db84af02d2059c1a780870216033c1ee90cb1ba2146c33083f71ade368c0fc8d8a8cc30d1c1a783bf094a062467e8d6d1b0e34cc6cf8d4502fe0edc18489be8a37363c6d381f91ae512be2d4810d010d06de01f8355095e06f40db802487bb0d641a381d103ae146412841b782ce05a4097406d80da0f740db851b0cc20fac591cd9f040235b2330c3dd036e0d1c1aa852183c239ea28dcdc30a363f3a1eec06d07ba3a646e143dd80da080c74c83eb1ad90c9629a858b0a9106de0368e9919ad01b61e585dd06b2176c1a78355037a2c8c20381b70a5a141c29483f100da01a40318cc5064a0a0465f8ccb19da0f7467444eb999607f466743039b1e07f46b941e182d20bf20dbcb230806101c02883eb00df369c1008d7280a31464276850f07820c0c747805100da01bc0318cc51996339c6758cbf0a4243cc674853504be33b40db85bb062213ac33081e09ceb03ac73a4b23a1f2338c0318e8f21f2338c031803f1c220f2c2ee83590962176c1a78355095e06f4296850703aa37bc294816702d2351c18f812f1b560c340128bd11f862c8a87fc35909620d54257810d0226021c012803d02ce04ba87ec06907e143ce2ee85d90a5243cc87dc5af0af943e66d583eb21ef07fc6bb50f59bda370c6f78d370b7643aa05fc02d017d14b62ee85db079614b201ac3f9006943ce2ee8359069e17642948ea904ee161a878c045048a3fbe0838fee9dc316d477043d9885a0f62770c5dd0bae3b82877c5dd0bae16242c58ce71dc3091c77050a18802101c6dd446d916e428423650eda1da0ff42018dbaa1db373c1fc8dbe9647364c6bb8359069e09e46f5825b1b2636ac1a3834f077e0edc5914e0d8a3e14846b74dcb9ba6370c1fd8ce28a1b143c2868dca92a7015c386448780c238321f6c3ed12e2151c4a843ed8a8615044a943e986f2061202cc059090e0fb2000c3f7084e14441f4800107b143ae175834c8af717642bd50e983320c1a68cc045048a07542768d188def02ac22546cb885a00cc37b86caa1cf1c8c38988caa11b42345d950e59612151c63250e3835a2622870d0d70239437e86f8e0f1c5e07cc70c50dfa1be082c0ff8ebea1bf3b540fa8efea1bb01847df50db875a1384320819902a6344a86ac2a10771152e19383b88827152c2094ae7824a170457350b7873a064a78cd0d5080e100478c4ea183d2079c2768ea0a09b07440e9800b09da07b27c1c395216d3a5626b8e9486af0d5c038853b068a0942768c4df1da12cc6148904c8c473e0c31148c38706230a272c3f709c90e5e1cb8b2294d30e441c6838b1661293e25e84bf0f151dce52785f914d1)))) (q (q (ReplayFast.packedGroup 6 0x16000801d000e336c6e9803f005a00d46808051000200146eb80611c1a00ca028c4ad069e01ec085862e806b00b401f800308a601b425285d08067000c0008dbb003a00d2016c00101dd00160008dbb0a1e000c229806d003a03cc1238523000a34046c58589045600cc21481ef0d2e1a5431c86ed01da348c06586dd1bb2147429940078006114c03681bd000e00b41f28ce70a32091c29684ea805b001c1e5800308a601b400e85dd06b2176c1a781bd1bce370c0798519048e342429685071b2610a46bb85291bd609e412d8b3c800f0074003802d00b601446f5405b869e0d5402d86a302ce0c7a02dc05b1afe08046d9405b803a0146256834f1d5218ba016c00719c633a4016805f199500b629483f2800f001c0164035806a07ba016c00319ae109c22980fe800f000c2c685670a76114c036801d037a00fc003802d050616e402d828300c616342b383cb06b20d1c1a784a500a201bc13e870303fa35b2037c10501023f94012813703110146141853b06b20d1c1288cfd085608c4579402d805a014201ac6950069016e2138c3480a3001c01f80030b1a159c29d845300da075402882451b0e16e42138c5a80a300fc0ea822b0a16000c00e805119fa10ac2e786790649014601f81d5045614742858003003a109c19286f3006b1bb43234007807e000c2c685350a7600746e18511084e001c6c9802d03aa30cc115806f1a1100b60318e8e800f159c001845300da007414185b91869000e00180011ba60074256834f1dc643a2001c02d000600d4000800707ca336a003c00700b633a201ac02d0006000401a8dd9042a080c6c581b71add00d60168003006a0fac1018d7e806b00d41f582151b7900d62ee85d90a5243ea016c00301ee04046db800301ee043c080851d006a162c028819d0d2a085c01a850b003a12b41a78d9f005a0f6403a8cf9083243c4317419d8a3a162c285801d1c95014601a850b003a392c66b80350a16007434a83d919760144619410f8202000466d82171b45040600080071b16045c01f8567003a0d641a784871aaa35bc691828104be2cfa003c01d095a0d3c00340f7800600d429d80f7020200fc0318e11033a3a3c0ea4101850636da07bc001006a00742858dbb0d9634040fe82151ade336c03085a8806b000401a8dd71dc203be6c58dd30426368a065c1fd1add01ce10a8d8a806b06f41e580351bce1464770852d1b2635dc0fd8ce3007e018c70890ff03ad016e1f590f2806b00d47708509022e384201ac3eb003a12b41a7805b1aca080c003803480b70074256834f03fa085466580078a363842001c001037a01b46e78ddd0006378428c82470a5a0c0a001c0031b7e3774287801d1b4e001c6f185cf0dda1a541ec8d05048a084c6c740079b4e001c6ee40039bba01b400e80031a0a00146f08dbf0a1e016a003c213042e08046c78cdf171635ca002c5dd0bae433a001cddd00da032a000c00700da00046ee8005000601cc68280cb8aca0d1c1aa8da705fa085c1098cdf1b1e04441ee4073800e01b428680011bba00146f0850f003a016e2ee85d907b21a543768da70402084c6b98d8f0b9e09c46f14005848e0012001c22b0a1a001c0008ddd0a1e00746f080031bc614d42c5805b1a0a10b4037cd2907b1016e000800700b63772001c001000e37740018d0500b70914002cd8f0426369a001c001000e37742ee8359068e1764044825104e201ba000c50d0002109c21480031bce03cc6844003800a143400084270852000c2d3800500b6143400084290b76147c21380030b120074080405b800a143400084270852000c2c4800700da00741238de71a1a43c4695810f12a5000e003806d0bb2148c6f38d0d00063e546194001800a1434003806d003a000429180cb1bce016c2f08d9280b7148c6f380731aee144400e85d91f2a016c61986a11a121a541ec40cb800e00040368c5b000a00040658073000e01b429185971af608046d740cb80020014001c5bb0bba0d641a785d90afa038c295827680030014286800700da00742c480ef000203cc1238d090b5e16ec67840018b120014286801d0b5a12bc6f38d930922144402b80f708d2139435b86b500061bcc34a869f0c76000406584e7050a1522257c0050b5a1624286801d0a3e143c2dd84af1a2e084c68d45bb8dba16ec6b282131ad116ee0fe82011b0516be287851f095f40144a940ef800a143407784ae84e309c42958586895f162400e85ad0bc6364a077c50d0b12001400e80ef0bc6124669386dd095d03be02b80ef09210016286801d000a16bc2c485bb1be603cc6878deb0bc7147c39045af800a16bc6f545e18b3630d22d7c50d000a001c03685231be6109c2cb8c5a800b001c036850d000a00742d785231bce164461e45d1848a04440e885850175148e2ee85d720f100162c485230a1a03cc003806d048e17742eb85190ac608ac00285d1085233dc1098cf88ba3001c07fc06d003a30c2002cd091b2603fc0024523800e148c2dc45bb8a1a001c036801d0b75148e286800700da007429185bb884e30c2291c50d000e01b400e8de70b761624291800700da007402282451fde04022ddcd631a1916be213858d18b514366e180071b7e01b400e851f0a1a34844a986a50de216bc6c382470c8e371a123c5dd0bae146412385628a1b) (q (ReplayFast.packedGroup 6 0x3be054824a805f00bc0778205041207c477e40ef840e07cc71c40cb885603bc28084fb09e6006c1e683c9019603dc7df81ed1886160c137849f0c1e0f2c3098fbd08d103de065852d10f2183c44a80ef08a6121c28a842b09c61b5436b8f690e2614d407b81ef0bf21d5444e81ad024a1e041f9881483df1cfc41481ad024a1dc41f9880681ef1d8445a81ef01ee06b4228878c8a6b226444685f9104514ce25c810e8a5b0564190451184de14b2234cf6d08e5032e215887908d20fcc21588790c1e13cc28685330026075407780cb034e1e743da829b038e170476685b70a221f042a08eee819713cc00981d5085614043a9873d038e1704309855d01963bba1f9c01300420fca299c735034e1e4a215c42b0036008c0098021056a07ac077811709e607546f8442b8c1e10ac425450f897a12be8098034885713cc30985010aba21e4299904908561394298850f1e5a0a7425787688857004c27981d501de008c00d8021085607ac6f8810d02ce1b92299c61308e203ba257c1a30f2510ae1d1803701aa09f41a183be81df212c30980ef0a6610aa077c0ef0c2614d425781690e1d14d60778613209213cc00981d502ce14cc0a888790efa068c00387b102161b92299c87908c221fa296d0531fad145626b888a8a170e8415b83be87970de47eb40ef90f20ab428084f301de158c308855e81df03bc01b83cb07923d647b18f511ebe0fe4285852d0a2a18dc794452d89e6008c00d801300420ad40f581d51971142e42387df0026008405c8ff70e8d03be307801b002603bc2858515058201ec215451f841a3d0228dc5430fa1145601b850109e616e430885628a23140427985b50ab9142e42387df0a8e214a284c3fd081238c201bc03710f1081e77881f71e2500de01b885d040e184c28444478e7206b43b64207888e14b426b8206888f00dc15643cf88aa0c1a156c85908aa212a103c4e30ace1b547b4851a83df22d440c81251131040608785fc806f14241e683c9006e111c2d390c8806f142401b85ab020100de28485ab0a6a07bc288801b00260f24705844b006e15dc21540378a1216b40f785110792112c0d781ad0a6a10642798013006e05440ea81d7015a11a472d850a806f0f2401b8f4f04123c6a01bc5090b120f2c28a80370d2e1a5433986ed040e0824299851f1e41081e7af8f27045e081c0f882ad1c7e0f3c78045778b1601ea0f7c78b097a1424303878d09ae14d422381ef0a76154c3b48371202617aa223c5ab0a1107be28483cd0792111c22581ef015a11a439781b10aee1dd20f7c49f0efe1e2c28486070f1a159c28084fb03de3ef229ac509079a0f2422981010a22111c864844b0a6a1df20f7c58700ea1d9431e89e9208a1c8c0f7876e8a6b14d42c5c5090c0e127c0d180890a0213ec2c3858b0e2a01d606a80748b170e84822858b0f8e1ed43ce8f931dd5162e06a8f708a6b004c01080b50a1214d439784690a1615de15e854986ee418229ac1ad0ef914b628486071115148e85489e88a3717f41c888348a23169c2844355879a0f241aa450f8a1e068c3b485410f15143e3c985410f8d03be07788af0ff6150c435450d8f8e069c3ae450b835a06bc3a14509890e37a2275c4d709b21f3a273c761034e1f3a257c50109e60f341e48fbd0892112c266855c83fb07f43ac845d10c90d56267835488d311a439781a70ec911a60d1846889230de41df4487817e21e2216c0d50c8107f622d81fc817f12bc303842d090e0c1c248860909d6180c27380bf0f8206a442040bf88c212ec29f85090f6e1ed43d284d5017e3f1a284c4bb09b206a4271843710721b5c3ee87130932049440544eb905e06a43d544e78f8e06a442244918c0e10b4243849089cb1f040d18786895f181c2168487069e12463048714869f02ac7cf834e890f140427d819d8c8206746684469835a1cca215c3cb079210aa216c42d07621384303847507960f240cc816710fe1d3c4258467085710ac62083f9089f1004719442d8f62069c3a7442b87960f247a480731ead10a60d7877c884f1ac436c4347875e0d1a00ec1a90f61001e00e800687e7114405c8b4487cb0ea40ac8e9287bb14c42d243d9838e0a647604101899a0402138c2711e7a38b21acc3cd0792133c2378355815611221a7c50109e60f341e484cf0156113c382855c867b0cf417643478aee09f20c6c38703190c9626786fe864723fc29f87190d6210c2181c38105f909e616a83ab063d09c67148401080e3cda123c3b119b909161b3884c842b0db47c2812483fb119c3a441ef8e2604920dbc3ab1f75067606a8580821f3f142714101879a0f244a440f181d603c46ff40ff9c0203e472740f790da40fc3ff40ef81de21942a387f481df14fc2a087e281db127c0c440598a4a0162065c7590eba150439a40bf9a921b5a03ac3ad1ee101ce2038dd480df06e40dd861e80db0acc73f405f856a0f9a02dc4ed09ee157a028cf1921a500d61b88541097a17aa019c45b18610076104801c805b11542308c5a803b001c1068f10800f3cfc1028f26800b0a4480b4003a1ce17e2000ce9900020fac00280031aee07fc6d54003800a080c1914001800a000c229806d0002374c0038dd7048e01ca003c0011b76374c0018005003a17742ec80bf0d2a085410186ed1b1635bc13885cf1bb1) (ReplayFast.packedGroup 6 0x6f46f8425f896601c40e1c44d0c2d07060df81bd02a207041198e4d1cd6097c73041c19ec63c0c12f8e8a833b070400c850309fa070c0ce85f48aff160466841c3838200640e1870b003210b416141c190620704282c6490ef1070643a8019038641c40d487ad03820b0a0e1c639038507060df81c101aa3302133c21d04cd0c2e33587192105070e0e081bd01521bfa07fc7950352200a074c371207e151c7dc40dd894a129c7c440198032184c3a58875036220c200fc4bd2026049200cc87b0032191c441401981ba00643a58647003e06ac3bc83830c2a0c2c31e40dd80320b22013c7170e3a19dc3489038803f20c400cc3bd077603747c484ad004e070c00c801f19ba1e5436587ca81bb009c00c83bb02ee1e5436586090f95009e00c86470a0613d4157855d01ba05dc2f7802681bb191c27a8503055e15741dd81bf1f1201f42a087e480fb1bac6bd81f31b5d006603e83bb0c8e13d428182af0aba063c3a58019003e03a40e180dd037e07042f140e982ea03fc013407d87761d2c38481a70186141427a8503031e13f403e80e903863e242bf88a70ada34b2384c1a710051b2e28184fd037e06f42f8857f0ada1b2c7c48db11afa07cc6af46cb8d9636cc0f98d7e8dff0e0c129457b839a15ea076c0ed0331157e27f855e85bb0b7418f44c5898a04cc24146f980160fc237bc3871fbd16d60cb8195093e16d20bcc1790a020d5a379ce7b08951bc60988180800f001c0a846b788de1bda201c39b0d6d07be24c88c2805b07bc0164073880601ca350c28b0d411a5615f86948ddb137c85b46eb80023572365c0011ac10b961b482e486370cd418d430f8baa0c3a35bc28b20c91abe1b48f80809b03d402646a587262ba2350c37119e90c36805830d0c811a5e1108cc88d2b02b46c241c38382070c2ec83a506b919e62eb907a8ce70ebc1ae40ef870603ba330c2cd212919260d788748c8f1d2c32381b110e90bbe19382cd05dd191e307883083fb135c0fe463d8c7a1e8439881b10f7118f631e81a9034e1d0231ec83b034a1d5a31cc50309ea40c4328855a8c6f0afc08f462f897a3652185c1770615097612f825d1de5188e26b85fc8623175410e856d061d0c2e2ec83b11f110636268818c8613188c184830b1d5d0c2618883091de1188e78b83091d65185e30b87f70fe214fc3f046178c2e22b42a188668c2f151c2a08862845b3b5478a822d1ccd17d63b187e90f0517ce38c871d0cd61a447f18337077103fe07f819f0f8617be2a0878e81ff1e242a0876681e303c407f45e3a0e20a022f0c25f1001177629a86408bb72504286c46308c225721f6c3ed11e223e429f88fa84fb09f4286827689370b5417e4413885e126c24042298452104a2e8c3ad01aa0652123c4e1048d173e1438fca861b03340094033844209dc7c3803304950c2618683091ded0c2e759830b1d59010e0408043002516ee7b885b5867e062a2d7c7012186112a293c44b0a4e05422d4c47909aa122a222c15502b60ab2094c4450bdd004e00981288b17004c86d457b802635aa2bbc01319fd15ce0098d0a807b004c01e415d802605722b1c0131ab114de00990848a6b004c6894521802615ea28ac01311ad144e00986228a1b004c29b4507802615ca0c1c013030514060098bd089f7004c3c244f3802639c2275c0131fc1139e0098506804b004c01243f580c60fd42768fce89cb11e4243c4c315cd11a602083de88570c7c0f34429885210ac55e853f158510ae2a38541173110a65cd8ac50a862ee21f9c06109da3efa1accc8d16b215b464443558a422cfa032c013074e088416a8e971a8605ec1ab8ffb004a019481a42f986a20d0c17c401d803a33544cf81a1144d0d3e0e38238855b004c04e90c483e3004c05186f88067004c28c8536805b00b40198c3483df106422a80331879032e6618a790a2627ba05fc99f0a86283200ec01d034606a44c9401d92ee06bc50e401b86c23ed2009c87900360074009401b90e6032c05f82ad09f6006c44585f9103e310c0ac80d51f7e0c82065c7290d6602fc156851503e207bc42e80cb09c50ab600981b10e9d07c6009842910f107be1ac834e83d70354621419b8d7e1aba07bc221056209f2065c45306aa0ab201bc3ad1dd1008e2308021821e1dda009c83510f202fc00980cb006e07c40f7401390f20fcc309846909ca10ac065819b0576004c01b801b0042039401182911d0d008e2b6888a8027008c00d8013004207ac43c80f703461df41f9c19b0c26032c28084f307e503de21584690f9e066c06582bb0c261f042b683771fae1e7c01b80f70b961eda234c0cb06ee066c223c2bb20c110ae065819b05760ddc21590610f3110ae0cd8613019621e428084f3031e19241f9c0a9209240c42ad819b01960aec73c43cd8ab6093a0cdc19b0e9d07f614b839b202d066e0658879006e066c0f881ef017e14540fe8467035a111c3c687811b42183c3948a4f201107f63098879035a1e1a0cdc879017e032c328803703e207bc0cd887909d6184c0fe81a709ce1eac3cc87c1052e0e6c2b68f9d0a7e183c286419b819600dc0f881ef003600841d1819b01960e8c01b81f103de0ddc00d81890dea05946e043c9873e3a4a103c4d70eed07c60658ee50046006c009802103d507be1d082af1f3103de79a82591e15))) (q (q (ReplayFast.packedGroup 6 0x1aac360848b028a06c40d388430bc21f1219cc4bd098e21820c8c15502b607c207fc30d032203fc4779011026e10d4244848f0f66010c37588971042175419c448f91de04c41e083c70786120435d86c121721ebc47781372022010c37588890b962072244c8ef026e04c480883c1078e0f0c44787bb0902010c37586bb1152209436084db0b96122221ac5e3111e130443040ff81fe12dc2478493217a16142dd88a481ff0f041e383c301fe04c409d8137086a1f1445288930dc61bac2408641104e1aec45986c10b9642e221ac0ff026e04ec09883c1078e174c21a84810d761b0427d813d0a6e157631c88168a6f04f409b813b02620f0c2d481450d9614d637185b4886b223c3d986e30dd6190441088970673172c19c40ff878e0f0c21a888f11261ecc42d84d509f6061407f8383028a1fac24586c7207d10d629a88a510c21eec29b80a3013210d424e883c8a6f0f041e38b45030a205c1c185c10fde11fc7e98736886b0f041e2808901460264054825f0fde17442a38805086a20fc4894535910a13541e383c309f62d140c283830a6a1b0c245814501fe18e43cd453587820f1c35e871308fe1704406903f0fa913ee04480a910ae1f9c1e083c50a6d127612f85e083230c3424e855d110a14d42f183c1078e3e7c4778129026213ec24081910d7515762ae830d0a6a178c24e83c1078a224c42d8f9f11de04a404484fb03221aac217845b0c2222420c8c4dd02de0f1c1e183c50d821a0c0c8848a8abb0c3429a855d0bc712e425d885a8abb0c3429a849d0aba1aec44283c1078e23bc0988481035220da2aec535093a13740b783c707860f143608683091615747cf86488abb157447786488abb13ec0c88129110906461e083c3032114d624e84dd02de0f041e383c3078a229444788611f3e23bc09484c109f604c424086bb0d821a0c24581919b7206440348d1e893b13740b783c1078e0f142e9849d0b0a2d1424c84b701121a0c2ae86ab0e2205140a585350c8e06a43f785e310c1191e1e083c50fb6178c41645358792206c81f87d6893b177c2e984dd02de0f041e383c50b7642f432386830aba0de435d871102961ac4240849d026220340c28613011202a429a46b19026216c1b6882107960b0415d88ff0c2f43942f545bb911e127440b430d899e185c82480ab0b0a062c7cf8325210e0d0419f81370a2e21dc09886b10d960c3228bc18b067e1b8c0ca85bb02ae145c12f46e381a21b8a375cc430a061b8e06680248d970f1c3d984870f350c3626a813107820f1c1e187c511260c3425c848111661aec2ea83390d82172c2458ecf104d1ac626a86470c9306a4421464782de06a432346178c2e192232fc6390e751926437888508a218e44084647906e1274404463d875a07d40ca46398986162a24ec5d307820f1c1e284c30b82127230bc60f0bdf21dc2f788328beb097c80645ef83621d32281c0d1047d0ce626a83c7078642e428186250672251203ec3a300f9178e2a384348a2f12ac27e4129870e1344094818d00960f8428b86f68bc30e8c03e86e68bbb12e41e083c707d204c4240901d09c5010e8068f9f11de010c32045a387820f1c1e285a28a070f1c1e185028b4713040cdc42f033612022aec3c7078615722c5c3c1078e04942b9c5c11fa9140e2818e9e8ac70c3c33243df8df20f7a2aec5030d86122a29bd03f0a8e1c6435884348a6b174c1e083c7078a131c34186ab0e2210d481f853f0fe5145629f88ca893b3e8c24e450786ea3f6a282c8cb0bd6131c462430385aa0c0a281c3c5078e1912280c5a30e3e27a227ec1f10cbe021a27dc13703e113d61b190d489e70e1c37144e78222089c04344b38706062a258c2cd163905e61a48f8a802300440bc430d80220c32021c011008511160088444889b00442ee4065802201920f8c01103e10ab600882ac8027004400943bb8022162a1a9c0110ae500f6008803c82bb00440ae425f8022158a0fbc0110a6d07d600885348387004428a41c18022141a0dfc0110a0106f600884fa833b004427941638022139a012c025002300440df81bd005d03fe0c28187067e01f624f819880330e6c7bb4011803201f415f87e5002216cc03e4011802203fc0df81bd1d7e071c00c807d05820ae414188311002203c1b1838d03823c1c088820d07721a2c38981631106232c81f877901ba21520b1cf9f02c503fe00881f50032030403e82b90a0613f407f86410b0e070c0ce81f31e8d07d600881bf037a437c0088019037a042c73e81f31d11070e0df81bd1d7e39f40ce8eec81ff0d4c07f41c183823c1c0fa8e448383083c0fb8e1880230044306807c82c7006403e82c10a0a20c207fc01900fa0b044184011803201f416088310022006428280ab04be220c2a3885480230eec03e85b70b5a11342828019021614ec03e82bf057213d400883e30896070c0d481630f1e03fc3d381c082c73dc40cb833f02c606121ddc01900fa0afc29d85b707762d1c0e1825f035206bc3bc844d021612c43e185470f5112c624f818702c616d21ddc019037e06f40888df084bf006403e82bf0fc9070e45187ed0a8e217a0cec01900fa0ae42f040dd86fe110a03ec5030032067415d84f5077a0eec30780dd0aba113408b811100fa097c7c4407d89ea140c2ae81bf0962070c03e444d837e) (ReplayFast.packedGroup 6 0x1d6e0e380e88eb3115427145f789ae043c2fb475788b627e23aac45508ba25023a9c37920751d461cd85d520ed1d3e1bb82bb1fad1be6552903f1451153e2a78ce084bb0dcc3a7425b8df20974742825b1d011d3e1b689788e9b14fc2a18a2a8e2b115422d8c508df33cac78282591d191ac653d846114d5166e3588932851f13ac14743c586560f12144c28901ce1c522c7c59b0b1d143628685da85ef1b2437c42f585ee0bd2133c28b04cd141e1cf85068be70d8c2f9400587360012032c37d00c91d2e06080188e930e341c58b268e8f0e341c8890e8d8f1b1c4b0474597fa11545fa4743981e116c5fe47418a7e420a39fc3d707aa16ea39ecbc7207e2b2239dc4d914bd15262a48fc68b9f0d8c2e740ff86ce03fa31bc1bf0c6d1ce66088c09003e2e0239bcb190a7e2c6a39ac95d120a15b44b0428995a60a241518b388e6715b460746d398222ff43698ad28e2b0aac3a2829f156907667ad8f6107f23d4a0c6c1d9009201140c645b79d6e1c5480141fb8b6e07ea398c97308b62552397c49f200d1cb683381d68d970d4409784ea8b03403c36585808e4311745c9421184a21c7c2ad41fb83f62c9410887208b3313b442445939fda163c7af85931ec5163e2c785991ec11c860fc8e148e3f094428c824a851f009414780868967088c259471586da0dac4ed462d85da18b436f470d88ce303a37fc6ff14bd1c2e22e89ea8e1312fc25c89f28dff030c59a450d8a1a119c61e46f992ba116c4a546cb844a0942339c5d9044219ca0fdce2b1df607ec78845b78b6e25ea2d6c5ad19a11b26233845d18b50bd600082f4889f3104039844f1e910e5e1c8839b072d14be2978162851f027c14746c788ba317a361cc0517fe04945bf46bb8696373427546b188ba2ff2355c4b9097629d2354c5c114e91a6e0d188c68d2f11547e3462783522372310c1a714bd12ce04f8087094612ca299c4d7040e118429945a3852215b484d82068abf08d4307865e89e304ac37b84f10abd15267e282068537183c11a428f815e009211acc8b0b46184c4ac8235051e0aa414d8b0e851f168c11a895906ee15241478b690a160aa465545498c42168c11a89590a92069c0d689848c43321c2d18ee512b2168c31081a70c4d18862d182350a930a0c2a445a3846a25641528c0a83eb0eb411083830bfe03b431e81f504be377c7b840ed82a604dc0764235846a322a2aec2cd204508d66438959035a27d434b865f076625640d3823506f2157486c850b097a2a647728467095e28922aec65f076608d41bc850b0cbe0ecc11a863906f225641d08ee508e618842d18ea70aba054234bc6090cbd025631e84a9026e025232fcc870cbe302a2ffc3830bfd197e0d889588c432d147db8584846b302c11a8c868c3b3ff436744fb8ada006211ac959035a27d44ac81a709f608d216fc61d05bd08d64ac8649146a28945468371043a18847d284510112291409287190cd6071c11a464986f2274483044fb92b213ec313ca350ca229dc3048a9d03fa184c54c41fd88ba14fc0fe44fb8ca2189c304861309f62d346368c6118e22e54323c2071f1e0492313c619168a04f424ec09f093913ee1ac8b59191232341cd84fa8bc7189c2f145bb8b76178a31cc4cf1f4a421c37380a1026e097c31e463193920ca44dc42438482090c1ae4621946a29dc3698a248c3b13e427f857e8c3304ec05783e88bdf130c841407d80fa18722f3c07d0d51178e03e86c88bbb01f434d45bb80fa18822d0c07d0c31124e2b6832f8a7e117c14b86db0b420ccc1978f7285cb1c4c2e990830bce124c17242b385661a5a2dac1f51f4d168e22e8c568b17117421b455d95f6071c5d045379b22098228bc2d50c6113ee26b906c891f30dc0f3806b0dc912263498f7909e910d60498912878f0abc6ed43c58cf619bc1c5828d03ba366203ec07d10ee06b43a6807d10ee06bc4198435091e12242e9807d10ee12fc0b683c7078a184c27d887d0a2e1a04394871b0d2614dc223c377088d14de3fe87770fa5145e43b84d509ae227a27dc3a3056a17444ca80d503d6055c1a18eba891301f443b81af034612fc0b683c7078a1e8c3e684890baa135c7cd86810e461c6c3bb87971dca183c3c886930f89123e03e8877035e182441944898f46184c3df44358c1e2212217cdf112f60afc38040b1814202c401243c383e23e7a1e0c3250156133c84381370a2d0ce610e8018861b0e0c814407d80fa21c207fd03f050e427203ec77b10ee0c3442b830d01fe1d3403e845d11de04c47cf80890b4606c4307883680fb17bc43b83c300fa1d3419c885709aa0fa404483c1078a10ba1e1c07d06720f041e28131027a122421a83c3011221dc26a848f10b610be22e842f0d5a1b5c271448f90ee135419c83c1078e120435e86d70b16138c22e880c891321dc09e848902620ce42478751036220da247c4d507820f1c24086bd0dae162c271845d0e750f0e09e807d086a0f0c244c85b0c72203221ac13d0cbe1d421e1c13d0786157444743c38dea127c22e83c3034e13542ee87b287870e8c6a8407d87820f1c1e1875b10d2229422e84d5097610d409888930902168c35d8089011e1b043fc848b070605140d881a70316210c03e87c4886b229421a83e90362210a21ac8a50976135422e83c1078e0f0c1e28089085e)) (q (ReplayFast.packedGroup 6 0x324c2b683110cca1bec709853b1fea08342cf4493854210843448b5b19260c46150831117b910d6301841f16b6160c2698c4301820a8410e84fb192510861dc8fcb07222dca20fca850f560f0e1c3844318b20ecc20c8018831b0e1c268904b03190d9639685b8861f0d2413ec35105b209f2185c7a502d50a3e1d4903684ff0ac411081ee8323160c62184d30e95006662c81910be2006430a42798562088433c415d81521b8c29a8157051d04a609d81868067071c7654019981a06446478019025217c40198a8520621eaa094c019206204a43d589f7065a09e468a815d174509e61b284c902da175451b87b5148e0c0c54b8131151e368426d84790e4619343228181083e109431f4129854e40c41c8812913ee0d941dc86891ed22a1413c8bdd16b619ec3378f690ada1ddc0ee830f09a6099419d80c1062605140cb42798b06134c3bb8b5a82530a9c1c885d502de137c0d089ab0ada2b8439187270e561af433886910f5e0ee41998d4104c607744e5830305aa281c09889ff1ab6130423c83e10c8a04a4212841d0842399479c81151e1904a613f8004817f0e443704019991e0e4400c82a7025202fc6c68279077234542eb81eb144e150c00d80710616291a13ccd8d0d121a2c7b482791d2a0e166438bdd0b9640b213ccfa90c9a07ac51389870a86024c264834f03021df452340bf854e3e7c477841b026e0f0c0448131017e405413c838502ae17421c2ca272166291a094c1290f550c2e1c082d50eca341c6fa8d1082530a9c00c83911f3e106c04480bf202a04a427a830b077104a63458fa915fa04a45d14279959e09e434c84f484f32b3c5be81298a860d3a05fc8ef026e3f9c1e14019803210d41c88f9f11de106c8088137011202fc375901509263a541c2836104f102fe51b8a27148e0d8c2a1801b0d322b9200cc2c3054e063c26f81a1025236344d5801d017e15b431f821d0cce114c4f280188253063c16188ef083604a409b83c31dae01dc153830700a21c0c3774435894e2d6c6c689f717ba2bf42b682950869129e28985831886134c06084a716b5144e6c68a37144e261c2a180930cce136c54b4435843a158c2a18434894f0a542b68019043a2bf213cc2790d123da42fc8c8689272b3c59683630a863a5433343859582124c590430b86c22b020c8c1911819073e1c28221049a3e1c1d785d91a86073c2898521094e384a0c8c7a903220c2c36d8c8e8f730cb410a46db8a7e3242185c30b192519e60f586788617323c185842d0db62a123d7c38f0342006c4dd430b8db60a9c3d78367098e0c2c4698d1516811ed61958a528f5f0a9c5b88aa1071a19048068d31018205143da8bf1078a1a243d746db871e063c1538c9106ce131c5a081a10db6405424c90a48db70d9c15389f70e0a127c1d585670db6115c18347b7898e2d023d7cfcb00360d945da8499141d0eae1d58600861734c454241918f5218546478191085a2a143d48fab071e0c2c3d78b15159e0d9c2639083054e0cac7c247af871e0d8c3d7868b1a2a13d23dac32b17e11ece03b802486170e3c3d48fab0342324426390830e3a1a4400d8ba30f6227da0c8c19111a61ea47d5830b15662dc45968363098e420c38e8691065609e2185c1910f523eac1858c9115fa0a541b384c721061c743488fcb0e3219ac821808901260cac5be8b4513950c2e14a83610616131c841871d0d2241d47e5430b86c20a544698b1517e2087419382790d163ea40e38ff4832334c43d48fab032205f4264801d0342024c51b8aa10616244a0c8c7a91f56158416182a71e2a0cb40c884c721061c6433587b3054e2bf478a86a1041a3cb23d9c9ab16421ec609e837f093509e627a83b9052a2aca0c8ca0f176a2d140c882788f5f1c4c47f8c90806717441d680d502a6055c01947ad950a1eae0d089f68f53180c64947a788ae35c23d2c139027e00920ddcad90126275a0dcc1b9037619fa280c56d052e14023d1c0c318711e867c787768f3f0dcc291479d8bf23dac7c1479b9b3a107c49f47978a8e1e5c81f42e781d20b9c24347998a8e40fc0498797998e1c623cac28302451e4e2b685228927150c1b1866687df131c29f849301d620aa13dc27b07dd14a60f8818a85033334140427ba1fa14a41f5827a8f170e6c3c54791898e1d023c7c92508ce2f5a3c6cffd069d1e2e2b68b308f13089c0124787850a39ba3bcc711109e1c5a327c64b0c9e1de43414289851223a23c2c4e1076234bc320476f8ede1b5a3c1d01320d50be612082f88f030ac42ec83af1a8608841be834713be033c00881bf0b8615da3b6c2270ec919e61d6876c82bb0b541d481770cf2088c1be815c8eff0d441a182fc8efb04c4181476f8e261dba3bdc3610532071c7fa833b05d91de635f827e8e7f2f7c10388fc824f049c39f47759816138c36a8f6906b51dc66e286d4869f0a741a7415d9fb20574749476f95f640fc645476d81aa3b7c2e847698bf227121adc5f9177d070e26a8c8c80cb070c1ad806480670ac407b81bf070a3e5c0194767838e422a3b2c3a71fb5156e1c180a905623e1c2ad8383044202a438f40ef857205d41c182210152070c077871f1ffe06123b1c0cf01a600923b0c45b086d19b62a1845b086619b4821468787261a1a3aec45309c51a1e0ee90b0886712ec35986870865) (ReplayFast.packedGroup 6 0x2ff460885f908f21c8c3948f9b0e261acc465841d09c519a61a989d48ac707cc2b186690cea06b44b04675835a157c26a8613097e257410385db8e521acc2ed84e28cd307cc2b185e7835a24ca2b1c5e70cc627f4331861307ca183c2af88c70ac61ca435984b50ccf135486084e28cc7161404f863b893e17b61728e6c8b7716ec27145e7866a27522ddc6d50dae3da438985f90e7a2ef2268c6d31265128e1cd89fb13f226642b6854106e22cc401a433d840e27e2186c8cd119e00d445c41f389a22c7c268833d03e6181c0d785bb172626dc5d28ba10086057422d84d5174e10dc55f41f3867a13442dd81f3035e2e4c5d489b7071a057455f8ba5050e167a0f9c5bb09a20cf40d7860d071a26dc5c98ba706ce057455f8287043a03fc81f80e90e2219bc2f381f31af2310a0aec30d0e0a17fc09b84a302b9179e5d48ba1076a2dea2ddc33d078213440d789b68b3f135c2b6854320c5154e0568553219a1a52268c4d1067a0d4c0d789a88aff1d5c4f5452789ae27f2268c33d09a2181c320900d019a097c6a0900d0c82033412f80791a620f6c1d984ff858625ea268c33d09fe13442bf90310a4d15fe30684d107ca06bc26b90310ab2158c18089f90e521acc82389ea89a3106c26885268ac7081c5ef85f9141113460d7838109a2106c4cc83630ac513fe19e81af06a627f427f83e506ce0d4c2b14575865627222b1c9f5076a271229ec76913e91046056837d0aa60afc2084527835e27f227cc0cd01a21e9417f84f9055a041428ec15302d513fe4fd83538b0a2d14051809906a513e62378f90896b119c4fc447b8b9617e4362876a884306c446343b5851a0e3e19580be867b06c419e8916848f40340a9864109c217640bb84cf048e021425a847b09f213fc303857e867b015419acb450b0a127c69a834902e10c666e4903e80ab06c402a40af934617e44c8409f827a2d142ba80af013e127c12f8197203605aa179c9690bf224a2176c1ad13f50b962288edd16890b8e8098740859f11bc05685530de61a52037d087064a110c09b83411bea01ba131c4df0296172c18c40bd8242046423780bc8433132c2e983690126086481f87110e3619fc31582e2845711bc055811e84370b341c9833c8433151c0498f7d207d077e23790ac83a73b0472e8eb912f5045e2f68236803304942e0813305e500265d183111922045c14180190576002482482b516b627dc57e815586d6087434981c70a823ee208bc0190582323a029c15520b500666068ba30cca0cb408b82b100a600640e98391071a234c6988b7283a70d84141821505060ee434483110c2a0ac48068641018205146988b65078a2f9a08bc05300320024141811703a607ac80a41d3885a0d840e98afd0a8208644fb83250262086c0ef83b884371a2c7d486750ef50866216848903bf07ac82b41d399620e4410a8c9e822f006416140538012014c32887ac80a70064004828300a60d8419b8335076a0e3c5138a9f0b3e150411b86690cd619dc38c82ed0d2604c4192898680a70cb4029406f804a033c7d340538506085408b8b070012133c141836107721a2c33a8fa9003201bc2a08052822f0a0c10a801900de007424489fe80df1ee464f40538156061c098877a80332e8c60682bf15fa0c4464880190c0e0c4415f9001031e0ae4004846f0b12106414180e7065a071c21086890d161a343378fa90cc6045c1c6821d0f0e08dc044853b0a4e324c23586b50c76014c0378bdc80a708740e381dd0ea2098410c817300a5045e14182b906220afc800832d08421a2c389812516c901be2c18c43020e2d1a00ccc0d0622324415f8afd065a181c85a82830ba60ae418882bf2002108434686630d163ea4344866f001211bc2c4841901ce071c00c821d0f0e0b94044853b0a7a15142938117150a05bc037907f059e11ac35c85e6822f077c131851d0435006615c8b5a8013002400c82bb15f900662b180188013158c2dd8311045615847d58019056a074c0048bb5172e2c845d98bb706e21e2c81f4009862208ac7d58561038e002408b41d383a63fcc82f8e5d1d723d9472482031e11158e15f8afd17460a0c15f82c1057216ec62c83690622158c19684210d161c4c188903f192119961888c908c7f38f472383f91c6d158e56c81c715b2158c600412f868204ba2ddc6090c7d07fe2dd81ff0402085c70c41ff9e0e07fc7224117822e1994105820d1c891996717820f1e89045e76a8ee7042e383a004c10b022e002231fc607003116ee7a28e2f04063bfa2cfc1c7144d158e59b8c27043a03a229aca27038e291a289c1070c8113ee27d82a7051a2dba27dcb37052230920a3c0f5028d0c4630683108823093c12881cd0696088c12f8199032a12a406887a50d950c461888559082112860d08a368823183c00c435384be128424f8199032e0d2406886e306a604ba03ec41100f9134616a8c430a060334266c7a505f913267ba86868623183418840c7819e3a92062c0c7018a16ea253c5651cba0462188c60f0621124e161811e886b0dbc5c84033853a00ca1c2c3851925107e0ee8b5a87872dcc0ee8bf2870b15b45ad4311981a323c57e82a1078636343018311083e01d426981eb20ae324c1c2872b0d2234541dc43118c060f0c21a8d8d092642245ad83b30032133424982a1043a))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc0d484d9034e05bc6178adf180e30742e987b1207e2f2461187110e360e540a584790caa1b0435986e1047a064c2d4848d0d2e087c2928d4e81a7033c36280d3055a40bc01244a38352068c4ea84278ac6128c1ba84d902de063c170813d0c2611441f480890d3641143d882df0cce0c1c0a08399084e17540118bdf0ef6329458486e118c9109e04484271952329c30e8b0a884f02242b08427043a1c7c2e9861d047a31e238fccb518f60a2c2308543022b0f4c78f81151ea1109e38f8af716321a5c21387a68d37128c0c781608947184c170869b208a0b7c2b181a3094627f22b1c41b0ac51dee0a5847a8ac7183c0d485628edf276c01a89d88edb11844f04757939a00d45ef47378daa1b5c7b487130e6e40fc5288a770bf229fa39bca57155217e454d4161827a0fa42288fc9001e04763d8811d02c11c7e39b8af6870330b401a8c2e86070e042eb871f0605143e201850f13f11c7e16a8df50f4a05ee0bd876c8e2b3b7c1a1871489cf17440ab815300ea12ac0f580d5075a01e412f84e70e591c5638a8ede8e17059c8064357835a1c2a13ec5d9075e350c1be82b1015a09f41ab867284fb0df411082b1015a033c2e182510e3e09f4012474b88ce257a067c227019e105404e808684fb034c13e41c389ae070a3a0c19503323fe45a3472f968e011c397473d875a3b7c0ca472d8f123aea38ac35105f91bee13a8cd08b870ac4110837d0b851be664b846712c11bce26a8467021e3682171c45b05c51bae54880351445199e33386130cce111c0108a830346069c4ac86eb093227d2375ca8303460e640b783750c1e1bac5878cad1412174c228813d168a31b404486e08dd72a0c0d1860f13ea11445a280890dd6116c2c284b709b21dbc27146eb95de187463746e1843a08f236dc4d721550dbe0b684bb043a024c1b786d30df22a9438d85d30c561bc411e46d38822187455446cb8cd610d211ed03f06e2151c11e469b834e1a6a362c121023e01dc15646bb93222f7c12189c089930e6c26486228a672a94554853315251526230898d1306135c2a446b9a1c6238a352c8e5035a262a34cc981035a237234ac0790f651a363468a8a8c3b0874145861d00691a362b68a86847b1c4438c867f0cd60b2c69e823c8cf3087414290508c33186452f455388de154a33ac4bd097e262a333c021150606a460544af81ba12ba30cc1af1301182e22d8a728bef12f425c8a928ac7068c4ea44af88a222da252c54106e21e4a19cc56d0671111e16f8b1e80570f5c015848085bf00842b182df093228c40d189a885bf28c40d189a9088e182425286131462136425784bd08a21ec418385f705be182c55a90bf16a1182e25e84610486138c3b88aaa85bf2ddc5aa871505bd17de558824316d5158e51881a7120912be25284470c122de451d81a3034e26bc4868451027a0fa430984990f622d4c0448b75156e2db4597854308b617e42198728894b183c223ca3103522cd203fc07f0bc5090e25e803508c2404a0f9c585094a04f40ba8375073e0b541e582431ca901f64c782a1135900860f9802100fa2c7c1a983e5166a0e8c30486130c1e3d9c15d89a916b22d745578b2916be425c5b042df89aa2ae42578b788323043c2fc407d83e6008458f807d166a157c304860f0c260f940c881ad1216243448788fd120617e47c785148323198c4d4407d920a06b422889a880431a3403e8021175102f65618b99207e2ee2010c5f70042111c03e8675174a2afc2b682070516087439381910ce21a945bd4015802a002c03b80d10179008603e89170cf201f40f980210ac62e041bb8d31201a054c1d885d902ee1e1416f835c8ac7008430585f6825705dc2ff838301da160c75a86bb030a0d74668812b0c0e3a8a010c07d175207cc03e86751702183c11a80210ac62e9410387290d66199a010c67903e601f433a8b810ca2157c30790bd1752158c26a8021174912ce30c84b304be1b9233cc07d0cf2245a346c07d03e618245c046798bee01f433a8679035a26da33cc2c509f119d630985f780fa07cc5c0456388ce2e9227fc02f1cba25ea27cc3a3092108fe033823e80fb01f427c860909fe403432080cd1a82097a27fd00d0c82033412f807907ca0f6c30384fe89f301f430484f88a1f266428789fa89f301f40f984e1076234e42f389d4880706b425a40c9835a27ca03ec1f30ac60f9406484030cd205141d18f6705760b0414183530c1e27f48608c8d17c60e4c26a816d192e2c0c4438c99190a15041b7821d03ba174c34984790e221c6438d8b310d0219bc360867f0cd615a413085a905a21a8421a904300fe015c018807c88070e6c26b8669028a0e8c7b382c107ca0aec1a9860f080617ec27c87250e4e1894338876b0b3e17da334c3a31ece1b9406680d102160c2a2cfcc810d4a2be2201c35307463d9c15d860f05820f942cf85cb138a2b2c5ef840317c117de5f489c7159a100c5f5459f8c1e0e8c7b382c105760d4c27cc4a319122bec2018c8a81930324609441d840e17e45e244118516167a064c0c907ca0d4c4ea84bf177e302c60785cb0ada17dc0cbc46117e903266098c0b0cd2314c1f2860d0192104420e40c9977e3024608841d0b9617e423787230e4a1c4c31288cb0ed614ec0a284f9032e065439787010191107625f8bbf1812) (q (ReplayFast.packedGroup 6 0xcf603e860f0c2627f419e87230e260d6c500899b006a280a1adc9fd067a1c9c33887230e2600841ad8c43018204944d0826714250d6e29e87230e2604944fd42ad935201f627385d101aa0ad40ab8153055a046202dc05b00fa00841ad81af181206bc099838198221394605435b93aa01f402d8021135227cc4cc838d050e1ee44fd42c9850e427a08ac7230e561c4c3488125022a27340bcc3270b9d01f602d807d035e180c0bc421b89aa302a0bcc2c908de154410d85830a0605e210dc2c900422cd410d8ad302da2efc60587511b51086e60e8bc900762b7c10e813306d605b40ef8329038e354c10d42c998a60b2462180c1166a304c1cd87330bfa1c9c3388ad304ce303a164c02118262cd4629816d05921c8c39387290c9a19c4359835b1dd602241c080c115a61d441338bc487031d74249435b95aa1d445e042c998a610743bb8c8880fb180c03e411d89aa27d203ec05b00fa160c621850301820474237855102f32d1c156814185b60a3a08ec9fd00fe1c9c33889a913f2099c4cc407d80b618344ea802106c229a44fe807d00fe1cac348832d077101fe19e89a880fb0a3403e405b8076139c21685d101aa07ac0a2815702a60ab408d811908a611bc141805b035e01fc5c18c1d182a2f041668329062d01fe0e1877500fd035e2fc8c0a80ff00ec5c48bc915be0b340998369038e0ca43168fc680b7070c01d84e313aa1b5436f8f690d2202bc1b1805b07220ee43b4863080b728544e789bd0716006a01dc03b096e1614384403b80fe0b8401d80d700420d4c273842d00ea174406a81eb0386127c0ab815300b6033c15687a502360464229846f0506138c36a86d70db21b7c7b48fa90e2618a4348811d02822b4c1c081790bf22f1c01a8bc482f3308401a8c1e828306bc75b80af0eae0e2c19583b8823b384c17f853b038a04740d780af06c63fd419b83b90aea1da419589ce823b0474093c35b1815047661683dd17f5016e01d80d705c2008402d83ad0ba2035415c815302ae07ac08e813f0e5904761d685d101aa0ae40f5871480b700ec06b82e10042016c216807f0c29016e2e8815700ea127c0f580d5085a384c306805b1f623f740f68178815f02bc4ce4115934206bc56e40d78592181c093803b01ae2d14228841b00fe15841838141023a045453e8a7b14ee0d5e26a8242822b022422a8115207e151c219871a822b2a945338a930a860a8408a411d9da60472164c2c901ae1ec4228841b024e0c1c86c87370607138c22a8a728593035c3d88451024e28b450d8a23143e135c1838a250ee21a5a08eca1d1456287c1718a2881b32a9422d8a7c81af049c03f8618807700ec06b800f88a22d147e4800f027a047206bc451168a161424f82e100420eb47d940c994ba06c446d403b80fe0b8445b80210076190430383bb027e0b2437d82ff007e25ea01dc07f05c222dc01083ad07ca0c0c213834d0cbe06441b784530bf2172c39187250e2618941ab80c90ed605140ca8199072a035c254849f0956153446080d90f4a18f40b58fd100761122064c0c9126a06bc464435786ae166c4af81af2176141446285471171109e1a6865f0116064420182de86071834170807f116e0084181834d0cbe14340c8c4d503220dba207c1b10b350e560cc872f0e810dbe70481af036222fa1a6c34d11a206bc49e434d835a06c44ee42df8e9625c203fc37505c20d3403f83a300423d9c822850b0a2e1824045863b0b09022e2ef823501160b7c4fc81ad12b90b7e2ef8235006a1c4438d8f690d66135427184030df2087e2fc89268117135410f87290d66138c20188f908ce23ca03fc34d0bbe049c1708395208a0b7c33384d500fe04f422883e90f62184c0448609084e0c1c39b861d0c6a138a03fc2e1072a411433382df069a0dd409386090c2601fc16a808b150e00d438c866b0d42071417d408b89aa049c207407f872a184c30482e1208a199c26a82df069a177c2e98375024e109c1b8821d01161ef44c48aa7152229540b6839b0bf2132423c836f0e461c9c39485710ade1a04389861f0ce2232c16986790a8a01fa045c21d06e213542e980350c3a1c4438c871b1ed219bc33587770d4226343e48a59152a07240b6843501160e4c34384790cfe15ac2b4868105a6178a213c4d5081f28a4516840d80460c1a1cac161024e1a621a6c34d0b0a127c1ca83530bd90e561a6813d07d20224228841b024e0b845158a7d072a41143d882df0c26295c55283930c121b4a1cac161069b0b841a68021208a183c4fd81ad12bd0d36304812705c20d34822860f0c260b7c2998306869b183c352421f815e06b44794127872a06a426c818f084e12bc246812715aa2ffc81f871b060e1acc3ac4127891a109c0c78395095e087c0d484d9024e0c1c1218607180613643a18436824f12342138b450112063c1ca84af043e06a417087d915a21ec45648ad700ae181c56d4057829611e42e984d902de116c29f84e308661a9c36a86d70e36103c20686550d821ab447f85e51f061dac24587a708620cc42de834d0b9a015c093448d872a158c0d48c10884f06a40d189d5072b182410fc4a3031e109c25785630352087c3d8839515aa2ffc60d8bc1063230521cac4a30ac6109c10f87b10352302c3bd8bbe847b069c499421f968a022409e818f095e) (ReplayFast.packedGroup 6 0x1b8a094c05b02522be40b6807500420f040f58be516c63184193822901fe32720f5c16d00ea00841e082dd03d62f641438361064e02bc65480ff18d107ae03a816d00423e7c04481eb17b10b761b08b6716560a64057412980b604a457d8075155e05b4565807500420d841da8b028253016c0b68075004204a410c822917b60a1c84f8c8a845301d40b680211f3e02240f58bda843301d45ac412982da01d401083c108f204a4143821d043208a45e98be105ce03fa114c28706c202bc84f8c98843301d4010836102da0f047cf808903d608643068bde843319b45e941eb843a0a1c1b083270b9e1a2c7d48d890ded04a60b6807500420f04094860d16c22d24594831916bd05b62c185030752127c81b834105b614a2094cb5d06c20a845b080af165101d603a85d101aa127c255815702a607c427e81290049058e1508964823b00ec5d44115871a0e444d8408b8a220c8202dc08b00b6045402d89f280fb183c4af405b80b6022c03e81ad035e1824499407d80b6022c03e405b8116016c4f98115835a255a02dc08b022a06b402d8301023a256426a860f0c260bdc1338190823b06bc0d6803b069a23b4488893109ae3dbc32686d70b36138a08ac1c3022a016c4ea811d0c1e184c2bf8228823b00ec4db41158842022e0458115023a06bc3048c08823b27cc08ac08b00b604540d7811d0c12302a08ec42d004219040608d31023a18245698b35177e3dbc1c9864b0cde19e208ec609004204cc23c84870c06301208ac08b085a016c180811d1a62045430489d4822b008408a8999138a26a419380ff0c0627ea08ac0210766269c4cb89c3022a0a1c347909f0d6627c4302857f09c5022e0458c7d02c606bc045805b0602321462a8c0902da07ac0108af916ae0e6c10e82190c1e320a0f5c4d509ce03540f582b50242114c27186d5055b3da42fc8bd882c7022c4f940af864e02fa045c05b0602022c0d780af02c60b7415642df96da2c441cd8613082232b216ecc5715f6183c3298c8a855b00ec5d04163838611e40b18133090e0ab416f82dd08b6183c3098c9485bb04cc23c848705b90b7e2ea813308f2121c0b684e30daa1b5c341864d0d7a3bac240842305bb183c62e42ad82c604cc23c84870c1e32620b1c1c30076008427385d101aa07ac15a81450242114c0b1847b16f5058e01d8ac7173a10dc3078bba815f302c057803b170204cc2ea847909aa05b40b18bfd15a6193c7b7416389c61b5c5fe8ad30c9a3dba057c4d50076301c56f8b891ede193436b869717f5022e02d8301007626dc04580af02c60b7429382ad13f90b760ac8503074615fc1608fd720320d0421542ad89c61b547b4861300fd058e02d8301011627d429389fd0ed21ca435984e30c2615fa057c52709ce174406a81eb056a05140908453015e007c3078a0a815f007c057847b0c1e2732057c60f142d022e02d8301011602bc62180c10b06134c0ac89fd1332058c4f5845513c1058e27186d50cde26a41cd821d13aa0a1c29b40af811600ec4db89fd133202bc3448f690a7902be1b489d5135202bc4e2411586d2269c4e989c3015f0a1c1938fca811700ec02d89b709ce03540f589f50a4e0c0404582b90242114c27186d51ed21da44fe408b8a4e0c042bf84e30daa1b7c7b48691015e1da44e789dd142a0c9c1c584f480b71c2402d8115035a06bc04581630c1224d20b1c05b022a06b404581af007618240b141918076245a0b1c95908f2244409984870c0624ea045c115035a016c4ab808b022a016c0b1861303210a6e243895e832306bc0d6803b122224ec099848708f2197a0b1c1af035a1844499408b822a06b402d895700b604540b1803b035a06bc499819108a6256423c83a305be022c0ac83950a76232c38b86bf122e17042624191835a256401d81ad09aa138c36b87130322099e00f895e8323247c48e869311d5058e02d81150c1e06bc2f3411593e6045402d807d8c0e180c304823509aa00ec0f2819100fa007a08ac9f3022a184c0b14229803e27ea0b1c11500b60a6c08a805b09aa01f427186d70e26183c287830c822b016c32f803b00b607941a684d708f2058c08a85831886056424f84ab0c1a064400f81250b82121c229871702621afc23f83d10892020484980b483cb22f40d889b28323276c0d888ce822b06441b785f90b961c8c39287130c4a1dac0a281e50042049430689af022a276a0f2c45300760eb41ca853b0aa216dc2f582ed119d058e1a684d700fa138c0c886d50dae160c621815907523da4389849f03ca058c03f41e5861a06c43b7899282c70b74190831f0dba07941a082290aaa058a03ec403118d016e02d860900b60ab43078613067a01f464281c306b2310c0608c810eee1c9c338826715f10d6664281c307ba320203ec33d00fa0084099841d0b06127c205839b03860eec23c83590bfa1c8c389812519150eee09984870776109e3bb8c94883b04cc20581c302da1074644813308f2121c64a441d8eee1c8c389812519162c043578be088173264243847919190f763bb87270ce2167c5ec43bb82661c8c394864d0d7a3e6c3598eeb0902102c271808907a2114c224433d80fa2d5c307807d004204cc5af84e516b10ab602d807d00420ab419e86411a62183c06089f3133227ec09287110cde27141adc3930cf1))) (q (q (ReplayFast.packedGroup 6 0x46e0948901004e00ec6088b810236065c607411b804e3024015873b003d00d6608801f1811009e094844306860d7c19281370262421c48080ab006a11bc08d87630056087c01381a900562a02013c1a9143205342e08125065a009a0a6c1a90299087e0d4802b151100d60d4802b144204a40158901035217dc221835f064a04c401d821f006a2a0438b86bf148617041148495090508a6015830704862a1a10fc1a91511046e0a787b3023508663468a30806b00ec01a41eb80762a2401ac0350bd21bac2e08a48839729245268207088d06460158a5e831b00ac5394179805628820b9c03b157d05b619683d882c716942988306829b00ec52141499fce0e9c0298024825300ac094812f83521862094c9d503461862076c1ad035e244205ccf6900fe27f2057c2a3067101d6194831480b70d84057402b81da016c0158075008600e405c8d31217a18243038129025e2f64604836d07160c9c0a481b111e905262a38b410362058a097c94d03622ffa094c9670362306a076c0b900762e7a03ac0b900b600ac01c900d02a60ec42708dcd1a62190402180750dc607c4010813b07d203b460a8b0516c6318464e8be5064e03fa076c4d50252016c01580431a6200e405c8075004240340a986410dc604ec1d884e11b9a07c41f480ed190642f43038c0905c62f7c171832701fe2c22094c05b005600e405c8c5481db016c03a8b57017302e402d802b0072010c30480ed0abe04a409781b109a104be26a8b49155e162c5af412980b600ac07686091a6202e40218021126624144af88f30592249a076c02b00b6182405c80211a62010c0768b591816322c57d82c917b503b602d802b201a054c32086e300f20ec42708dcd03e2182405c80211a62010c26a80ed0252114c09185ad058504a625c84e3003e1b7c5808be118221a440bc40ed89aa016c015900d02a619043718079076213846e681f10c1202e401080391a62010c0768b5f003e115459f40ed89aa2c9c599874916a60c9c00f821508a61e5205cc05b005610b42af84d50072190402186090c0e0bdc6688273017203b400f814881db00ac304803b03622e0205cc2f708e6158426a819112660fb400f8f2911f60a844b8403987820474123402b81da016c05c8039005619240d88c0881db00e40158956817300e402d811d017203b422e8c5481db00e402d811d0056157c01d80b1217a32140768b9f06da024405c81b1025230243098bd90bf21c8c38985eb20d64392094c11d15da2ffc1bc86131d4e1d9a076c02b0072016c01d80b1190502e6015803900b6047401d80b10abe23d44a68967207e1c447b4809105e502c608e80b8807300ac02d8039016203b409781290abd05260d88c10825304a40a486c90362184c2cd41498042135c25c84e3003e1b547b485f917c2160c0ac83a91886127c8298ce4825f04bc02d802b016213cc2af8c4311de04c407680390c1e103c1cb847909ae12e427186d50dae3da435e85f90c4612045e983d30c1a0d52097c05b005602c4279855f188600e426b84b9043e1ca435984e30c1a0bda076c0b1007200ac076805b0abe135c25c8129025e02440d881490c260bdc271801f0daa3da42fc8be08293135c2cd85ba8123160c0ac8091093e04ec8498186825f016c26b803b0e42138c36b86d90e2618a4097837920c2184c753828308e6158405e842902a2147c2d2412f807606c45c386c3207e2aea094c1290eaa252a094c129032103b602d88ef2022059407640b18162016c015855f023a0524324811d00420e04098812e829306c423c811d004204bc098829a825f047484384cf036a0624050833f04be06546e0805d02d504a626b82668163016c01c802b0abe135c23c80b1025223bc098803b031a3e7c08e80210972183c3068289058e1c3427186d70d7a120c37b844102a20ba478841298c1e24ca058c1b1023a00841b083b3210e3e7c050825f11de04dc05884d70972183414480af0bb61cfc11f8320823b421c07681530b6a097a076c3ad0c7a066409b80ed012b12a40974039812a00ac02d855f09aa047401080390d8e052201cc0390251047626a803b0d8e02e408e8149803e326201cc02b007102e61d681770bae23bc8088f9f03ee0e1c05c822706ba183427840958056016c267855f08f200e404a80210252304c64c86e7026b04c424341298c1e304a04ac639182502462c18159012900e60d88960805700ac57c8c7d00b604a4015803902da01d401083c106d202446428135055a1c4209ac39b026a104481f8ca50c26306a09ad0bd17fe319c30980350c2d0246094802b0c1e302201cc07516ad00ae094805b00ea070c1e0802b00422b4c309860f15d62c0457f845b003d00ae094805b00ea00840e183c10056086401c8c8d012204943888f690eee302c3098c888123308416f8c6e8073183c605402b8252016c0b6807500420f040f5821d00562efc1bc83a30c1e0efc1418bd30eb62f82015c479097201d401081c30782039c0be818f04520a1c2fc847b0e461c9c0a681490d7a1c4c3a881b3024a05cc32e888118ba16840e5813507ae02440158038850f304c62f8c990c261d8464b42298972070c1e0860f182617e439486b309c618343a141eb80b605b403a8b290252016c03a8b3506f20e8c0768b6108f605142f086e50276) (ReplayFast.packedGroup 6 0x40c4054849907060614098812f1702006c0b98c191856139460f4173804e40c424c870517022ff422d84d9096e1e0c608401b8036297c097c0b9004e02a41c1818502621264818801b032206a40978173154a2a442728a9882e7009c81880a909320e0c0c28131035204bc0b981a9150606a426a8247151105ce53e8a7509ca29da097c1a91485045629f8327168101c62ec82b1075e06cc6a181cf0ec614ec2ab830f00e23dea05cc9d5003604ba03ac2cd00e9006e013815d13aa009c0ae89f9004e057400d8d3104f200b405c860313f626a43c8871d0d220a540cb89c4817319048068145018234c4013815d04f200b40c889a713860a540cb83c50d11006e013815d13f2009c13c815d022a00b40c880b902e61e4438e8691003505ce013815d13d502e6013815d02e6064425d802702ba149c2bf84e3004e057413c80b90da909ce230801e8323009c32889d5004e19440978419004e19440b981911a6227540138651005a09e44fc89a9052a27cc84f89c4848f131c171409f8932027a121c3530cc500661b58018828f13a40a3423d874e251a114c4c30961087e15d875282fb05f47e6419786c2065a0efc2cf03bd06ce05285c28337111c590419193f21db4013802d04f205cc0c8852702e612f427141918daa1b5c7b4871300fe0494502417382e606bc5fe814d835e0534608417393d605344fd4155835227520a6c559004d00b613c802080570a2c0aa4027804e00ac57c40278322009c015802d034e23ca013c02b15fe00ac016814d033613640b9802706f2265410f904903662c041b690ab155d06ce57a86471559066e015802702f31824581414d805600b40d18998805b05e4015c14d005a00ac4ab81a71501058e4aa87771205053601386130056009c0b1860921b200b410f823506f200ec183819b029a069c1148ea7036508a612184e5217e04c438789508367182411a84b912ea25c43bd81c708c202f44968151121a11dc050d0871f4a02840a4414d807600ac0168163043e009c30490d903360c1c0d98463003e0de4753814d204906ce471824311c9066e1838229034e247c121891c82c7058c0c8c613004d05f635c81a7034623320b1c21f02c600b4015823509aa0c1c0be81a70346233412188ce82fb08d426a823d0d49058e01d802b005a058c46a81ad12f1058e0d381a3117903662a090de817b135c206402d804e184c013860901b21364016802b0322058c013821f048e0a6c06c84d902de02f41b4802d097632d46568ca516ea17543bd847917be0f2c14181c702fa1a5c627417d843a1b5436b86831f5208dc212878682c7036426c802d0976116c27186d90c52150c015829d02c5036605e8247043e00b4013802b0c1205f425d80e70766436414d80d9207e1d843888aa715321ef45488a391ed211e40d9839b0bf6188c0cd865d0b8e17242b783d50bb902f60138609007600ac016821f04e6136412380270536111c1cc80bd050e2eb214dc379132902f626c816f0076106421484bb07320a1c5dc80bd1762174c1b884370e3211e43cd866b15c90a1e3b084111775036620c8aa901b22a9428d8a3a84e7291426a8a4b0ec22922016c0270c2609cc10f82870076009c14d9049217a0de40168c6518ce18246348995094a2d2a016c4d9004e412462e802d003d0a6e82490bd17322e6c1bc90490c122e744ca84a5088d0a1e10f802704e64124015803b148229d453e8a7709aa1ac400f4273804e184c123c21f004e00ac12382730c120a6c0d184d9050e27e214dc1a32182285c509839d073e13644f384610046138c4d786d5056a265432a8f6906820d0c76886230182159c7bf4273804e00ac30482730346136435d8287142a28043bd8a08850f090c18342738346099e50589cd142e1dec5014247804e182401583070056091c86c823d1511091e015803b045108f611e824315322a4411fc13309c908f64c48243131508a65228a4b14920d5c51f421f8c1e009a055ca5d034e24c2013c02701562b4a0f5c935034e2982094ca67034e24ea013c027015600ac094873b032342fc1834129825202ac608418d94c2063452d4129825202ac11e8190825318340f5812911de3e7c09890110076009c055802b043e022460c818d060d087e04c8089043e05245df41eb8c1a06440948f9f011200ec01380ab03d6180c609421f97020da43368b3483d7302c3bd85f91706306439185431f520d3a0c8c0ab0321009e055802717f902ae0d480ab02f1066e2b9903e831b12ec22a83d3031a1b5c2718497092a066a0c6c6ad0d7a104a055c1a9015600ac54140ab8156180c0c684d500560f3c21b8a88832f0e2c2a5418d804e0632055c0ab0c1a009c015803b035243640f58197060d07ae36b8713151240fc31786a91481065e3558302829b071c52540ab835200ac01380ab0d56065c38d86b30299065e355836303d502ae0d48027005604a435580ab029b2a1c86c860b09c502ae54386df0d221b6431486d71f523e7c04483630542182c37b853b0476169411c8337041a13d2013c0ab004e08f40558190823706c446e40ab804e06c40158626804f04a4480802713da0c94098803b023605345c080ab07a230242e081251fa61212055c0ab210e0c9409b846f099e1adc2248415004a01dc2d98122829b04a401389011821)) (q (ReplayFast.packedGroup 6 0x32464085f907de2caa095c02709660f2c094c583093e1bd429c852c823712741f440578156053401386510156015402b81a70236184c0a3411b834e009c32880050bbe08d425e8023023629fc51786f30c2629ea08dc1a70046046c54a8a3303fa184c548411b8c2612f400285df004e08d426a84e30daa3da400f81a70046072c0f9811b154e17e45ef411b834e12f400285df046a135427186d51ed2008c00f81cb168a022436b86ad0a7e1164183405780ae02ac02a8613004e194400285df046a135401187310236254446d8163129a1dec391878f0e2607cc09289148237009c3288023000a1cc42ef823509aa12f422d896511c611e40b7877b038605ca02bc0ab0c26009c328800500aa177c11a84d5097a008c02b8951021e058a02bc0270156001402a85df046a1354011811b088e015c4b2896911be246429f90ab0ada0e6c0f99017066224a413182591871015e02a80270236111c05580050bbe08d426a84bd09c61b547b480570eee05540df4057800a01542ef8027046a02ac25e80230ebe25cc473892103e62d1402b8194823700142ef823509aa008c1b6801f12ca25a48558906815701544ea80050bbe009c11a84d5097a008c328811b03ea07ac0558129034e11740954129804e001408d81f503d619442ef8235004624f446c877b1246166c0c6411b804e194400285df046a046c010859b0251046e310811a8387174c09285c10ef1063600285df004e08d449a8383003e244409e849a8257007c271812b0daa3da43b94129803e302202ac0550c1a184c6084055838601540c689fb01ce135c0138651217a157c094814d0d92138c36a81e51ed2109c5ba41e58de62d7a094c0e7004e157c32890bd185604a40ec86f31675063630781c300aa275447781311f3e02240d380e7004e19442af818d03b2434460786f3166906360c68a5c83b307d401341cf800a231a0e1c1c3000a257a0e1c60f023506fe2fc873e80ab008c64c860f00a906560118005125d04ae0fa8221070605d40958a3d027a39540008764829b3b94013412b855e0f2a08dc005126503b6306895e8193008c64240558046304a01dc9fd0047181c01185d900aa00ec0a6800500aa00ec304846d0cbe194420d80ed09aa06a40d880c911ca091c47140ed88da00ec5a280890cbe135420d8651217a065409481eb015614fc22d84e30dae1ab43d3830680ab0014011860901da0154013802303ea008202ac0230c120152076c0ed03c9015602a8911034e28f202ac1a903622352011c6090046046c02a86090046179c095401f89aa007a095c60913aa046e002812b0235065e14f82ab1451046e0cb81a90235065e002812b0c12197c26a80270ca2166c0f5801f0c0604a2095c3b109c20b842ec802703ea04aa0cac939034e29920c8c6ff1265015e044805682e72f7c0aac1f31239053601083ad1a863504226414788ce117453d41378aca3b5c0c3406987e23b8c0348194824f071474c9033046d00d6192813701a500b61c687b8800b00140d1802700460aec1bb83bf069600b405682510a760e2430786090c26265483080051512232c3888f690432188c545402d8046009c15d83770c2641841df834b0c1226540718005034608640aa830708e2051c7a981d91ec23b642038e428047008c0d18004804705cc0138035004600b40c88027057e053460740358322297c0118191004e00b415f8743024e086c01a4127804e180c15f8005097e065c6298743024d035e06b8c12832f009c15f84710e86310c0ac8503021605ac1f8861b089e2fd2011c027004609e40b94023832e008c0b98027005a19048068603019a03440a9825f037e01e409184530322086c23881c3029b302410d80050266053413984e517ed070e615801f1831008e0cb81c303222cd46098005097e2fd40118c0e832f181c0cb802705c200b40b9c1730009065e01382cf032d049e27186d51ed2049c60941978c1a064462980270e8a297c6088c09003e00b20c8c1af000905ce0d78a5e82ab29cc22a8a6c825f1ccc59a401b84be1712002c15509b204bc013801b0152001415f81bd0246114c81884990c261ce20aac12f000a009c00d815d0c26297a097c027000a0afc00d81bd0152048c22981a9206212640ae860714862a2486c801f150102f61b0828d2055006e00286070035014613883b700a1006e0028613017a00140138553005a006c4f5852713f6278422a801f13e502f60aa898080371834002c027003602e44fc801b004e001405cc2bb093212441a5821e800b02e4097800505c2009c00d83770576418430480bd02e613640c8836d215627f20b9c98b131a097436d40b9800a0b84097802700361d3c1bb82bb20c2182405e81730172273c4e189cd0ada02b425e836d1cf214ec2914191825e27ea05cc027003604bc00282e106ee0aec8308609017a05cc4fe8ae10e4a19f405c41738576262c33a897f131a097405682071cf2359c39140bd82e626a2002c0bd004e006c0b9802d0c122604097874f04ce14fc00240bd803605cc223819102e6009c016812f00360ddc15d8609077e27ac1a580ad04a214ec002c76d09b2111c00284bd017a27f2002c005142d0646013802d0c1215244be4173804e3b9400d412f8c1e006a05cc2cd07320ca40ee90af0b45006e01381910172) (ReplayFast.packedGroup 6 0x2bc02d811d056633cc0478a53144e0c9c14f80c8811f007c0d280b080b700140618607011e2f5463b8af1053e016a047c005011e2b3c58b82a500b5030e002836d03ea181c0d28aa314a629e4263907d022902be0028021015e047467980c3034a065c52983270193085454740c38ca202be0028021015e07d40618c59011f001483a808e818700142ef8fab06da2c4c5678af105560c9c1c587b6815f00141b68cf3034a2a7c5298a79055602ba058c0050122007c016836d004224ac16683270162032447b80ed129e047406140ed8716131c2a3829916810326002802103ea030e30388e1212a25ba058c00512560e2c19382cd06da25ac04f894f0ca223dc150821512c5027e002838b0042131c29f879116821c4414182a10caa3da433d88f70bf208840fa896f11c20ebc0a58f8320820c4a048c0210122043a047c29f0a8e023c2f9903e805b0014648801f005a008404f80ed0162183400280c30192065c02d8a5281db001404f801f005a00840fa860d018603b454f8a530556016a076c021005a007c04f81f501930694061c00511c224ac16683272129027e002802103ee03b2016c0270c0600ea010c005004200b40cd8909083611442c28b71169e127c25b80c3146e160c121809f1aea2cb459b8ab316e6172c46983670a8e136c85485fa818700145b2847909ba069459b860916e61ec4596814b0b963fa42fc402d804200b408180c30486008a061c0050c12046c3078451168a022430981290256032406183ef0ada29e43d18bd48187001454f8bdf01861e72064c0051cbe2a8c5f98cb118ee030c7c186570cb21c4c32186710c520322095c00511c224ac4b7894f12d613740a585cb215615b419881dd20b104a60028aa117e225b46598caf018641ba08dc00512362df45238bb7018630e42b686131765040e0878335020504566e485e88207008401140c9852e117c29f88ff02061694199820304c100b601081150c1e182406486130f62001448d8a47176e2eac5da8bb309860fbc252802c822b00840878583093e1614011410f800a03b6851807c805b42445604023800a2e8a010c00516b6008c03e8293004200140168c7e8157001463f4039800a2bf2011c0050046184c60640238042177c01180ab0766185400280391a62190406080ed0526010c84f8cd10ace04041978c9e8203001463140ed800a0e341b6896b129e24ac14a80af898e0452055c0050042177c01180ab0c2a0324057803b0bf21c8c389908e815f00145f98bdf015e2f9a064c37920c204a462140ab800a18246064043800a2f72010c00516b60014010804319221834002838d20be00ec26d80ab0bf9010e002802300863242011c02300af0014542402380ae008c309801e80ff00140618b5a80470014011807f14c628dc54f8609151e2a8c057c12509b61e8203fc005015e008c1b6807f166e18245b28b73024a1c447b485f9165a0f2c162800507960a0c5b78651169e2f3c2988b4280ff001405780c309ba008c1b680c9003e182403f81250e2219547b48f8301da2fcc3bb8bee81db0e7c1e5828301d901fe002807f194503b6002839902de174c388871d0caa3da43378193028a0c6c342821d16261ddc58b40c9800a008c05780c309ba0db400f86090ca203b409287110caa3e0c0648bf317de42ac5ea40ed800a327c65190ab18c503261cc80c309ba11e409287110caa064c0a2813507960fa40b58e73064102be002802306da24dc48488e112d61374304896312de17042618fad0eed008e0028c910c1a008c057800512da069455040af815e02f60028b5a815f001401180af09b6032405e8a9e8193001426d81a512d602f60558776815f001401180570c062a8a02bc005034a256a011c0570c26001402b80bd0ca2008c26d860f12da32bc5508b71162a030c05740bd800a015c01184db0baa183c63a896d195e2a845b88ca1098215b414b845f02de0e74061847913d214047ce87230e4e19143218671084a040c101826480ff001464f80af160d01f6002895a80af0014011805700fa1834613407d8ca20a2416385f101c2038c09781911d0d015e02b860d1821015e011800509b6298c6138c01126e2cdc612839d052e117c80b853b0ded00ee0028c92804f00146484023803e183c3048c988043001400f860f1921007e6068005807606c40d781cf007606c400280270352007c0fa88dc803f00ec0d88005035e231c01d81b1000a255c02b80270706007c03e8021007606c40028959024a139438881311ed206242fc849f0b06249a00fc07d00ae008401d81b1000a009c4ac81af0046234432889690d8e007a03ec07d007606c400280ec80fb015c010803b036200140d7807d00fe22ec466820701571cac34880bc80ff001401d81b100461d1c013895909aa194471082f70e6a040203ec03b036202aa02bc03b03620014313403b804e015c03f8005007606b44ac807d004208fc4ab40ab804600144b0407f807600140d681a311b9015e772805680fb00ec02b81ad000a01f202bc03b000a179a02ac3290cc100ee01380ab1dca02ac02a80570192184c25a803b00fe00142ef823509aa12f408740c9839e015e055800500aa177c01382350bfe194402b81d90042046c09884e512ae04ac62a80050bbe08d430980c90e461c4c8358c808193)))) (q (q (ReplayFast.packedGroup 6 0x64423a85ae80cf0adc1ba82af0002071415a83a105060304135806705ea141c0c2817d0176068c143820304ce15041b88189098617ac38886551f0608d205dc0f3033e06b42a0814a81470adc307802906ea0abc38082b50742004c05180bb0002435c0228c3319de02d427684ef0c82089c0bd857d1a4902ee23a844a81470aac05d819308e6028c7348f411d5603ac2768f5f1d1609541008f0282bf02c4083c19f00ad03ce0cf81ad020e052a014c375005203cc0c282af0a76071415b82b50506183c08e807d007202c404682390cd61c643498026823b069c149828b02c2041e0469099119503f616f852281f313b40af40d9838a047204bc74d143e150453e4067868a26547d0805d00ce025a051c0e708e6064c05180f91cd1028e6ff80fd1c81004e00980208133091c06c81b08027004c08386e48027004c04c80a304bd041e009810709f1004e1d18379030a062c24f8e6d0332033409d801285df3b9407182df1e85064e7f58048814b0df41ae85770af602940c941eb829607ac0d0828685db0cac13342e9814a3af2173c16d03ba0962172c58f0b2616542ce8f6483e7052c10181f30a2a07f212dc329003105c612d859302e1081e0eb83cc83270d046d640b7828e064c103879f016d0b8e1b38b4085b30b6417e42e186560982002c0050da10b7e002905e85bb00141c242db800a107a167c00509f50b3600283c28013001400442cb800a0c42164c0050f6906ee00281ba858f001484642b3800a4052158c00521690ab60029080855700147d542a3800a415a150c0051c090a7e0028cf2853700144694297800a2aca14ac005146d0a4e002896a851700146574289800a31d2143c005141d0a060028c5884e7001464d4271800a2cb2133c0051395098e0028b7c84c300145ea425d800a2f3212cc0051785091e0028bf084870014547423f800a2f9a11bc005182d08c60028b64845f0014650422d800a328a10fc0051619086e0028c86843300145034215800a31aa103c00514dd080e002898683fb001453c41f7800a294a0fac00514c507ce0028a9e83d7001461341e5800a30020efc005158107660028bae839f00145c241cb800a2ed20e1c005176d06fe00288f68363001456741af800a2c520d6c005144d06a60028ad8834f001458941a5800a2c1a0d1c005133d065e00289d6832b00145084193800a278a0c8c00513dd063600289ba831300144ff4183800a11aa0c0c005169d05d600289aa82e700145b44171800a2dba0b6c005166d058e0028c7282c300145064155800a327a0a6c00517dd052e0028aa0828f00146254141800a30a209ac005196104be0028c76825700146594129800a2dca082c005162d02de0028c4c8103020408280b6824b355c0c0411da042120208dc33f1ced04560028464821f0014551819f1421040e141822d045e08c472c40c9803e024600280910f59030e00284a0812300141888c91000a024402d8ba3000a10b432080c11a62002400288d3054e405410a8d811a7d02fe0028acf0b962c32055c005152e2a8c6d08a368123001402d85890622185202dc02500a3181c024c005191d009600283110092009465780c918e90096002804900a200945068cab176608fc64f40258046001400480b1015604cc2e081250e2e1c6c33b862b05de3bac044802508de048c08f80790dc605040214025800a00945ea4051800a01440618a0c80a3012401180b10156032c0d082cf065a024400c4049817e001420c80ed004a40546498005004602c40248c9b0aba2fb2024c005072202ac0998653042a08a4057828d04f22cb2012c00502ee00242818c430b060ea40ac828f019a12b41a0835105b6009487e807902d6186c02481830496014402d40ed816602c2069c051060d03260028311176a002416781df02da2c52061c1a1153d02fe00286648167068402b40b1800a27da050c05301a5027e37e82808123001429a408f800a30ea02dc00517f22b8c0b68b8c805b269473c40218abe003e010802d001e0e842c283c7093e023c010802d001e0f1c0b0400f805a008402d8585093e003c1d6808f85ca3dc2007c05b001e00b202dc00500b600b401087b1027a05d46a681f5011e161424f8091003e0d9c0d282a514a61ed405f8aa2812314847e0408f800a00b401081f50f6224dc470892b0296023c4b7817105960cac18b408f800a00b401089370f6224ac02d813d0166253c1b3837f02ea181c339896b05960cac04f405b800a324420d802d800a2e8c0168613000a0244010802d06f20e840508ea7011e1824248828300b602bc05884cf1f4a1b9c044813101860ca481e82290a82327a061c00517ce2f7c09285410f1902c600282830bbe15847d581c71d063b541948bd4815f00141b68acf160e2c5c2e084c30229023e002802d00420de40508ea701221824307896d17e232cc1668329011e425408e8aa081430084772802c8123008401683791dca0f2c7538283056e016c04880af014200140e38e830bbe340c2b08c63038e170477740af800a3b9457e4091805a00841bc8ee507960a0c15b805b1d4e183c050808f800a2c540e38caf18ea117c845405b800a0de44b5896311ee071c1b4860f12da170426181250a82045c38b8719067619dc33582f1209e08e2016c0050122007c01680210162) (q (ReplayFast.packedGroup 6 0x346aa804908ea04541778e43042e3d8202ec0810032157c03e83770c2618248308ee5009211d41418001091e038c16f81151e863c1410082cd0ada01d46d08da504b900b6042802d00e2006403e83c702be05dc1d18e5b091e055c372805d02d637c412082f4810b00b40ad83c8805b0064040855f1cb6000401682bd00923684079408180e200640af807c805b0f1c01681e70c26006430483c70abe038c16f80430076172c16d8f0a805b184c0248071003201f430487270ce20f1c1bb839f1fae0f941418001021e15b47dd81db00fe099200cc613010200b403b80991ece0d2c1a483770032044c0868471029e133200cc08100f202640168f6706920e941658d5b06ee0f8c1e382df01c601243a7807703ce0d2c72d8071014a094408f853b01ca021400c82ef1e0a07e479540198032112425b80b1004e00ec3cf8056803300640588147099602da052c09b0999020604c802d1cb60f1c3a7861312f6026461b80a5023202b4238402d810200b41bb89950e9e0264750897a814b02640918121013632f2040c0b50596184c1a5809906ee092c056824d0b3226543a781e9005d00b605a83a3074a0d2c1bb89950e9e0264038807700f2079c01680ad02260204017826903ae029468e804902e2006418340a584920d92038c0b9004101ae0e485bf0a8a045a034c023038e00e2008c1b30bb20ebc6a187630442026413b807104fa0df43c08069002201ac13680a5078e02ce059801e814b1e040d985d9075e350c3b1807104fa03dc2bc855b0161004600880a4827f06ec0f2413584ce07740ba413386ce0dc40d4413180921834013407f80fe015a096c2b906a609e427380d50e7a048408c83510686089c23790c6823b009c085c2cb00f9040e796858d1e5d00fe0e88565007e048a01bc2b5074e1244058803700bf184c0244037856a017c4ca83431efe03041d38341063e051401b837b1dca009c02b80f30dda195c3898693007103ce304803a81d7040c73140cf839615045d2405f856a0e9c4ca8341063a0c7c13a805f019e111402986950231017e15a899506f60ddc07586130556017c1d38341063a09d425380f181e203cc76482131dcd03ce10682051e5903c678a8f4504123b52075c5a70ac1036e014814a817b039c010801f035602c2007c00f0cbd02ee05d816d0736050205dc391071a04a205ac0991f19027636e860080e7027422780730a11029e26f90aa8147076c0ee81b703ed027e043801e813b113c04e840507ee38ea04ece3507fe3d2a04cc00909320afc15d804900520256076801e810f068405840698446026c04384170421012e153829d035100a62c482cb013e00a402580e3208a1852025c029013e023c04a809900960e8c8228669057601a416e816519f6028a04cc07700f2059c0b481110216067204ac0291cb6012a014c09f0b120b2c004802900f2059c0b4861507461b941df8199012a1b8a014c0290097027c2c482cb0c2900a6004809f0b12023c1d18069005211c400c812101aa0b740718f5b1c8610047b040298b12023c1d180690012027c1658029014e02b404e825f0dca06642e881090dc6127c25582dd01c6380c02980a31286123c04c82e5061100a62c4808f074601a4004809f0596046409180cd01aa0b74071804b04be1b8c051843d074639e474c8053091e026401482910611012e2c4808f013e002408c80d501c60b741d180690146012c0b58159091e25ea051c63f014610041fd8f5481473d742038f4c813f162427083b1201a1c2c6e68153013e002405186090191028e1e081f1204d027e80681650e1610b469883db0b1218246688ea3025a25ec32080cd0bea10b427085d902ee144c1618ebd06fa073417c82530872385a019c641019a17d409f813b019100a614b80330335006622b8280800706bc16581be8003183c05e82af005200e415a8001000600640138023013e0234058409f8a820d3c33587190145019e0e380228007000415b82b5055e0e8414182c7174a0a2c741816300060534033817d023a056429d84750729019e15a8019801e08d2001c28b0652000c26781550dce04c411440038516058400c815480030adc00082b5055e000c145837100ce0aac228816102fa023428b855f029a027c3048134813f132c2fc87230c9a1bc417f4067856e0a2c00082b500ce05343048b8f026a058446587111b8a157a001c001013e000c2a080268007182415a8067004e000c02140a386e217ac34984c30311000e2af803b000602c204fc001171d00a601480bc80cf0dd416a82fa80030adc15780010aca3b5c72e8029077a3a9c03380a3034e05845d2808d013e04cc0aa40a39cba3b5c0e280a30a82068c0ef81a50032170406d8133042e3a72051c0a30c1e06ba051ce5d1dae159430781cb050e02341178133013f394c72882171bf1019e01482af000239742b2905503fe09bc0784029856a01f2000c2b500fa183c01483750002071415b82b5055e0a0c0518067008a30cc276809f02fa435c05a80bb02f6068c14381ed0a8243840ff409f838a027c007821e813f02241d080eb051604f43d884510efe0aac76e8fc9051208e40f6845f1f52027a075ce8308a20dc415581010472130c82e406781460adc3078029056a0abc0338b45038a0a0c0be80bb03460a1c2a08e8301e2) (ReplayFast.packedGroup 6 0xf9c28b82c4801b02d402480290026310c0ac8d31011601f40318049001a0b7c07180df028605ac08a847506421b3479540b58c2602ce00f8003011902767138f37023e3cea033ce1d1c3e040c71140219e1e386c08f8f12800702cc05a802100ce0d041bf809d00260a3c03980ad000a0acc00181d2813b0084033833f06fe02cc002864109c2027427f40678042019c028c02900a1019e05980b5004201cc056800500260d4c753802d000701cc05d80ad01ce019c0ef81a50f72000a05bc105038e070a05ac013003d02ce0ae80208113022479640a78b720214024404b80960122052c33f1f5d026600283e6812f08dc02e81e4812702b40b682850351023606b80b10356024403e408982063c92040c29d038e00b2034c069005901ee1c8803a80d7006401c406380c60aa402440638c260a9400f402d9d8e0224761802d02a2043c0798ec507ea381a016c0891d86020421e8ec9087e093c72b843b1d8e00b4762811f1c0e05a47608e91030e3b3417f806b05d60632016c3eb0dde02247618081087e05a40208063005a01ea044cec7024a023470340819d8e020470380891d8602360818ed91d89022604084691c0d0206763811f024a3b141ef8ec280d73b047488ecd05fe0bac0ef808d00fa0b2c23780ce805b0b2c72b8e9102fe10f423781b51d92093c02482870a82266200bced921fa0482007c1e7002e429a004cdfb041a37f2002c2cb004e003c01682cb01320a0c00282b900920aac0528719011e18a42d280810501001600480050f620f94088800f076600b40358547019501ae007800500120f943d880a7098604441d9802d0506420c38b80cb0d7e017401981750432087423c80d901d100ce0d080930f2e0a52018c5470501003e04c80390596009c04c802d059604b415580490052002400280a709860dc42f587190cd61ec40079043027e00cc2528609025e10d40ca400f801200143d8812d009200a400080b3032d0016016800901320a0c018800500d604cc00781e5035207d42a3903f00e61c640b6866b043a08ec1a9813e801f001404482c9011200140358031005a002404c807305c2003c04b832b04e21e641334097865606c2044c099000a01ac05384c3005a0a0c044804905720a6c17180970a8e00e204bc02d0501022603582cb0052025c14f82e280d70b2c06d8130800b01ac0888005006200b4004801f0b1204c405a82e10f2e06840448b4505d902d62c4813101fe0a02002c111031e00c401680a7050601ac2c482b9026205b4002818104e2130c195854705c501ae018801f0062026401682cb0222029c004802706c601240c782cb034202dc195826104ce2d14044808100ba0c8a018c02d0596026400082c1009200a40188033809203940f981fd040606b436587188063026401c80a701320b2c01682c10556009c1418001043a012426183710bd61c6433586cf0d4200c40b785d307321c4433f866f037201ac59885690ad6010c1ad82d105a60312016c2cb004e026405a8049058204cc15c800905061144016817502da030c1f2827105360cac1dc86890c0e3da40b985f9025100b604c80b500920b04099802d0436037400480ed00ae0f940198043076a00ea076c14501bb02d40968048805b02d402482c1003e0024228802d0086035e1f280ec805b037410e8099016a012416080a700120a0c09380b500920b040048451032e0264099846f014e130c141802d0e46181c06b4127872604cc23784c306560b8c2e7853b0d160bfc7d481c50e02407c3c3402d9f520bfc0168089024d03760048451013202d402482c1028203740d8414187ca007206ec099014e02d402482c103520e34141846f0572130c182832b03ba429c1228e9b08fa03742178ef8816b02d42a08111813200e206ec009013204442d782fe816b051c0a0809901ba02d401480a7098617ac3888f69029a06a40d68ae102f105360a381410052053415083990c1207d20a6c14101ba026405a8147014e007c26185eb04ae162430482df1661051e06e802901d905060a0802900ad05060a0814581ba021a0a0c001003d037606e8008816b0dcc1b88998814f0b2c01380a7016a051c024802900120b2c04c8237047e05141958451016d029e3048001028e012404c80a6816b051c02480990282000430480a780520b2c11781a5048608b41b880a7094a040482480b48283051c0248029029a05020a3c0090582051c0a683e5028105363d88008828f02641608589026204cc14181470c0e08fc139838f0459051e1608236828b090c0d081888283062411b81a1048504d600f832b0085028e17381350342028c14a412d8582007a047c531011d0496203808e823f1004047411787fe023a087c3fd011d040e1fc808e81e7102404740e58026015a02dc3b300b5003e1a9800e81230ecc04840d5813207ba045c3a7011502e60e78259046e15740cb40b78266012414f80a50e3a1a4462240b58986132c0c440ad85320a3414b40a580921e4415585ef0201021617285930206164c2c885971e65020622b808e80e700a4024861300e501d614c803880e700a402482b901aa310c27385d10232054c0ab81f1025a0322038c073011d01761e9808e805b3ea432681248033006401680228033020400c807d06ee01747eb8ee51a62310c15e80e305be))) (q (q (ReplayFast.packedGroup 6 0x343048019208a0024008800f029604ac02a81ca8023001c024800100fa00140d8826309fe4134040400f801e0042004c00100fa0014004904d09fd003e0038049212e003a008c0b70386096c116400f815e077a006c00b002e003c008800d003d003e00b800100fa024415980b8801702c40038003001600641678057001e00540d082e6801f001c16786a319b2000403e8005026a0082005c007000201f4002800f059e032400980150d4607a466c81e709da002c0ea83e300ce006c0104015800e0124000807d000a023c77a4013802a000c051400f800201f4002800f09fe25ec1ba8f6706920782007c1e9001e13b41ba80131ecd0076003800100fa0014085801d03d2079c27680f900160754078401d800e0124000807d000a00bc4bd90c3011e3c1c79681f91e890046000807d000a019400880148037082c01640178006000408581ea801b02c4001800d03420b22006c003053e02c4003804909120072004c0070092000403e8005043e02040ec4007800e184c000807d0012003401880c8801b184c00686070029003630986070f62005a003c00d0c0e000403e8009000a001c00d803312f5006e380870300e20fcc75540078c260034049800100fa00242c48005021600b400d820d0416008c3818e23000e3c8c86e852b1e62029c319841903061ad434f805902ce3ac2011c001007e01f200dc01b0c260034049800100fa001401680231c3605a417f40238c260034000807d000a024c1078f128037184c0068093000201f400480050049004e1a48d06801b184c006800100fa00140048607002a0e9c050400d800201f43038015003600d40098567003e008c1b380030076015c006852280471624002806501de016a009c00100fa001400480a70026181c3098014802700a4000807d00260e9c00480050141004e046800100fa181c00d853b007a1c447b480130046078c00487b10062415407a803b074e000403e80051d2a17f42b380c700a6052434a81f10276013a01ac00100fa131c2658034807b000403e90831196131c01ac4c3016201bc0804029800201f401b801e80470e9c8398023000201f400281c10a3200ba011c00100fa001411e4017803e023400ac135007a005c014801b003e0054021800100fa00241b38005034202c413f8041018201141dc8035004501160228299043d01167c1865b0e5217e414c81048083000403e8367034202c413f80050456008c03a83b880471a243458f690e26008c34e85f9017e40fc10a403d8006015a00bc00300ae000403e80290012007c00b8031010d005e000807d00520024002801719b200bc019ceab218613b42778032802f00f4000807d005200240028017026a3c4200bc00100fa00140208e23021e005c70f4041800201f4002811701e6005c791403d812600a4000807d0012027c018c005015206f409140298002042c30a4023820a40fc097401b8002047200ac0c30007000403e80030052017a006c0310071000e01e8003000201f4064800d000201f403980290092000c002801b002a079c049802300f201cc0018005002a079c004803f20d2075427684ef0b0e16e201fc005005d008e000807d0052012400480050246048406687a50a3a1b8c02286ee8037000403e8029009200240398005007e008c02081230242026c068801b06150106000807d00520124004803f00460df403b804102720b5c17e404180121b8c31b402380f2008c174403f800201f400180c8807b0004028807c8047001402080228067161c0534025807e01a2000c0bd0c260002009c60700f5000605e801300020094058400180020f2a012c013001a041a009c0bd0c1e02f4304803b002602c40738033004e009411a403380d602f2012c0490d261c446e280428027018c05e804901ce0004009860909220e84070807f01c60b7474340018032001400086130e0d008e02381228013184c30382cb08de009401e80090176009c140801f015a00e4263800d0a8e0b8c196803301621ec4011403d803e009423785890262010c099860705460cac01c829907721a2c389903f050100262378025006e001413d8039074e00f4026801f053216ac2d880c700123c7410b806700f20522004c4691db613a4078802d041608cc004404d800a09ec23782cb004a00dc01c8097053216c4044805d050100f62378025006e001413d8039009a00f404b82991e1e040c789404d81f63b6c27480ea807b009401b800500723c3414c801e804b16c4012804d013a006401e83eb08de00142d580b31db6093c052810901ed0096030804d044200642c48005021a044c1a385b100da0092030c27f009b01340de8019013a00f4026807900c2044c04a800501920df42d8811b04a2014c275404d818a0064237803d013a020c02680c8818b006401e809d07d602ca041c0050152046465e808301a902ce00280d3003d02560028c3719b204640548094813b006401e83eb08de0014006807303ce07a466c800b09da0f84021801f06560084059809c807b184c06580c9000a031408980770a9e0df42d585b104a2088c112803d05b23b6429740cb837a0316229800503f5030e15682b103e902ce14680b2804b009400f405d80ba08bc2a381a4816b044c0c240b383020174118408b811a007a006c0b3016a01240148019001a) (ReplayFast.packedGroup 3 0x2d1405a84e90015003e0018007000201f42388030801b000c003800100fa0014085800d04fe12641c180a90b0217fc68e84f7040d003600480070092000403e800502160aac2b0804b011e3cb2004c0090005002e000807d000a3cb471281251e3d00261bc800100fa265400390490216006415580051fae0072001c009011602c40038049000201f408580370c12006404c80030256070c094802b0209000e000810b004e0064000807d0c1200dc00380490006002c05586e90359002e265800100fa00147eb835f0032182401b80070092002c14b854101f9002e0038049094a00e2004c0b10006000403e810b0016)) (q (ReplayFast.packedGroup 1 0x1f400281d100d1002e0038049000201f4002800d0216003c2b080850556000c004804b0c2a3c5400582b30756127c09b80f08017000403e837f027a) (ReplayFast.packedGroup 0 0x6002c328908708a20024003804b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25776 : (runProg 6 (evenMask 217) (s25776,get4 s25776 0) p25776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h39 h76 h80 h84 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s25776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4390 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z998 20),(R Z5174 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1828,(R Z5720 u112 112),Z1828,Z1828⟩,⟨(R Z3263 u123 123),Z6743,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4641 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,(R (R (R Z5285 u39 39) u103 103) u106 106),Z1200,Z1200⟩,⟨(R Z2158 u44 44),(R (R (R Z5819 u39 39) u103 103) u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3591,Z7099,Z3591,Z3591⟩⟩,⟨⟨(R u16 Z370 16),(R Z4816 u100 100),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1358 u122 122),(R (R Z5486 u39 39) u103 103),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u113 Z2516 113),Z6068,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3830,(R Z7606 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z696,(R (R Z5065 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1533 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2836 u103 103),(R Z6450 u92 92),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4168 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4487 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,(R Z5741 u107 107),Z1930,Z1930⟩,⟨Z3325,Z6821,Z3325,Z3325⟩⟩,⟨⟨Z282,(R Z4693 u112 112),Z282,Z282⟩,⟨Z1216,(R Z5305 u112 112),Z1216,Z1216⟩,⟨(R u109 Z2314 109),(R (R Z5845 u106 106) u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3644,(R Z7309 u92 92),Z3644,Z3644⟩⟩,⟨⟨(R Z404 u80 80),Z4837,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1410 u92 92) u123 123),(R Z5516 u112 112),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u49 Z2579 49),Z6132,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3881,Z7652,Z3881,Z3881⟩⟩,⟨⟨(R u16 Z780 16),Z5100,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5626 u39 39) u103 103) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2864 u64 64),(R Z6498 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,Z5238,Z1122,Z1122⟩,⟨Z1966,(R (R (R Z5769 u100 100) u106 106) u112 112),Z1966,Z1966⟩,⟨Z3386,Z6858,Z3386,Z3386⟩⟩,⟨⟨Z300,Z4757,Z300,Z300⟩,⟨Z1247,(R Z5438 u112 112),Z1247,Z1247⟩,⟨(R u45 Z2334 45),Z5962,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3716,(R Z7501 u92 92),Z3716,Z3716⟩⟩,⟨⟨Z502,(R (R (R Z4860 u39 39) u100 100) u103 103),Z502,Z502⟩,⟨(R u93 Z1485 93),(R (R Z5544 u100 100) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2749,Z6246,Z2749,Z2749⟩,⟨Z4006,(R Z7707 u92 92),Z4006,Z4006⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5128 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2965,(R Z6546 u116 116),Z2965,Z2965⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4603 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1169,(R Z5261 u106 106),Z1169,Z1169⟩,⟨Z2047,(R (R Z5796 u106 106) u107 107),Z2047,Z2047⟩,⟨Z3506,Z6963,Z3506,Z3506⟩⟩,⟨⟨(R Z350 u103 103),(R Z4779 u112 112),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1307,(R Z5464 u100 100),Z1307,Z1307⟩,⟨(R u109 Z2424 109),(R Z6006 u116 116),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3765,(R Z7540 u116 116),Z3765,Z3765⟩⟩,⟨⟨(R Z564 u107 107),(R (R Z4882 u39 39) u103 103),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1501 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2784,Z6388,Z2784,Z2784⟩,⟨Z4048,(R Z7804 u116 116),Z4048,Z4048⟩⟩,⟨⟨Z962,(R (R (R Z5149 u39 39) u100 100) u103 103),Z962,Z962⟩,⟨(R Z1761 u100 100),(R (R Z5685 u39 39) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z3175,Z6612,Z3175,Z3175⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1002 20),(R Z5179 u107 107),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1837,(R (R (R Z5725 u39 39) u103 103) u106 106),Z1837,Z1837⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z6795 u92 92),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z247,(R (R Z4647 u39 39) u103 103),Z247,Z247⟩,⟨Z1204,(R (R Z5290 u39 39) u103 103),Z1204,Z1204⟩,⟨(R Z2210 u44 44),(R (R (R Z5824 u39 39) u103 103) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3614,(R Z7123 u92 92),Z3614,Z3614⟩⟩,⟨⟨Z383,(R Z4821 u112 112),Z383,Z383⟩,⟨Z1368,(R Z5490 u106 106),Z1368,Z1368⟩,⟨Z2522,(R Z6080 u116 116),Z2522,Z2522⟩,⟨Z3857,Z7623,Z3857,Z3857⟩⟩,⟨⟨(R Z720 u80 80),Z5069,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨Z2840,Z6458,Z2840,Z2840⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z5218,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R Z5746 u112 112),Z1937,Z1937⟩,⟨Z3335,(R Z6830 u92 92),Z3335,Z3335⟩⟩,⟨⟨Z287,(R Z4707 u112 112),Z287,Z287⟩,⟨(R u20 Z1220 20),Z5312,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u109 Z2318 109),(R Z5852 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3668,(R Z7314 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z434 65),(R Z4842 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1415 20),(R (R Z5524 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u113 Z2613 113),Z6150,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3885,Z7662,Z3885,Z3885⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z5107 u39 39) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1591 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2869,(R (R Z6510 u92 92) u116 116),Z2869,Z2869⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4558 u39 39) u100 100) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,Z5243,Z1140,Z1140⟩,⟨Z1972,(R (R Z5779 u100 100) u112 112),Z1972,Z1972⟩,⟨Z3430,Z6874,Z3430,Z3430⟩⟩,⟨⟨(R Z322 u39 39),(R Z4761 u106 106),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1253 u84 84),Z5443,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u45 Z2338 45),Z5978,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3733,Z7507,Z3733,Z3733⟩⟩,⟨⟨Z528,(R Z4867 u100 100),Z528,Z528⟩,⟨(R u93 Z1489 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2757,Z6274,Z2757,Z2757⟩,⟨Z4016,Z7733,Z4016,Z4016⟩⟩,⟨⟨(R u20 Z896 20),(R Z5132 u107 107),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5662,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z3016,Z6554,Z3016,Z3016⟩,Z4249⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4615,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1173,Z5267,Z1173,Z1173⟩,⟨(R Z2053 u39 39),(R Z5801 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z3530,Z7011,Z3530,Z3530⟩⟩,⟨⟨Z354,Z4799,Z354,Z354⟩,⟨Z1322,(R Z5472 u100 100),Z1322,Z1322⟩,⟨(R u49 Z2498 49),Z6016,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3774,(R (R Z7554 u116 116) u122 122),Z3774,Z3774⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4888 u106 106),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u29 Z1505 29),(R (R Z5572 u107 107) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2791,(R Z6408 u92 92),Z2791,Z2791⟩,Z4132⟩,⟨⟨(R Z984 u84 84),(R Z5156 u100 100),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1788 u39 39),(R Z5689 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z3181 u64 64),(R Z6658 u116 116),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R (R Z4340 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4439 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1006 20),(R Z5186 u112 112),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1894 u39 39),(R (R Z5730 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u128 Z3305 128),Z6806,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z266,(R Z4659 u106 106),Z266,Z266⟩,⟨(R u20 Z1208 20),(R Z5294 u106 106),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u45 Z2299 45),(R (R (R Z5830 u39 39) u103 103) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3619,Z7203,Z3619,Z3619⟩⟩,⟨⟨Z391,Z4827,Z391,Z391⟩,⟨Z1380,(R Z5497 u107 107),Z1380,Z1380⟩,⟨(R u49 Z2528 49),Z6114,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3873,(R Z7635 u92 92),Z3873,Z3873⟩⟩,⟨⟨(R u16 Z729 16),Z5090,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1557 29),(R Z5616 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2846,(R Z6470 u116 116),Z2846,Z2846⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4522 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R (R Z5227 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1947,(R (R (R Z5753 u39 39) u100 100) u103 103),Z1947,Z1947⟩,⟨Z3352,Z6839,Z3352,Z3352⟩⟩,⟨⟨Z291,Z4720,Z291,Z291⟩,⟨Z1230,(R Z5425 u107 107),Z1230,Z1230⟩,⟨(R u109 Z2325 109),(R Z5865 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3675,(R Z7337 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z459,Z4850,Z459,Z459⟩,⟨(R u29 Z1469 29),Z5531,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u20 Z2647 20),Z6186,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3982,(R (R Z7676 u116 116) u123 123),Z3982,Z3982⟩⟩,⟨⟨(R u16 Z797 16),Z5114,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1595 93),(R Z5639 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u128 Z2880 128),(R Z6518 u92 92),(R u128 Z2880 128),(R u128 Z2880 128)⟩,(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨⟨Z88,(R Z4576 u100 100),Z88,Z88⟩,⟨Z1145,Z5249,Z1145,Z1145⟩,⟨Z1976,(R Z5785 u100 100),Z1976,Z1976⟩,⟨Z3456,(R Z6906 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z331,Z4767,Z331,Z331⟩,⟨(R u29 Z1266 29),Z5455,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2365 109),(R Z5986 u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3739,(R Z7514 u92 92),Z3739,Z3739⟩⟩,⟨⟨(R Z536 u12 12),Z4872,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),Z5555,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2774,(R Z6358 u92 92),Z2774,Z2774⟩,⟨(R Z4023 u106 106),Z7743,(R Z4023 u106 106),(R Z4023 u106 106)⟩⟩,⟨⟨(R Z930 u84 84),(R Z5138 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R Z5671 u100 100),Z1712,Z1712⟩,⟨Z3105,(R Z6578 u116 116),Z3105,Z3105⟩,Z4314⟩⟩,⟨⟨⟨Z139,(R (R (R Z4627 u39 39) u103 103) u107 107),Z139,Z139⟩,⟨Z1181,(R Z5273 u100 100),Z1181,Z1181⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),(R Z5806 u107 107),(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨Z3540,Z7082,Z3540,Z3540⟩⟩,⟨⟨(R u16 Z358 16),Z4804,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1332,(R Z5476 u112 112),Z1332,Z1332⟩,⟨(R u113 Z2508 113),Z6032,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3799,(R Z7567 u92 92),Z3799,Z3799⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4899,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5579 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2805,Z6418,Z2805,Z2805⟩,Z4144⟩,⟨⟨(R u20 Z990 20),Z5163,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5700 u112 112),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z3211,Z6674,Z3211,Z3211⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4468,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1010 20),Z5208,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1924,(R Z5734 u106 106),Z1924,Z1924⟩,⟨Z3319,Z6813,Z3319,Z3319⟩⟩,⟨⟨Z275,(R Z4672 u106 106),Z275,Z275⟩,⟨(R u20 Z1212 20),(R Z5299 u107 107),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2305 45),(R (R Z5837 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3637,(R Z7209 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R Z400 u80 80),(R Z4831 u106 106),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1386,Z5505,Z1386,Z1386⟩,⟨(R u113 Z2555 113),(R Z6126 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3877,Z7643,Z3877,Z3877⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5094 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),Z5621,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2853,(R Z6482 u122 122),Z2853,Z2853⟩,Z4200⟩⟩,⟨⟨⟨Z61,(R Z4528 u106 106),Z61,Z61⟩,⟨Z1118,Z5231,Z1118,Z1118⟩,⟨Z1956,(R Z5760 u100 100),Z1956,Z1956⟩,⟨Z3375,Z6848,Z3375,Z3375⟩⟩,⟨⟨Z296,Z4753,Z296,Z296⟩,⟨Z1237,Z5430,Z1237,Z1237⟩,⟨(R u45 Z2330 45),Z5954,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3691,Z7492,Z3691,Z3691⟩⟩,⟨⟨(R u76 Z488 76),Z4855,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1475 29),Z5538,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2731,Z6214,Z2731,Z2731⟩,⟨Z3996,(R Z7689 u92 92),Z3996,Z3996⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5121 u107 107),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1628 u64 64),Z5648,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2889 u116 116),Z6535,(R Z2889 u116 116),(R Z2889 u116 116)⟩,(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4592 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,Z5257,Z1154,Z1154⟩,⟨Z2043,(R (R (R Z5791 u39 39) u103 103) u112 112),Z2043,Z2043⟩,⟨Z3464,(R Z6948 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z343,Z4773,Z343,Z343⟩,⟨(R u93 Z1287 93),(R Z5459 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2386 45),Z5994,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3761,(R Z7525 u116 116),Z3761,Z3761⟩⟩,⟨⟨(R u76 Z544 76),(R (R (R Z4877 u39 39) u103 103) u107 107),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1497 93),(R (R (R Z5560 u39 39) u103 103) u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2780,(R Z6378 u116 116),Z2780,Z2780⟩,⟨Z4036,Z7771,Z4036,Z4036⟩⟩,⟨⟨Z934,Z5144,Z934,Z934⟩,⟨Z1735,(R (R (R Z5680 u39 39) u103 103) u106 106),Z1735,Z1735⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6588,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4325⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4632 u39 39) u103 103) u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1196,(R Z5280 u112 112),Z1196,Z1196⟩,⟨(R u45 Z2084 45),Z5813,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3570,Z7086,Z3570,Z3570⟩⟩,⟨⟨(R u16 Z364 16),Z4809,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1354 u92 92),(R (R (R Z5481 u39 39) u103 103) u106 106),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2512 113),(R Z6060 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3823,(R Z7578 u92 92),Z3823,Z3823⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5060,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),Z5586,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2828,Z6430,Z2828,Z2828⟩,(R (R Z4158 u39 39) u103 103)⟩,⟨⟨(R u20 Z994 20),(R (R Z5168 u39 39) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1821,(R (R Z5712 u100 100) u112 112),Z1821,Z1821⟩,⟨(R Z3233 u64 64),Z6714,(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4363⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4402 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z999 20),(R Z5176 u106 106),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1830,Z5721,Z1830,Z1830⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z6761 u122 122),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4642 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R (R (R Z5286 u39 39) u103 103) u107 107),Z1201,Z1201⟩,⟨(R Z2159 u44 44),(R (R (R Z5821 u39 39) u103 103) u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3593,(R Z7107 u92 92),Z3593,Z3593⟩⟩,⟨⟨Z376,Z4817,Z376,Z376⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z5487 u39 39) u103 103),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u113 Z2517 113),Z6070,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3847,Z7607,Z3847,Z3847⟩⟩,⟨⟨Z714,(R Z5066 u106 106),Z714,Z714⟩,⟨(R u93 Z1534 93),(R Z5601 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2837 u103 103),(R Z6452 u92 92),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R Z4170 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4488 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R Z5215 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,(R Z5742 u107 107),Z1931,Z1931⟩,⟨Z3326,(R Z6823 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z284,(R Z4702 u112 112),Z284,Z284⟩,⟨Z1217,(R Z5306 u112 112),Z1217,Z1217⟩,⟨(R u109 Z2315 109),(R (R Z5846 u106 106) u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3645,Z7310,Z3645,Z3645⟩⟩,⟨⟨(R Z405 u80 80),Z4838,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1411 u92 92) u123 123),Z5521,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u49 Z2587 49),Z6136,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3882,(R Z7654 u116 116),Z3882,Z3882⟩⟩,⟨⟨(R u16 Z781 16),Z5101,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1582 93),(R (R (R Z5627 u39 39) u103 103) u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2865 u64 64),(R Z6500 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1132,(R (R Z5239 u39 39) u103 103),Z1132,Z1132⟩,⟨Z1967,(R (R Z5770 u100 100) u106 106),Z1967,Z1967⟩,⟨Z3395,Z6859,Z3395,Z3395⟩⟩,⟨⟨Z308,(R Z4758 u100 100),Z308,Z308⟩,⟨(R Z1249 u84 84),Z5439,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u45 Z2335 45),Z5966,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3718,Z7502,Z3718,Z3718⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4863 u100 100) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1486 93),(R (R Z5546 u100 100) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2750,(R Z6250 u92 92),Z2750,Z2750⟩,⟨Z4008,(R Z7708 u92 92),Z4008,Z4008⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5129,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5658 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2968 u60 60),(R Z6548 u116 116),(R Z2968 u60 60),(R Z2968 u60 60)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4606,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1170,(R Z5263 u112 112),Z1170,Z1170⟩,⟨Z2048,(R (R Z5797 u106 106) u112 112),Z2048,Z2048⟩,⟨Z3512,(R Z6971 u92 92),Z3512,Z3512⟩⟩,⟨⟨(R Z351 u103 103),Z4780,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1315,(R (R Z5468 u100 100) u112 112),Z1315,Z1315⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6008 u116 116),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3767,(R Z7543 u122 122),Z3767,Z3767⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4884 u106 106) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1502 29),(R (R Z5566 u106 106) u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2785,Z6402,Z2785,Z2785⟩,⟨Z4122,Z7808,Z4122,Z4122⟩⟩,⟨⟨Z979,(R (R Z5152 u100 100) u112 112),Z979,Z979⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5686 u39 39) u103 103),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z3176,Z6616,Z3176,Z3176⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4428,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1003 20),(R Z5181 u107 107),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1871,(R (R (R Z5726 u39 39) u103 103) u107 107),Z1871,Z1871⟩,⟨(R u128 Z3299 128),Z6798,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z255,(R (R Z4648 u39 39) u103 103),Z255,Z255⟩,⟨Z1205,(R (R Z5291 u39 39) u103 103),Z1205,Z1205⟩,⟨(R Z2211 u44 44),(R (R (R Z5826 u39 39) u103 103) u107 107),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3615,Z7147,Z3615,Z3615⟩⟩,⟨⟨Z385,Z4822,Z385,Z385⟩,⟨Z1369,(R Z5493 u106 106),Z1369,Z1369⟩,⟨(R u49 Z2523 49),Z6082,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3861,(R Z7628 u123 123),Z3861,Z3861⟩⟩,⟨⟨(R Z721 u80 80),Z5071,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z5609 u39 39) u100 100) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2841,Z6460,Z2841,Z2841⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4516 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z5220,Z1095,Z1095⟩,⟨Z1940,Z5748,Z1940,Z1940⟩,⟨Z3337,(R Z6831 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z288,Z4713,Z288,Z288⟩,⟨Z1221,Z5419,Z1221,Z1221⟩,⟨(R u109 Z2319 109),(R (R Z5853 u107 107) u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3671,(R Z7317 u122 122),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z440 65),(R Z4844 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1418 20),(R Z5525 u106 106),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u113 Z2614 113),Z6152,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3886,Z7663,Z3886,Z3886⟩⟩,⟨⟨(R u16 Z791 16),(R Z5110 u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1592 93),(R (R Z5633 u106 106) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u128 Z2874 128),(R (R Z6512 u92 92) u116 116),(R u128 Z2874 128),(R u128 Z2874 128)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4560 u39 39) u100 100) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,Z5245,Z1142,Z1142⟩,⟨Z1973,(R (R Z5781 u100 100) u112 112),Z1973,Z1973⟩,⟨Z3451,Z6887,Z3451,Z3451⟩⟩,⟨⟨(R Z323 u39 39),(R Z4763 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1254,(R (R Z5446 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u45 Z2339 45),Z5980,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3735,Z7508,Z3735,Z3735⟩⟩,⟨⟨Z531,(R (R Z4868 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1490 93),(R Z5552 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2768,Z6276,Z2768,Z2768⟩,⟨(R (R Z4018 u39 39) u103 103),(R Z7735 u116 116),(R (R Z4018 u39 39) u103 103),(R (R Z4018 u39 39) u103 103)⟩⟩,⟨⟨Z900,(R Z5133 u112 112),Z900,Z900⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5666 u100 100) u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3018,(R Z6560 u122 122),Z3018,Z3018⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1177,(R Z5268 u100 100),Z1177,Z1177⟩,⟨(R Z2054 u39 39),(R (R Z5802 u107 107) u112 112),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3531,Z7012,Z3531,Z3531⟩⟩,⟨⟨(R u16 Z355 16),Z4800,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1323,(R (R Z5473 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u49 Z2505 49),(R Z6020 u122 122),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3793,(R (R Z7555 u116 116) u123 123),Z3793,Z3793⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z4894 u112 112),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u29 Z1506 29),(R Z5573 u107 107),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2794,Z6410,Z2794,Z2794⟩,Z4134⟩,⟨⟨(R Z985 u84 84),(R (R Z5157 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,(R Z5691 u106 106),Z1789,Z1789⟩,⟨(R Z3182 u64 64),(R Z6660 u116 116),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R Z4343 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4443 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1007 20),Z5188,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 Z1905 109),(R (R Z5731 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z6807 u92 92),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨Z267,(R Z4667 u106 106),Z267,Z267⟩,⟨Z1209,(R Z5296 u106 106),Z1209,Z1209⟩,⟨(R u45 Z2301 45),(R (R (R Z5831 u39 39) u103 103) u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3620,Z7205,Z3620,Z3620⟩⟩,⟨⟨Z392,(R Z4828 u100 100),Z392,Z392⟩,⟨Z1381,(R Z5499 u112 112),Z1381,Z1381⟩,⟨(R u49 Z2530 49),Z6118,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3874,(R (R Z7637 u92 92) u116 116),Z3874,Z3874⟩⟩,⟨⟨Z750,Z5091,Z750,Z750⟩,⟨(R u29 Z1564 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2847,(R Z6472 u116 116),Z2847,Z2847⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4523 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5228 u106 106),Z1114,Z1114⟩,⟨Z1948,(R (R Z5756 u100 100) u112 112),Z1948,Z1948⟩,⟨Z3359,Z6840,Z3359,Z3359⟩⟩,⟨⟨Z293,Z4731,Z293,Z293⟩,⟨Z1231,(R Z5426 u112 112),Z1231,Z1231⟩,⟨(R u109 Z2326 109),(R Z5868 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3677,(R Z7341 u123 123),Z3677,Z3677⟩⟩,⟨⟨Z478,(R (R Z4851 u39 39) u103 103),Z478,Z478⟩,⟨(R u29 Z1470 29),Z5533,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2649 u60 60),Z6196,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3984,Z7678,Z3984,Z3984⟩⟩,⟨⟨(R u16 (R Z798 u12 12) 16),Z5116,(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨Z1606,(R Z5643 u112 112),Z1606,Z1606⟩,⟨(R u128 Z2881 128),(R Z6520 u92 92),(R u128 Z2881 128),(R u128 Z2881 128)⟩,(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4584 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,(R Z5253 u112 112),Z1146,Z1146⟩,⟨Z2030,(R Z5788 u100 100),Z2030,Z2030⟩,⟨Z3458,(R Z6911 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z332,Z4770,Z332,Z332⟩,⟨(R u29 Z1267 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2382,(R Z5988 u92 92),Z2382,Z2382⟩,⟨Z3756,(R (R Z7516 u92 92) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z539 76),Z4874,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),Z5557,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2776,(R Z6359 u92 92),Z2776,Z2776⟩,⟨(R Z4024 u106 106),Z7744,(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩,⟨⟨(R Z931 u84 84),Z5139,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1723,(R (R Z5672 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6580 u116 116),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4315⟩⟩,⟨⟨⟨Z141,(R (R (R Z4628 u39 39) u103 103) u107 107),Z141,Z141⟩,⟨Z1184,(R (R Z5277 u39 39) u103 103),Z1184,Z1184⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5807 u112 112),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z3547,Z7083,Z3547,Z3547⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4805 u39 39) u103 103),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1333,Z5477,Z1333,Z1333⟩,⟨(R u113 Z2509 113),Z6046,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3811,Z7570,Z3811,Z3811⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4900,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1510 29),(R Z5580 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2817,Z6420,Z2817,Z2817⟩,Z4146⟩,⟨⟨(R u20 Z991 20),(R (R (R Z5165 u39 39) u103 103) u106 106),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5701 u112 112),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z3228,Z6676,Z3228,Z3228⟩,Z4355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4479,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1011 20),Z5210,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1925,(R Z5736 u106 106),Z1925,Z1925⟩,⟨Z3320,(R Z6818 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z276,(R Z4680 u107 107),Z276,Z276⟩,⟨(R u20 Z1213 20),(R Z5301 u107 107),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2306 45),(R (R (R Z5838 u106 106) u107 107) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3639,(R Z7216 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R Z401 u80 80),(R Z4833 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1407 u92 92),Z5508,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2558 113),(R Z6128 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3878,Z7644,Z3878,Z3878⟩⟩,⟨⟨(R Z774 u80 80),(R Z5095 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1568 29),Z5623,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2856,(R Z6486 u123 123),Z2856,Z2856⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4534 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,Z5233,Z1119,Z1119⟩,⟨Z1961,(R (R (R (R Z5763 u39 39) u100 100) u103 103) u112 112),Z1961,Z1961⟩,⟨Z3382,(R Z6850 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z297,Z4754,Z297,Z297⟩,⟨Z1241,Z5432,Z1241,Z1241⟩,⟨(R u45 Z2331 45),Z5956,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3707,Z7493,Z3707,Z3707⟩⟩,⟨⟨(R u76 Z496 76),Z4857,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1477 29),Z5540,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2734,Z6216,Z2734,Z2734⟩,⟨Z3999,(R (R Z7691 u92 92) u116 116),Z3999,Z3999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5122 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 Z1641 128),Z5652,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2895 49),Z6536,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4235 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4595 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R Z5258 u100 100),Z1155,Z1155⟩,⟨Z2044,(R (R Z5792 u39 39) u103 103),Z2044,Z2044⟩,⟨Z3465,Z6949,Z3465,Z3465⟩⟩,⟨⟨Z347,Z4775,Z347,Z347⟩,⟨(R u93 Z1292 93),Z5460,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2394 45),Z5996,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3762,Z7531,Z3762,Z3762⟩⟩,⟨⟨(R u76 Z546 76),(R (R (R Z4878 u39 39) u103 103) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1498 93),(R (R (R Z5561 u39 39) u103 103) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2781,Z6382,Z2781,Z2781⟩,⟨Z4043,Z7772,Z4043,Z4043⟩⟩,⟨⟨Z936,Z5146,Z936,Z936⟩,⟨Z1736,(R (R (R Z5681 u39 39) u103 103) u107 107),Z1736,Z1736⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6606 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4327⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4634 u39 39) u103 103),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1197,Z5281,Z1197,Z1197⟩,⟨(R (R Z2133 u106 106) u107 107),Z5816,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3572,(R Z7089 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u16 Z367 16),Z4811,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R (R Z5482 u39 39) u103 103) u107 107),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u113 Z2513 113),Z6062,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3826,(R Z7580 u92 92),Z3826,Z3826⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5062,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2831,Z6432,Z2831,Z2831⟩,(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R u20 Z995 20),(R (R Z5170 u39 39) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1822,(R Z5716 u100 100),Z1822,Z1822⟩,⟨(R Z3234 u64 64),(R Z6720 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4403 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1000 20),(R Z5177 u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1831,Z5723,Z1831,Z1831⟩,⟨(R u128 Z3292 128),Z6793,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4643 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1202 20),(R (R (R Z5287 u39 39) u103 103) u112 112),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2162 u44 44),(R (R (R Z5822 u39 39) u103 103) u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3596,Z7110,Z3596,Z3596⟩⟩,⟨⟨Z380,(R (R Z4818 u39 39) u103 103),Z380,Z380⟩,⟨Z1360,(R (R Z5488 u106 106) u107 107),Z1360,Z1360⟩,⟨(R u113 Z2519 113),Z6072,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3848,Z7608,Z3848,Z3848⟩⟩,⟨⟨(R Z718 u80 80),(R Z5067 u107 107),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5603 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2838 u103 103),Z6454,(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R Z4172 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4495 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R Z5216 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,(R Z5743 u112 112),Z1934,Z1934⟩,⟨Z3333,Z6824,Z3333,Z3333⟩⟩,⟨⟨Z285,(R Z4703 u112 112),Z285,Z285⟩,⟨(R u20 Z1218 20),Z5308,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2316 109),(R Z5848 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3649,Z7311,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z408 1),Z4840,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1412 u123 123),(R Z5522 u100 100),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u49 Z2589 49),(R Z6146 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3883,Z7655,Z3883,Z3883⟩⟩,⟨⟨(R u16 Z785 16),(R Z5105 u100 100),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1583 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2866 u64 64),(R Z6502 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,(R Z5241 u107 107),Z1133,Z1133⟩,⟨Z1969,(R (R Z5773 u100 100) u106 106),Z1969,Z1969⟩,⟨Z3403,(R Z6869 u116 116),Z3403,Z3403⟩⟩,⟨⟨Z314,Z4759,Z314,Z314⟩,⟨(R Z1250 u84 84),Z5441,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u45 Z2336 45),Z5968,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3719,Z7503,Z3719,Z3719⟩⟩,⟨⟨Z512,(R Z4864 u100 100),Z512,Z512⟩,⟨(R u93 Z1487 93),(R Z5547 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2752,Z6256,Z2752,Z2752⟩,⟨(R Z4010 u100 100),(R (R Z7718 u92 92) u116 116),(R Z4010 u100 100),(R Z4010 u100 100)⟩⟩,⟨⟨Z883,(R (R Z5130 u39 39) u103 103),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5659,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2970 u60 60),Z6550,(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4608,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1171,Z5264,Z1171,Z1171⟩,⟨Z2049,(R Z5798 u106 106),Z2049,Z2049⟩,⟨Z3527,(R Z6982 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R Z352 u103 103),Z4782,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1316,(R Z5469 u100 100),Z1316,Z1316⟩,⟨(R u49 Z2490 49),Z6010,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3769,(R Z7544 u123 123),Z3769,Z3769⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4885 u106 106),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u29 Z1503 29),(R (R Z5567 u106 106) u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2786,Z6404,Z2786,Z2786⟩,⟨Z4124,(R Z7833 u116 116),Z4124,Z4124⟩⟩,⟨⟨Z980,(R Z5153 u100 100),Z980,Z980⟩,⟨Z1765,(R (R Z5687 u106 106) u107 107),Z1765,Z1765⟩,⟨(R Z3179 u64 64),(R Z6654 u116 116),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R (R Z4338 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4435,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1004 20),(R Z5183 u112 112),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u45 Z1879 45),(R (R (R Z5727 u39 39) u103 103) u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z6800 u116 116),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨Z261,(R (R Z4652 u106 106) u107 107),Z261,Z261⟩,⟨(R u20 Z1206 20),(R (R Z5292 u106 106) u107 107),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z2212 u44 44),(R (R (R Z5827 u39 39) u103 103) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3617,Z7148,Z3617,Z3617⟩⟩,⟨⟨Z386,Z4824,Z386,Z386⟩,⟨Z1370,(R (R Z5494 u107 107) u112 112),Z1370,Z1370⟩,⟨(R u49 Z2524 49),Z6084,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3866,(R Z7633 u92 92),Z3866,Z3866⟩⟩,⟨⟨Z722,Z5072,Z722,Z722⟩,⟨(R u29 Z1555 29),(R (R Z5612 u100 100) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2843,Z6462,Z2843,Z2843⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z5221,Z1107,Z1107⟩,⟨Z1943,Z5749,Z1943,Z1943⟩,⟨Z3339,(R (R Z6833 u92 92) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z289,Z4714,Z289,Z289⟩,⟨Z1225,Z5422,Z1225,Z1225⟩,⟨(R u109 Z2320 109),(R Z5858 u107 107),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3672,Z7320,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z447 65),Z4847,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1424 20),(R Z5527 u112 112),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u113 Z2617 113),Z6156,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3958,(R Z7673 u116 116),Z3958,Z3958⟩⟩,⟨⟨(R u16 Z792 16),Z5111,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1593 93),(R Z5634 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 Z2875 128),(R Z6514 u92 92),(R u128 Z2875 128),(R u128 Z2875 128)⟩,(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4570 u100 100) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,Z5246,Z1143,Z1143⟩,⟨Z1974,(R (R Z5782 u100 100) u112 112),Z1974,Z1974⟩,⟨Z3452,Z6893,Z3452,Z3452⟩⟩,⟨⟨Z328,Z4764,Z328,Z328⟩,⟨(R u29 Z1255 29),(R Z5447 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2363 109),Z5982,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3737,(R Z7509 u122 122),Z3737,Z3737⟩⟩,⟨⟨Z532,(R Z4869 u106 106),Z532,Z532⟩,⟨(R u93 Z1491 93),(R Z5553 u107 107),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2772,Z6350,Z2772,Z2772⟩,⟨(R (R Z4019 u39 39) u103 103),Z7737,(R (R Z4019 u39 39) u103 103),(R (R Z4019 u39 39) u103 103)⟩⟩,⟨⟨Z926,Z5136,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5667 u100 100) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3019,Z6570,Z3019,Z3019⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1179,(R (R (R Z5269 u39 39) u100 100) u103 103),Z1179,Z1179⟩,⟨Z2056,(R Z5803 u107 107),Z2056,Z2056⟩,⟨Z3533,Z7039,Z3533,Z3533⟩⟩,⟨⟨Z356,Z4802,Z356,Z356⟩,⟨Z1328,(R Z5474 u106 106),Z1328,Z1328⟩,⟨(R u113 Z2506 113),(R Z6024 u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3794,Z7557,Z3794,Z3794⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4896 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),(R Z5575 u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2796,Z6412,Z2796,Z2796⟩,Z4136⟩,⟨⟨(R Z986 u84 84),(R Z5158 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z5693 u107 107) u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z3183,(R (R Z6664 u116 116) u122 122),Z3183,Z3183⟩,(R Z4350 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4448 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1008 20),Z5189,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 Z1906 109),(R (R Z5732 u106 106) u107 107),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u128 (R Z3314 u112 112) 128),Z6810,(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨Z269,(R Z4668 u106 106),Z269,Z269⟩,⟨Z1210,(R Z5297 u106 106),Z1210,Z1210⟩,⟨(R u45 Z2302 45),(R (R Z5833 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3633,Z7206,Z3633,Z3633⟩⟩,⟨⟨Z395,Z4829,Z395,Z395⟩,⟨Z1382,(R Z5501 u112 112),Z1382,Z1382⟩,⟨(R u49 Z2532 49),Z6122,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3875,(R Z7638 u92 92),Z3875,Z3875⟩⟩,⟨⟨(R Z771 u80 80),(R Z5092 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5619 u107 107),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2850,Z6474,Z2850,Z2850⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4524 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1116,(R Z5229 u107 107),Z1116,Z1116⟩,⟨Z1949,(R Z5757 u100 100),Z1949,Z1949⟩,⟨Z3372,(R Z6842 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z294,Z4732,Z294,Z294⟩,⟨Z1235,Z5427,Z1235,Z1235⟩,⟨(R u109 Z2328 109),Z5871,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3689,Z7489,Z3689,Z3689⟩⟩,⟨⟨Z479,(R Z4852 u106 106),Z479,Z479⟩,⟨(R u29 Z1473 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2682 49),(R Z6210 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3992,(R Z7683 u123 123),Z3992,Z3992⟩⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R Z5117 u100 100),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨(R u16 Z1612 16),(R Z5645 u112 112),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2882,(R (R Z6528 u92 92) u123 123),Z2882,Z2882⟩,(R Z4228 u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4590 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1147,Z5254,Z1147,Z1147⟩,⟨Z2041,(R (R (R Z5789 u39 39) u103 103) u106 106),Z2041,Z2041⟩,⟨Z3460,Z6918,Z3460,Z3460⟩⟩,⟨⟨Z334,Z4771,Z334,Z334⟩,⟨(R u93 Z1281 93),(R Z5457 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2383 45),Z5990,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3758,(R Z7517 u92 92),Z3758,Z3758⟩⟩,⟨⟨(R u76 Z541 76),Z4875,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1495 93),Z5558,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2777,Z6362,Z2777,Z2777⟩,⟨(R Z4028 u107 107),(R Z7755 u116 116),(R Z4028 u107 107),(R Z4028 u107 107)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5140 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1729,(R Z5675 u112 112),Z1729,Z1729⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6582,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4319⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4630 u39 39) u103 103) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1193,(R Z5278 u106 106),Z1193,Z1193⟩,⟨(R (R (R Z2081 u100 100) u103 103) u112 112),(R Z5809 u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112)⟩,⟨Z3564,(R Z7084 u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u16 Z362 16),(R Z4806 u106 106),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨(R u113 Z2510 113),Z6054,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3813,(R Z7572 u116 116),Z3813,Z3813⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4903,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5582,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2820,(R Z6426 u116 116),Z2820,Z2820⟩,Z4148⟩,⟨⟨(R u20 Z992 20),(R (R (R Z5166 u39 39) u103 103) u107 107),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R (R Z5709 u39 39) u100 100) u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z3229,(R Z6678 u122 122),Z3229,Z3229⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4483 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z5211,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1927,(R Z5737 u106 106),Z1927,Z1927⟩,⟨Z3321,Z6819,Z3321,Z3321⟩⟩,⟨⟨Z277,(R Z4688 u107 107),Z277,Z277⟩,⟨(R u20 Z1214 20),(R Z5302 u107 107),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u45 Z2312 45),(R (R Z5841 u106 106) u107 107),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3641,(R (R Z7280 u116 116) u122 122),Z3641,Z3641⟩⟩,⟨⟨Z402,Z4834,Z402,Z402⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z5511 u100 100),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u49 Z2576 49),Z6130,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3879,(R Z7646 u116 116),Z3879,Z3879⟩⟩,⟨⟨Z776,(R Z5096 u107 107),Z776,Z776⟩,⟨(R u29 Z1569 29),Z5624,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2859,(R Z6494 u92 92),Z2859,Z2859⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4535 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1120,Z5236,Z1120,Z1120⟩,⟨Z1962,(R (R (R Z5764 u39 39) u100 100) u103 103),Z1962,Z1962⟩,⟨Z3384,Z6852,Z3384,Z3384⟩⟩,⟨⟨Z298,Z4755,Z298,Z298⟩,⟨Z1242,Z5434,Z1242,Z1242⟩,⟨(R u45 Z2332 45),Z5958,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3708,(R Z7495 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z497 76),Z4858,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1483 29),(R Z5542 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2743,Z6238,Z2743,Z2743⟩,⟨Z4000,(R (R Z7699 u92 92) u116 116),Z4000,Z4000⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5126,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 Z1647 128),Z5654,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2952,Z6538,Z2952,Z2952⟩,Z4237⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4596 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,Z5259,Z1158,Z1158⟩,⟨Z2045,(R (R Z5794 u39 39) u103 103),Z2045,Z2045⟩,⟨Z3470,Z6950,Z3470,Z3470⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4776 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1293 93),Z5462,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2395 45),Z5998,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3763,(R Z7533 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z550,(R (R Z4879 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1499 93),(R (R Z5562 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2782,Z6384,Z2782,Z2782⟩,⟨Z4044,(R Z7783 u116 116),Z4044,Z4044⟩⟩,⟨⟨(R u20 Z941 20),Z5147,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5682 u39 39) u103 103) u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6608 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4635 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1198,Z5283,Z1198,Z1198⟩,⟨Z2156,(R (R (R (R Z5817 u39 39) u103 103) u106 106) u107 107),Z2156,Z2156⟩,⟨Z3575,Z7090,Z3575,Z3575⟩⟩,⟨⟨(R u16 Z368 16),Z4814,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R (R Z5483 u39 39) u103 103) u112 112),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u113 Z2514 113),Z6064,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3827,(R (R Z7582 u92 92) u116 116),Z3827,Z3827⟩⟩,⟨⟨Z671,(R Z5063 u100 100),Z671,Z671⟩,⟨(R u93 Z1531 93),(R Z5593 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2834 u103 103),Z6434,(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R (R Z4160 u39 39) u103 103)⟩,⟨⟨(R u20 Z996 20),(R (R Z5171 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1824,(R (R Z5717 u39 39) u103 103),Z1824,Z1824⟩,⟨(R Z3235 u64 64),(R Z6725 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4367⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4424,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u20 Z1001 20),(R (R Z5178 u107 107) u112 112),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1834,Z5724,Z1834,Z1834⟩,⟨(R u128 (R u124 Z3295 124) 128),Z6794,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z244,(R (R Z4645 u39 39) u103 103),Z244,Z244⟩,⟨Z1203,(R (R Z5288 u39 39) u103 103),Z1203,Z1203⟩,⟨Z2209,(R (R (R (R Z5823 u39 39) u103 103) u107 107) u112 112),Z2209,Z2209⟩,⟨Z3613,Z7114,Z3613,Z3613⟩⟩,⟨⟨Z382,(R Z4819 u106 106),Z382,Z382⟩,⟨Z1364,(R (R Z5489 u106 106) u112 112),Z1364,Z1364⟩,⟨(R u113 Z2521 113),(R Z6078 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3854,(R Z7618 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R Z719 u80 80),(R Z5068 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),Z5606,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2839 u103 103),Z6456,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4176⟩⟩,⟨⟨⟨Z35,Z4507,Z35,Z35⟩,⟨(R u93 Z1082 93),(R Z5217 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R Z5745 u112 112),Z1936,Z1936⟩,⟨Z3334,(R Z6829 u92 92),Z3334,Z3334⟩⟩,⟨⟨Z286,(R Z4706 u112 112),Z286,Z286⟩,⟨(R u20 Z1219 20),Z5309,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2317 109),(R Z5849 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3665,Z7312,Z3665,Z3665⟩⟩,⟨⟨Z429,(R (R Z4841 u39 39) u103 103),Z429,Z429⟩,⟨Z1414,Z5523,Z1414,Z1414⟩,⟨(R u49 Z2591 49),(R Z6148 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3884,(R Z7661 u116 116),Z3884,Z3884⟩⟩,⟨⟨(R u16 Z786 16),Z5106,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1590 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 Z2868 128),(R Z6504 u92 92),(R u128 Z2868 128),(R u128 Z2868 128)⟩,(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4556 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,(R Z5242 u112 112),Z1134,Z1134⟩,⟨Z1971,(R (R Z5775 u100 100) u107 107),Z1971,Z1971⟩,⟨Z3427,(R Z6870 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z317,(R (R Z4760 u39 39) u103 103),Z317,Z317⟩,⟨Z1251,Z5442,Z1251,Z1251⟩,⟨(R u45 Z2337 45),Z5974,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3722,(R Z7506 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z525,(R Z4866 u100 100),Z525,Z525⟩,⟨(R u93 Z1488 93),(R Z5549 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2754,(R Z6272 u116 116),Z2754,Z2754⟩,⟨(R Z4012 u100 100),(R Z7723 u92 92),(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩,⟨⟨(R u20 Z894 20),(R Z5131 u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5661,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3011,Z6552,Z3011,Z3011⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,Z5266,Z1172,Z1172⟩,⟨Z2050,(R Z5800 u106 106),Z2050,Z2050⟩,⟨Z3528,(R Z6987 u92 92),Z3528,Z3528⟩⟩,⟨⟨Z353,Z4783,Z353,Z353⟩,⟨Z1321,(R Z5471 u100 100),Z1321,Z1321⟩,⟨(R u49 Z2495 49),Z6012,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3773,(R Z7552 u116 116),Z3773,Z3773⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4887 u106 106),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u29 Z1504 29),(R Z5571 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2787,(R Z6406 u92 92),Z2787,Z2787⟩,Z4130⟩,⟨⟨(R Z983 u84 84),(R Z5155 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1787 u39 39),(R (R Z5688 u106 106) u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z3180 u64 64),(R Z6656 u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z4339 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4438 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1005 20),(R Z5185 u112 112),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u45 Z1880 45),(R (R Z5728 u39 39) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6801,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z263,(R (R Z4655 u106 106) u112 112),Z263,Z263⟩,⟨(R u20 Z1207 20),(R (R Z5293 u106 106) u112 112),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u45 Z2297 45),(R (R (R Z5828 u39 39) u103 103) u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3618,Z7174,Z3618,Z3618⟩⟩,⟨⟨Z389,Z4825,Z389,Z389⟩,⟨Z1375,(R Z5495 u107 107),Z1375,Z1375⟩,⟨(R u49 Z2525 49),Z6088,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3868,(R Z7634 u92 92),Z3868,Z3868⟩⟩,⟨⟨Z724,Z5088,Z724,Z724⟩,⟨(R u29 Z1556 29),(R Z5613 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2844,Z6464,Z2844,Z2844⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4520,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z5226,Z1108,Z1108⟩,⟨Z1946,Z5752,Z1946,Z1946⟩,⟨Z3351,(R Z6834 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z290,Z4716,Z290,Z290⟩,⟨Z1229,(R (R Z5423 u39 39) u103 103),Z1229,Z1229⟩,⟨(R u109 Z2323 109),(R Z5864 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3674,(R Z7332 u92 92),Z3674,Z3674⟩⟩,⟨⟨Z455,Z4848,Z455,Z455⟩,⟨(R u29 Z1468 29),Z5530,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2626 u116 116) u123 123),Z6178,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩,⟨Z3980,(R Z7674 u116 116),Z3980,Z3980⟩⟩,⟨⟨(R u16 Z793 16),Z5113,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1594 93),(R (R Z5638 u107 107) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2876,(R Z6516 u92 92),Z2876,Z2876⟩,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨Z87,(R (R Z4572 u100 100) u112 112),Z87,Z87⟩,⟨Z1144,Z5247,Z1144,Z1144⟩,⟨Z1975,(R Z5784 u100 100),Z1975,Z1975⟩,⟨Z3454,Z6896,Z3454,Z3454⟩⟩,⟨⟨Z329,Z4766,Z329,Z329⟩,⟨(R u29 Z1261 29),(R Z5449 u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2364 109),Z5984,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3738,(R Z7513 u92 92),Z3738,Z3738⟩⟩,⟨⟨(R Z533 u12 12),(R Z4871 u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5554 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2773,Z6354,Z2773,Z2773⟩,⟨(R (R Z4020 u39 39) u103 103),(R Z7742 u116 116),(R (R Z4020 u39 39) u103 103),(R (R Z4020 u39 39) u103 103)⟩⟩,⟨⟨Z927,Z5137,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5668 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z3023 u60 60),Z6572,(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4623 u39 39) u103 103) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R (R Z5272 u100 100) u112 112),Z1180,Z1180⟩,⟨Z2072,(R Z5805 u107 107),Z2072,Z2072⟩,⟨Z3536,Z7054,Z3536,Z3536⟩⟩,⟨⟨Z357,(R Z4803 u100 100),Z357,Z357⟩,⟨Z1330,(R Z5475 u107 107),Z1330,Z1330⟩,⟨(R u113 Z2507 113),Z6030,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3795,(R Z7558 u122 122),Z3795,Z3795⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4897 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R Z5577 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2802,Z6416,Z2802,Z2802⟩,Z4140⟩,⟨⟨Z988,(R Z5160 u112 112),Z988,Z988⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R Z5698 u112 112),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R Z3209 u122 122),(R (R Z6668 u116 116) u123 123),(R Z3209 u122 122),(R Z3209 u122 122)⟩,(R Z4351 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4451 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1009 20),Z5192,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1917 109),(R (R Z5733 u106 106) u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z3318,(R Z6812 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z270,(R Z4671 u106 106),Z270,Z270⟩,⟨Z1211,(R (R Z5298 u107 107) u112 112),Z1211,Z1211⟩,⟨(R u45 Z2303 45),(R (R Z5834 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3635,Z7207,Z3635,Z3635⟩⟩,⟨⟨Z398,(R (R Z4830 u39 39) u103 103),Z398,Z398⟩,⟨Z1383,(R Z5502 u112 112),Z1383,Z1383⟩,⟨(R u113 Z2554 113),Z6124,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3876,(R (R Z7641 u92 92) u123 123),Z3876,Z3876⟩⟩,⟨⟨(R Z772 u80 80),Z5093,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5620 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2852,Z6476,Z2852,Z2852⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4527 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1117,(R Z5230 u112 112),Z1117,Z1117⟩,⟨Z1950,(R Z5759 u100 100),Z1950,Z1950⟩,⟨Z3373,Z6844,Z3373,Z3373⟩⟩,⟨⟨Z295,Z4751,Z295,Z295⟩,⟨Z1236,Z5429,Z1236,Z1236⟩,⟨Z2329,(R Z5930 u116 116),Z2329,Z2329⟩,⟨Z3690,(R Z7490 u92 92),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z486 76),(R Z4854 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1474 29),(R Z5537 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2708 113),(R Z6212 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3994,(R Z7688 u92 92),Z3994,Z3994⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5119 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1623 16),(R Z5646 u112 112),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u128 Z2886 128),Z6534,(R u128 Z2886 128),(R u128 Z2886 128)⟩,(R Z4232 u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4591 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z5256,Z1148,Z1148⟩,⟨Z2042,(R (R (R Z5790 u39 39) u103 103) u107 107),Z2042,Z2042⟩,⟨Z3462,Z6947,Z3462,Z3462⟩⟩,⟨⟨Z340,Z4772,Z340,Z340⟩,⟨(R u93 Z1286 93),(R Z5458 u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2385 45),Z5992,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3759,Z7522,Z3759,Z3759⟩⟩,⟨⟨(R u76 Z543 76),(R (R (R Z4876 u39 39) u103 103) u106 106),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1496 93),(R (R (R Z5559 u39 39) u103 103) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2778,Z6366,Z2778,Z2778⟩,⟨(R Z4030 u112 112),(R Z7770 u116 116),(R Z4030 u112 112),(R Z4030 u112 112)⟩⟩,⟨⟨(R Z933 u84 84),(R Z5143 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1730,Z5676,Z1730,Z1730⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6584,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4323⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z4631 u39 39) u103 103) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1195,(R Z5279 u107 107),Z1195,Z1195⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z5810 u112 112),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3566,Z7085,Z3566,Z3566⟩⟩,⟨⟨Z363,(R Z4808 u112 112),Z363,Z363⟩,⟨Z1350,Z5480,Z1350,Z1350⟩,⟨(R u113 Z2511 113),Z6056,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3816,(R Z7576 u123 123),Z3816,Z3816⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5058,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5583,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2822,(R Z6428 u116 116),Z2822,Z2822⟩,Z4156⟩,⟨⟨(R u20 Z993 20),(R (R (R Z5167 u39 39) u103 103) u112 112),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1819,(R (R Z5711 u100 100) u107 107),Z1819,Z1819⟩,⟨(R Z3232 u64 64),(R Z6680 u122 122),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4484 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1050 29),Z5213,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1928,(R Z5739 u107 107),Z1928,Z1928⟩,⟨Z3323,Z6820,Z3323,Z3323⟩⟩,⟨⟨Z281,(R Z4691 u107 107),Z281,Z281⟩,⟨Z1215,(R Z5303 u112 112),Z1215,Z1215⟩,⟨(R u109 Z2313 109),(R (R Z5843 u106 106) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3642,Z7308,Z3642,Z3642⟩⟩,⟨⟨(R Z403 u80 80),Z4836,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1409 u92 92) u123 123),(R (R Z5513 u39 39) u103 103),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u49 Z2578 49),Z6131,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3880,Z7647,Z3880,Z3880⟩⟩,⟨⟨(R u16 Z779 16),(R Z5097 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5625 u39 39) u103 103) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2862 u64 64),(R Z6496 u92 92),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4536 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R Z5237 u100 100),Z1121,Z1121⟩,⟨Z1963,(R (R (R Z5767 u39 39) u100 100) u103 103),Z1963,Z1963⟩,⟨Z3385,(R Z6857 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z299,Z4756,Z299,Z299⟩,⟨Z1243,(R (R Z5435 u39 39) u103 103),Z1243,Z1243⟩,⟨(R u45 Z2333 45),Z5960,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3710,Z7496,Z3710,Z3710⟩⟩,⟨⟨(R u76 Z499 76),(R Z4859 u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z5543 u39 39) u100 100) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2748,Z6242,Z2748,Z2748⟩,⟨Z4004,(R (R Z7706 u92 92) u116 116),Z4004,Z4004⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5127,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5655 u39 39) u103 103),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2963,Z6540,Z2963,Z2963⟩,Z4239⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4602 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R Z5260 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2046,(R (R Z5795 u39 39) u103 103),Z2046,Z2046⟩,⟨Z3472,(R Z6953 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z349 u103 103),(R Z4777 u106 106),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1304,Z5463,Z1304,Z1304⟩,⟨(R u45 Z2398 45),Z6000,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3764,(R Z7536 u122 122),Z3764,Z3764⟩⟩,⟨⟨Z555,(R (R Z4881 u39 39) u103 103),Z555,Z555⟩,⟨Z1500,(R (R Z5564 u39 39) u103 103),Z1500,Z1500⟩,⟨Z2783,Z6386,Z2783,Z2783⟩,⟨Z4045,(R Z7803 u116 116),Z4045,Z4045⟩⟩,⟨⟨(R u20 Z943 20),(R Z5148 u100 100),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5683 u39 39) u103 103),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z3158,Z6610,Z3158,Z3158⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4636 u39 39) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1199,Z5284,Z1199,Z1199⟩,⟨(R Z2157 u44 44),(R (R (R (R Z5818 u39 39) u103 103) u106 106) u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3589,(R Z7092 u122 122),Z3589,Z3589⟩⟩,⟨⟨Z369,Z4815,Z369,Z369⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z5484 u39 39) u103 103),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u113 Z2515 113),Z6066,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3829,(R Z7583 u92 92),Z3829,Z3829⟩⟩,⟨⟨(R u16 Z682 16),Z5064,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1532 93),Z5599,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2835,Z6436,Z2835,Z2835⟩,(R Z4164 u106 106)⟩,⟨⟨(R u20 Z997 20),(R (R Z5173 u106 106) u112 112),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1825,(R Z5718 u106 106),Z1825,Z1825⟩,⟨Z3237,Z6726,Z3237,Z3237⟩,Z4368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25776 ok25776)
